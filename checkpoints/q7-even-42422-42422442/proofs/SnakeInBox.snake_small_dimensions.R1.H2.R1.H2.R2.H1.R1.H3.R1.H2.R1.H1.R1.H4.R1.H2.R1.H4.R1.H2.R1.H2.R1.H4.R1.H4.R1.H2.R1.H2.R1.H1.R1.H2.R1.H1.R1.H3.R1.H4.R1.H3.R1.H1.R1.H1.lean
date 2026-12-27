import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s39195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 9076626829067826954262) (lf 57349)) (node (lf 57727112241161) (lf 1135007172595253302) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336097181701) (lf 7822320299542938452008) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990891) (lf 1130512369261789222) (lf 1990891) (lf 1990891))) (node (node (lf 110512261111943) (lf 3318163) (lf 1099008059235991584) (lf 110512261111943)) (node (lf 855780147877691534) (lf 92369177608216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5302231115) (lf 8855256906177794457646) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 630578716770140168) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1220629) (lf 963853888912908312) (lf 9002902928456405270596) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 98967321215016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353741) (lf 918839882334961728) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211025) (lf 127552476479496) (lf 7584211025) (lf 7584211025))) (node (node (lf 14832279693) (lf 1134999476013858856) (lf 1153055660864077932) (lf 14832279693)) (node (lf 417835) (lf 117661166649416) (lf 417835) (lf 417835)) (node (lf 12765570287955020955674) (lf 1130517865075179532) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 7986913385) (lf 1153011674090078222) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 891802890870751264) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 1080969471201927232) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 9298167911833444024360) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1130537659237564472) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 3195245) (lf 17181212708) (lf 13624270987)) (node (lf 7583670313) (lf 7084306412609045069848) (lf 7583670313) (lf 7583670313)) (node (lf 100344827939107644646129676) (lf 7822338317239982850094) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930605) (lf 675614713043927048) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295670933) (lf 12080144436) (lf 1153051260133146692) (lf 14295670933)) (node (lf 9076653869361651925158) (lf 112161729380396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 1135017065582280776) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587536) (lf 7674485122781442850828) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1351717) (lf 107213927071788) (lf 1351717) (lf 1351717)) (node (lf 4362575917) (lf 123159530176596) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 16845488142) (lf 6241820749) (lf 6241820749)) (node (lf 1711436585126035516) (lf 1153030365788028942) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 12348489760) (lf 11074183301)) (node (lf 15772016811) (lf 954875276826345539) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 7379517379178834346028) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 1130531063107223622) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597698182) (lf 3187075) (lf 129753513033766) (lf 9597698182)) (node (lf 16308920467) (lf 7895990173451506008088) (lf 16308920467) (lf 16308920467)) (node (lf 8707854107422429315212) (lf 8265006135112823734324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 7674584199774221926408) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 819738705199775878) (lf 14228414548) (lf 130855843250256) (lf 819738705199775878)) (node (lf 35737953542185) (lf 131953073193006) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098999269653364884) (lf 1135030259721961550) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 64329148440629) (lf 9002839847275296391180) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 8412526037914533249156) (lf 918829992434565166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592311) (lf 8264916056523206393896) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 1130512368188047382) (lf 794719) (lf 794719)) (node (lf 141304224686305) (lf 1153052356020912142) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10134610055) (lf 3457359) (lf 1098987168514752544) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 138546787237955) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 8265060173910305767468) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 16846323828) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 270349) (lf 10939990040) (lf 114361557975096) (lf 270349)) (node (lf 101716973625493) (lf 900803493592891416) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843434569) (lf 8855301946572114755638) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449731119) (lf 9076626821371245559816) (lf 7449731119) (lf 7449731119))) (node (node (lf 31338296188937) (lf 783718705078321192) (lf 134155988795496) (lf 31338296188937)) (node (lf 101717107875993) (lf 116560447045686) (lf 101717107875993) (lf 101717107875993)) (node (lf 122609976533143) (lf 1130517864806744072) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 6124994650483552600078) (lf 2023543) (lf 2023543))) (node (node (lf 127005338427527) (lf 918833290969448500) (lf 127005338427527) (lf 127005338427527)) (node (lf 106115624304824) (lf 9297969753449839362088) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958095056) (lf 138005084799008) (lf 123709958095056) (lf 123709958095056)) (node (lf 3547567) (lf 1153030366190682132) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 114359276273686) (lf 1204357)) (node (lf 31338833158153) (lf 918839888039215168) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 918826688195428392) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 1130533259983028262) (lf 1990819) (lf 1990819))) (node (node (lf 110512261243017) (lf 3473761) (lf 140753863868448) (lf 110512261243017)) (node (lf 1071961176664227982) (lf 100065759117336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15772246155) (lf 864786791201767470) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 8707493781512778776584) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190675) (lf 1135014318682636312) (lf 8707800059272789360708) (lf 99516071190675)) (node (lf 135802102669491) (lf 112161460944936) (lf 135802102669491) (lf 135802102669491)) (node (lf 131955422757064) (lf 954868679756595264) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584161873) (lf 135249057988616) (lf 7584161873) (lf 7584161873))) (node (node (lf 14765490316) (lf 810742501865848876) (lf 14765490316) (lf 14765490316)) (node (lf 1548467) (lf 13690847308) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 1130534357749841932) (lf 2056413) (lf 2056413)) (node (lf 206716105818216) (lf 9076545759876487626766) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 1062939679260966944) (lf 2483134469)) (node (lf 128105521160329) (lf 918844286085726280) (lf 128105521160329) (lf 128105521160329)) (node (lf 98530627489893313900199942) (lf 7379481350381815316524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443613413) (lf 1130517868833275972) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167751181) (lf 3244399) (lf 101166210285606) (lf 5167751181)) (node (lf 532521) (lf 6641602569237720039448) (lf 532521) (lf 532521)) (node (lf 112713566560397) (lf 1008901980485697582) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630988) (lf 1153003977105915912) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 30238247673875) (lf 12886237248) (lf 9002947965552190685254) (lf 30238247673875)) (node (lf 9076653868811560468630) (lf 123156845821996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544200348022960848916) (lf 1008918473160114252) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1990771) (lf 82472767504396) (lf 1990771) (lf 1990771))) (node (node (lf 88255274414891845003001860) (lf 1080958476085649452) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107757) (lf 131955757547606) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 1130537656418992142) (lf 15101305037) (lf 15101305037)) (node (lf 141304224653533) (lf 9002947934765865107470) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 936856480001851424) (lf 1543577607)) (node (lf 3020201997) (lf 1080976071694614604) (lf 3020201997) (lf 3020201997)) (node (lf 40136939708425) (lf 7379562415175108132908) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 1130538759688732742) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739465) (lf 3416479) (lf 1153049059096592422) (lf 1006739465)) (node (lf 64325255864357) (lf 6715425574329711493144) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028331806735) (lf 7822320306140008218676) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 6789149491433807593480) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870386017198214) (lf 14362894422) (lf 8707908152260916215888) (lf 963870386017198214)) (node (lf 3825639465) (lf 109963242962996) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 7674737324360576057356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88858040197222780681601030) (lf 1008901980485607470) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516151) (lf 7084333443002902364200) (lf 516151) (lf 516151)) (node (lf 15101321431) (lf 1130537656955863062) (lf 15101321431) (lf 15101321431)) (node (lf 141304157569248) (lf 6789077440436839301140) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 1062963868517138464) (lf 13355901063)) (node (lf 3154436111) (lf 1080980466318344259) (lf 3154436111) (lf 3154436111)) (node (lf 114912455614601) (lf 8265096202707324796972) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047028777) (lf 1130534363923857512) (lf 7047028777) (lf 7047028777))) (node (node (lf 5436088329) (lf 810731500307120152) (lf 9076734934150581715000) (lf 5436088329)) (node (lf 134702322458773) (lf 8855355973274968883224) (lf 134702322458773) (lf 134702322458773)) (node (lf 7583965263) (lf 918834384776822838) (lf 7583965263) (lf 7583965263)) (node (lf 131957436268774) (lf 8707745983091911983112) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10330428900450345582600) (lf 819747502097350696) (lf 134156257230956) (lf 10330428900450345582600)) (node (lf 106115288604825) (lf 138550679928886) (lf 106115288604825) (lf 106115288604825)) (node (lf 1108007568553951382) (lf 1130533257969762312) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974903) (lf 738668406630514702) (lf 974903) (lf 974903))) (node (node (lf 8486322021408760414342) (lf 954862087988478004) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441922744) (lf 7822239234749645635624) (lf 140750441922744) (lf 140750441922744)) (node (lf 140752589652176) (lf 1130504672546062372) (lf 140752589652176) (lf 140752589652176)) (node (lf 3293449) (lf 17181081620) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 130851950936086) (lf 1204359)) (node (lf 7046897705) (lf 105558351306816) (lf 7046897705) (lf 7046897705)) (node (lf 125908377215173) (lf 9298077839840896450600) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 140754334040102) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793297612932) (lf 3162467) (lf 1153012775078117412) (lf 7379454317793297612932)) (node (lf 385069) (lf 10201186328) (lf 385069) (lf 385069)) (node (lf 59928820162629) (lf 8855301942174068244526) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 7674485120582419595272) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283283) (lf 11544059948) (lf 127556503011396) (lf 117110136283283)) (node (lf 101717107859607) (lf 123156577386536) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 8265105220901695832128) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 1153049057083326472) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 53330676293657) (lf 864785697394393132) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564843) (lf 131955086458956) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 1130485979371716622) (lf 1728715) (lf 1728715)) (node (lf 206715971502136) (lf 9076626824669780443150) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 828753594659684384) (lf 4630814725)) (node (lf 8560118005452542083208) (lf 109964249645128) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127008023060679) (lf 7895990184446622285868) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813))) (node (node (lf 11610988677) (lf 3482023) (lf 1153029267886997542) (lf 11610988677)) (node (lf 1466419) (lf 8264916047727113371672) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 8855401021365870575662) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873069) (lf 936823494652723208) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10256777044238822162438) (lf 13422362691) (lf 130855172161606) (lf 10256777044238822162438)) (node (lf 31339772813337) (lf 100067235512366) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470319301) (lf 8265096220299510841420) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 936825693675978764) (lf 16443662515) (lf 16443662515))) (node (node (lf 125905692598437) (lf 1135014320024813612) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980123837) (lf 138554572243056) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 1130494775867523092) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345000124) (lf 130851414065166) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764852231) (lf 3490121) (lf 1071964470836232224) (lf 4764852231)) (node (lf 95119232770189) (lf 1135019264605519939) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874309) (lf 9298023798844391161900) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 1130533262801600592) (lf 15638257863) (lf 15638257863))) (node (node (lf 122889) (lf 3539325) (lf 1153056755678101542) (lf 122889)) (node (lf 93091568025198314593337364) (lf 7084369463003828371480) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100948774286038799349235726) (lf 918833285265195060) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368015970476) (lf 9002758780282980319240) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13745439023113) (lf 16107462768) (lf 9003074071839315427408) (lf 13745439023113)) (node (lf 4362543129) (lf 117659824472116) (lf 4362543129) (lf 4362543129)) (node (lf 12617996332616565440534) (lf 1130481580922486792) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664461493) (lf 8707800028486463782924) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88859811120685952352403462) (lf 1135002771931029550) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 8264925063722461151272) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600452128) (lf 138001863180320) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 141303352131776) (lf 9932374036) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1677795335) (lf 3408215) (lf 15570108448) (lf 1677795335)) (node (lf 61026049777679) (lf 1080981565829988419) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 9298239971626505338924) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 1130537662727225452) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1204243) (lf 864774695835664408) (lf 130854232637496) (lf 1204243)) (node (lf 9002839869819446395028) (lf 1008889885857792024) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223437) (lf 1008906378532208694) (lf 6510223437) (lf 6510223437)) (node (lf 131957436235950) (lf 9002902895471056437256) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 101715094446217) (lf 900827139132686376) (lf 17181818990) (lf 101715094446217)) (node (lf 833265998702641304) (lf 116561118134336) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 778333) (lf 140754333794312) (lf 778333) (lf 778333)) (node (lf 135805995245751) (lf 891790796242812942) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 31338833174565) (lf 1008905279020490804) (lf 31338833174565) (lf 31338833174565)) (node (lf 614467) (lf 7379562412976084877352) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1130531060825522212) (lf 1925349) (lf 1925349)) (node (lf 3162391) (lf 936831191234117654) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335435) (lf 3424565) (lf 1153056754604359702) (lf 1335435)) (node (lf 92919941079177) (lf 1008911880586788928) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 8855392010868080934952) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 16845832248) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3211625) (lf 108862657576996) (lf 9597722763)) (node (lf 532527) (lf 131951596797976) (lf 532527) (lf 532527)) (node (lf 100344827939109294114947140) (lf 8265042160611307880494) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930667) (lf 1152999579059339272) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117108257235077) (lf 11677491246) (lf 135253084520516) (lf 117108257235077)) (node (lf 135801968418967) (lf 98967589650476) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 918844280381472840) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856721) (lf 1153055654153191432) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1351843) (lf 900827139401121836) (lf 1351843) (lf 1351843)) (node (lf 2056363) (lf 15033172046) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 1130504671069667342) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 1153029266276384782) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 1071947978161569824) (lf 13221568645)) (node (lf 11745468587) (lf 1080973874818842696) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789314) (lf 7379508371979579588652) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 140754334285892) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 3424633) (lf 8707800042780114944038) (lf 918828891447050372)) (node (lf 12148170899) (lf 7379481339386699038744) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 7527091336166825705524) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091621) (lf 1098953083653980168) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118207768879239) (lf 13691805772) (lf 1153049061244076102) (lf 118207768879239)) (node (lf 4362543159) (lf 11677581358) (lf 4362543159) (lf 4362543159)) (node (lf 121510330671253) (lf 9298122895628379537484) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 140746883858444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125906229502117) (lf 878301994572759086) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548461) (lf 7379472340983537303592) (lf 1548461) (lf 1548461)) (node (lf 2072797) (lf 1130533258775068692) (lf 2072797) (lf 2072797)) (node (lf 210014640652350) (lf 1153049057485979662) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 13288128544) (lf 9597689991)) (node (lf 846771849111306380) (lf 117653516173379) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12101532530700077023300) (lf 8855337969871575646252) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911015) (lf 140754334384208) (lf 16040911015) (lf 16040911015))) (node (node (lf 663567) (lf 3441023) (lf 1153029269094957112) (lf 663567)) (node (lf 99517816152213) (lf 864774696573861912) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412365) (lf 7896161325630509187124) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 7674674271766769500168) (lf 7584211023) (lf 7584211023))) (node (node (lf 31337759301641) (lf 16912449603) (lf 1153055658985029712) (lf 31337759301641)) (node (lf 101717107974313) (lf 105565330604086) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116164807) (lf 1130494775062216712) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513849524) (lf 129751768203276) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100616656707719) (lf 864790095440904244) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362543137) (lf 7084360464600666636328) (lf 4362543137) (lf 4362543137)) (node (lf 1585320401323032608) (lf 2056224) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3219847) (lf 1153022669609173012) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926082057) (lf 3359067) (lf 16509747232) (lf 40134926082057)) (node (lf 105015105872015) (lf 1135030259721961539) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560226109437932765320) (lf 7379517380278345973806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 140754334629998) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14161191059) (lf 918841536568459288) (lf 1153049060304551992) (lf 14161191059)) (node (lf 31339772698647) (lf 8855446045267516456984) (lf 31339772698647) (lf 31339772698647)) (node (lf 7584096337) (lf 9298167919530025418806) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946257) (lf 8707800026287440527368) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101165338640520) (lf 954855490918711336) (lf 8781713156148537688168) (lf 101165338640520)) (node (lf 499763) (lf 138551351017536) (lf 499763) (lf 499763)) (node (lf 778323) (lf 1130494775330652172) (lf 778323) (lf 778323)) (node (lf 135805928128694) (lf 1071934784021987342) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 2751782921) (lf 1135014320561684532) (lf 2751782921) (lf 2751782921)) (node (lf 1663171) (lf 8855301938875533361192) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1130538757407031332) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 140747554947094) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 1153022669743390742) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1135014320695902262) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115943860034904130) (lf 7896107275837910876200) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 1130517866820010022) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325701) (lf 3375457) (lf 140753326932000) (lf 92919001325701)) (node (lf 1071961176664260774) (lf 94568200896536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7181279307) (lf 9297978763947629002798) (lf 7181279307) (lf 7181279307)) (node (lf 1080992019110232232) (lf 6789032397843495747592) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 46732801155093) (lf 1008889885857701912) (lf 1153030369411907652) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 100066832859176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353737) (lf 7822338327135587500096) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 129751499767816) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12617678988) (lf 1135014319756378152) (lf 9076897093423981297774) (lf 12617678988)) (node (lf 417819) (lf 123158724870216) (lf 417819) (lf 417819)) (node (lf 1827037) (lf 16845471756) (lf 1827037) (lf 1827037)) (node (lf 7986913337) (lf 6789149494732342476814) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 936838887815544864) (lf 1409359877)) (node (lf 101716168319113) (lf 1080971125838446656) (lf 101716168319113) (lf 101716168319113)) (node (lf 47834058006599) (lf 9298239969427482083368) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 1130538758749208632) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 3244397) (lf 8707908128071660404772) (lf 13624500363)) (node (lf 532525) (lf 8264898033328603856920) (lf 532525) (lf 532525)) (node (lf 100344827939109294114897932) (lf 8265060175009817395246) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 6789077433839769534472) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283269) (lf 12215148598) (lf 114362497499206) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 11543363628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158341) (lf 9298113886230101524552) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731837136) (lf 78074720927756) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 29140078370853) (lf 1008900885470511148) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389140541) (lf 131955623329876) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 1130531059349127182) (lf 8389369941) (lf 8389369941)) (node (lf 14020088509751603462204) (lf 114358739402766) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 1098979471933243424) (lf 13221666949)) (node (lf 15771984011) (lf 954875284275494988) (lf 15771984011) (lf 15771984011)) (node (lf 1646665) (lf 7527091331768779194412) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 1130533262130511942) (lf 7449927751) (lf 7449927751))) (node (node (lf 95667109314694) (lf 3219847) (lf 130853024677926) (lf 95667109314694)) (node (lf 8929043885775664726162) (lf 8264925054926368129048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 8855301945472603127860) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 90169080578056) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963853893275631750) (lf 14227767363) (lf 134154378182736) (lf 963853893275631750)) (node (lf 35737953542169) (lf 138550143057966) (lf 35737953542169) (lf 35737953542169)) (node (lf 1098995421161226388) (lf 8855446078252865290324) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389566549) (lf 9076626823570268815372) (lf 8389566549) (lf 8389566549))) (node (node (lf 8412526040113556504708) (lf 918841538044854318) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 8855211866882985787432) (lf 4362592303) (lf 4362592303)) (node (lf 6376054863) (lf 16845553686) (lf 6376054863) (lf 6376054863)) (node (lf 141304224686273) (lf 9076897040647423164430) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11208351879) (lf 3211601) (lf 140750776483872) (lf 11208351879)) (node (lf 1062952877763625100) (lf 138551552344142) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147973) (lf 8855355984270085161004) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 16846340214) (lf 1908841) (lf 1908841))) (node (node (lf 5436088333) (lf 10201096216) (lf 8560226100085774745656) (lf 5436088333)) (node (lf 134702591025317) (lf 8855337958876459368472) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465225) (lf 7527172402059630149686) (lf 5436465225) (lf 5436465225)) (node (lf 110620845065368920025317422) (lf 1153022668803866632) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330320810210796666888) (lf 878297596123529256) (lf 135255500439656) (lf 10330320810210796666888)) (node (lf 106115288703145) (lf 117659958689846) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116066455) (lf 9127026696) (lf 135804116066455) (lf 135804116066455)) (node (lf 974963) (lf 6789077437138304417806) (lf 974963) (lf 974963))) (node (node (lf 6715398561535624495238) (lf 918833285130903604) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1153027620231151800) (lf 7084369471799921393704) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668572) (lf 138005219033120) (lf 140752589668572) (lf 140752589668572)) (node (lf 3383707) (lf 114359142055956) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 9076734915458884042774) (lf 1335429)) (node (lf 57728185999397) (lf 918839882200670272) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747322053) (lf 7822338313941447966760) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 1130534359494672422) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 756688309476966532) (lf 3490145) (lf 6789149506826970382372) (lf 756688309476966532)) (node (lf 8781505959233624260750) (lf 105563317338136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1053954476615417994) (lf 7822284274044454305838) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 639585916024897544) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235091) (lf 11275624488) (lf 8781587035567761784900) (lf 117108257235091)) (node (lf 105015777091751) (lf 11274928168) (lf 105015777091751) (lf 105015777091751)) (node (lf 131956429430988) (lf 1008911876090347584) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107241) (lf 17180983304) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120958896734348) (lf 878300894926897196) (lf 120958896734348) (lf 120958896734348)) (node (lf 1548459) (lf 116561923440716) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 1130537656284774412) (lf 1827027) (lf 1827027)) (node (lf 1693418338862825528) (lf 1153012773601722382) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 1071946878649925664) (lf 4630618117)) (node (lf 828755251310133384) (lf 918844288233209928) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 98531217785703672605851654) (lf 7527055302971760164908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 13153894427) (lf 15906676933) (lf 15906676933))) (node (node (lf 11610988683) (lf 3285391) (lf 8560118003799113007142) (lf 11610988683)) (node (lf 925737) (lf 7084324427007554584600) (lf 925737) (lf 925737)) (node (lf 130305886871693) (lf 1080959575597367342) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016382146554406048989228) (lf 738665108095631368) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 47832447000599) (lf 12885450816) (lf 1153035867104346182) (lf 47832447000599)) (node (lf 1515577) (lf 131952938975276) (lf 1515577) (lf 1515577)) (node (lf 12544308438262509879316) (lf 1080976068271784012) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913395) (lf 738667307118886924) (lf 7986913395) (lf 7986913395))) (node (node (lf 88255274414894044026257412) (lf 1080971124496269356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 138552827412566) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 1130538755930636302) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653501) (lf 1153035863346249742) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2617319431) (lf 3408201) (lf 13153894432) (lf 2617319431)) (node (lf 7315234853) (lf 1080976068271767619) (lf 7315234853) (lf 7315234853)) (node (lf 57729796874311) (lf 7822284272944942678060) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 140754334302278) (lf 6912794663) (lf 6912794663))) (node (node (lf 122893) (lf 3441021) (lf 1153052357631524902) (lf 122893)) (node (lf 64325255864341) (lf 7084360455804573614104) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028197556295) (lf 8265042163909842763828) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167116) (lf 7674593206973476683784) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963870385950048390) (lf 15033720928) (lf 8781695128555888640080) (lf 963870385950048390)) (node (lf 3825639449) (lf 112162266251316) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 9298240000213807661152) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576213) (lf 108861046964236) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88859811120685952419553314) (lf 1080959579020197934) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 516143) (lf 7379481348182792060968) (lf 516143) (lf 516143)) (node (lf 15034212566) (lf 137999715434528) (lf 15034212566) (lf 15034212566)) (node (lf 141304157569216) (lf 82473304375316) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 1071971067906097184) (lf 13356032135)) (node (lf 7449468967) (lf 1080980471888609364) (lf 7449468967) (lf 7449468967)) (node (lf 128106595147913) (lf 8855401020266358947884) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 1130537662458789992) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 663561) (lf 878300893584719896) (lf 1153035866164822072) (lf 663561)) (node (lf 6936804533563976614036) (lf 9298077831044803428376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750395977) (lf 7896125297933001785398) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913796782) (lf 9002893888271801679880) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84122774184073) (lf 878301994170105896) (lf 135255768875116) (lf 84122774184073)) (node (lf 7084382990303170461848) (lf 109964048269376) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1108003719927611542) (lf 1130534357481406472) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986667575) (lf 747675606019473422) (lf 7986667575) (lf 7986667575))) (node (node (lf 8486322024707295297670) (lf 954862082686738484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441906360) (lf 7896026211044618059816) (lf 140750441906360) (lf 140750441906360)) (node (lf 876645) (lf 1130511269615927332) (lf 876645) (lf 876645)) (node (lf 3490059) (lf 1153049057888632852) (lf 3490059) (lf 3490059))))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 134150485868566) (lf 1335431)) (node (lf 7046766601) (lf 107215269249088) (lf 7046766601) (lf 7046766601)) (node (lf 125908377247941) (lf 1008898681950814248) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 1130511270958104632) (lf 7047258181) (lf 7047258181))) (node (node (lf 900812294652502150) (lf 3309923) (lf 101166076067876) (lf 900812294652502150)) (node (lf 7583686701) (lf 116558433779736) (lf 7583686701) (lf 7583686701)) (node (lf 44535388872717) (lf 9298023799943902789678) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 78074452492296) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268876933) (lf 11543273516) (lf 129755526299716) (lf 10268876933)) (node (lf 135802102669479) (lf 131952670539816) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430150867) (lf 8855446067257749012544) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074449) (lf 1153051256106614792) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6510092321) (lf 864785690951942188) (lf 6510092321) (lf 6510092321)) (node (lf 2056383) (lf 138552156323916) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 137998239006734) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 1153022669206519822) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 936839987327189024) (lf 9463472261)) (node (lf 1044936279962468488) (lf 954873085252239432) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118210990497927) (lf 8264925065921484406828) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 1130534361507938372) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758472325) (lf 3252619) (lf 7674737338654227218470) (lf 13758472325)) (node (lf 3691421747) (lf 8855211858086892765208) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323533) (lf 8855446057362144362542) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 9127067656) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615582834835) (lf 13423370312) (lf 134153707094086) (lf 100615582834835)) (node (lf 3825655861) (lf 105564793733166) (lf 3825655861) (lf 3825655861)) (node (lf 117112149942421) (lf 9298113888429124780108) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 9395503116) (lf 16577880275) (lf 16577880275))) (node (node (lf 99517145063557) (lf 810743601377476654) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058221) (lf 6420241649148895789096) (lf 12685058221) (lf 12685058221)) (node (lf 1810645) (lf 1130504671472320532) (lf 1810645) (lf 1810645)) (node (lf 9445872513899808129212) (lf 134149948997646) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617434119) (lf 3375437) (lf 1107993268392067104) (lf 2617434119)) (node (lf 130303739125901) (lf 1135019269370642508) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 7527172396562072010796) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1130534362313244752) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435940873) (lf 3359103) (lf 7674728341350577111096) (lf 5435940873)) (node (lf 93091568025198314593222676) (lf 7896026202248525037592) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100949364644900102929465358) (lf 7896125296833490157620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 9076545756577952743432) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31337759301653) (lf 16107044931) (lf 1153051260938453072) (lf 31337759301653)) (node (lf 3825541145) (lf 123157382692916) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856248672278) (lf 1130484879457419272) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664330421) (lf 9002947933666353479692) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100617059377319) (lf 1135014320159031342) (lf 100617059377319) (lf 100617059377319)) (node (lf 105565935550638) (lf 8855220874082240544808) (lf 105565935550638) (lf 105565935550638)) (node (lf 1585320401457348640) (lf 138001997414432) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1157563658807279808) (lf 1098959680723746836) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 2751668233) (lf 3424599) (lf 15838576672) (lf 2751668233)) (node (lf 96218744414351) (lf 1080981571400237142) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035209) (lf 7379508373079091216430) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 140754334613612) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1543675923) (lf 878307490654584856) (lf 134152767569976) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 1080947480969461784) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7583965261) (lf 1080963973643878454) (lf 7583965261) (lf 7583965261)) (node (lf 131407344877742) (lf 1153030365385375752) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 828746454143238280) (lf 918826688060915747) (lf 135256305746036) (lf 828746454143238280)) (node (lf 864792845495894168) (lf 117660629778496) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761939) (lf 1130484879725854732) (lf 761939) (lf 761939)) (node (lf 135805189939383) (lf 936826793187606542) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 22542605918217) (lf 1080962877555081268) (lf 22542605918217) (lf 22542605918217)) (node (lf 680003) (lf 7527136365566029725736) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 1130533259848810532) (lf 1990885) (lf 1990885)) (node (lf 3211543) (lf 10066591766) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597579) (lf 3473717) (lf 747687700647411744) (lf 1597579)) (node (lf 128104447402149) (lf 1008911876090257472) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 9298113868637915480104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1130531062167699512) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3228009) (lf 127554355527716) (lf 11476770955)) (node (lf 7583834159) (lf 138548666662936) (lf 7583834159) (lf 7583834159)) (node (lf 100344237589254090412032012) (lf 8855337970971087274030) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478797) (lf 6789068426640514777096) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117110136316053) (lf 13087653934) (lf 17181474884) (lf 117110136316053)) (node (lf 135802505322663) (lf 100067101294636) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 8855355999663247949896) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347153) (lf 1153056753664835592) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1368227) (lf 918828892922937388) (lf 1368227) (lf 1368227)) (node (lf 1126004373065187498) (lf 16107044942) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321749) (lf 1130511268139532302) (lf 6510321749) (lf 6510321749)) (node (lf 1711436585663037532) (lf 7674737325460087685134) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 1098969576328445984) (lf 10000375941)) (node (lf 11611234443) (lf 1135017070347386952) (lf 11611234443) (lf 11611234443)) (node (lf 963880284776317062) (lf 7527082324569524437036) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986815079) (lf 1130517868967493702) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 3449251) (lf 8781587019075087368230) (lf 1171471)) (node (lf 16308936883) (lf 7527055291976643887128) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 7896026217641687826484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 140746615422984) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782161559) (lf 1335374) (lf 8781713137456840015942) (lf 118209782161559)) (node (lf 31339772715033) (lf 116559910174766) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470204565) (lf 8855446073854818779212) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 7674584201973245181964) (lf 2007157) (lf 2007157))) (node (node (lf 6641602578041397330052) (lf 864786796906020910) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091053) (lf 7527046293573482151976) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 1130537656821645332) (lf 1826911) (lf 1826911)) (node (lf 210014640521278) (lf 8781713106670514438158) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 1044943972181000224) (lf 10134560903)) (node (lf 1062952877763674276) (lf 117660831105102) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12101424440460528091144) (lf 9298059827641410191404) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577781959) (lf 16846225512) (lf 16577781959) (lf 16577781959))) (node (node (lf 2214699017) (lf 3473791) (lf 7674737348549831868472) (lf 2214699017)) (node (lf 134702322573461) (lf 8265006119719660945432) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843434573) (lf 8265096207105371308084) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 101164197019656) (lf 7584210991) (lf 7584210991))) (node (node (lf 18143619751945) (lf 16913031292) (lf 1153056758496673872) (lf 18143619751945)) (node (lf 101717107974297) (lf 109963377180726) (lf 101717107974297) (lf 101717107974297)) (node (lf 118211661586583) (lf 1130504670667014152) (lf 118211661586583) (lf 118211661586583)) (node (lf 1103514964915290292) (lf 17181016076) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 127005875314855) (lf 864790088998453300) (lf 127005875314855) (lf 127005875314855)) (node (lf 11806208975238779568160) (lf 7379508369780556333096) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 141302345490641) (lf 138004279394336) (lf 141302345490641) (lf 141302345490641)) (node (lf 3416479) (lf 107762072190996) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869319544422404) (lf 3391835) (lf 2097184) (lf 79791760605869319544422404)) (node (lf 131404458746023) (lf 1135039058432458864) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044945627757707400) (lf 819750794927980590) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110461640) (lf 140754334679156) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013723795) (lf 83568118751256) (lf 1153055657374416952) (lf 12013723795)) (node (lf 65424767508519) (lf 9298167903037351002136) (lf 65424767508519) (lf 65424767508519)) (node (lf 101553901350691461298487368) (lf 7527172407557188288576) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584211053) (lf 8781587002582412951560) (lf 7584211053) (lf 7584211053))) (node (node (lf 101165338624136) (lf 954870334661230632) (lf 1153051262549065832) (lf 101165338624136)) (node (lf 499739) (lf 112163608428616) (lf 499739) (lf 499739)) (node (lf 778315) (lf 1130504670935449612) (lf 778315) (lf 778315)) (node (lf 1112522164304265398) (lf 1098956382188863502) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7046766631) (lf 900827140072210486) (lf 7046766631) (lf 7046766631)) (node (lf 1728707) (lf 9298023796645367906344) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 140754334023716) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 90170020102166) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 1106053) (lf 3162407) (lf 107762206408726) (lf 1106053)) (node (lf 2751766537) (lf 900825489529700416) (lf 2751766537) (lf 2751766537)) (node (lf 97926681079912863791333380) (lf 8855337967672552390696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 16845684774) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370117) (lf 3408225) (lf 1108016358136594464) (lf 110511187370117)) (node (lf 1071952929991475342) (lf 95667712540696) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15772262603) (lf 7379562416274619760686) (lf 15772262603) (lf 15772262603)) (node (lf 1080992018976014504) (lf 7674476113383164837896) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10182836929063844724740) (lf 1080947480969371672) (lf 114362363281476) (lf 10182836929063844724740)) (node (lf 101717107957927) (lf 105564391079976) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898653896) (lf 7896125303430559924288) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584194665) (lf 130851011411976) (lf 7584194665) (lf 7584194665))) (node (node (lf 14765162636) (lf 783720904101576748) (lf 1153055660998295662) (lf 14765162636)) (node (lf 11584834534455200006170) (lf 131954818023496) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810643) (lf 1130531059214909452) (lf 1810643) (lf 1810643)) (node (lf 7986815033) (lf 7674593210272011567118) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 11006148640) (lf 2483101701)) (node (lf 128105521160357) (lf 1135012670153392192) (lf 128105521160357) (lf 128105521160357)) (node (lf 56630687899719) (lf 6715398563727063498796) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241477) (lf 140754334187576) (lf 15638241477) (lf 15638241477))) (node (node (lf 909820592747806859) (lf 3309933) (lf 1153055656032239652) (lf 909820592747806859)) (node (lf 7583834157) (lf 8855193843688383250456) (lf 7583834157) (lf 7583834157)) (node (lf 114912724082885) (lf 8855355985369596788782) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792429613) (lf 82472499068936) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822230218758660702340) (lf 12214362166) (lf 8707800060372300988486) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 116559775957036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 9298239987019668127816) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731804368) (lf 1152999579327774732) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 88255274414894044227608610) (lf 1008900880973979692) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074925) (lf 138552693194836) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 1130533258372415502) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719085) (lf 8707800029585975410702) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 140749836845088) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 963882476215304259) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 7896026213243641315372) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 1130534361642156102) (lf 7449927719) (lf 7449927719))) (node (node (lf 11678113930) (lf 3375485) (lf 135251071254566) (lf 11678113930)) (node (lf 1482805) (lf 8855220865286147522584) (lf 1482805) (lf 1482805)) (node (lf 61028331806791) (lf 9298023803242437673012) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127590605) (lf 8560027915313891016712) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870386017198226) (lf 14228676692) (lf 135253889826896) (lf 963870386017198226)) (node (lf 4362543157) (lf 100067638165556) (lf 4362543157) (lf 4362543157)) (node (lf 9003002017000365523092) (lf 9298167936022699835476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566517) (lf 7674728317161321299980) (lf 8389566517) (lf 8389566517))) (node (node (lf 1368103) (lf 107214061289518) (lf 1368103) (lf 1368103)) (node (lf 532543) (lf 9297933724652820332584) (lf 532543) (lf 532543)) (node (lf 778327) (lf 1130531059885998102) (lf 778327) (lf 778327)) (node (lf 141304224555201) (lf 1153055654555844622) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 13959299104) (lf 13355835527)) (node (lf 1433647) (lf 963886874261880899) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 1008900880974069804) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161865) (lf 2097403) (lf 7584161865) (lf 7584161865))) (node (node (lf 663565) (lf 13087473688) (lf 8707800052675719594040) (lf 663565)) (node (lf 134702591025301) (lf 918817892102406168) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192783) (lf 7896107283534492270646) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090799) (lf 7674728314962298044424) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10330428900450345598996) (lf 810740302842593320) (lf 17181769832) (lf 10330428900450345598996)) (node (lf 106115288703129) (lf 123157516910646) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553951430) (lf 16845438984) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974951) (lf 82472901722126) (lf 974951) (lf 974951))) (node (node (lf 8486322024707362447522) (lf 98961281540148) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231151800) (lf 7527091329569755938856) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 17181925408) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178761) (lf 127553281785876) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 127553416003606) (lf 1597573)) (node (lf 57727112224777) (lf 918841539252813888) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840344261) (lf 7896125290236420390952) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1130537658029604902) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 3514795) (lf 91270471270436) (lf 900803497552822404)) (node (lf 3154485289) (lf 109961363914776) (lf 3154485289) (lf 3154485289)) (node (lf 1679437) (lf 7896071250339426730030) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 6051171642093026263048) (lf 15906726059) (lf 15906726059))) (node (node (lf 12147925139) (lf 11274838056) (lf 9002947964452679057476) (lf 12147925139)) (node (lf 105015777091735) (lf 116559507521576) (lf 105015777091735) (lf 105015777091735)) (node (lf 131956429430984) (lf 1080969471202017344) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419363565) (lf 8707908112678497615880) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 4362346521) (lf 819749701120606252) (lf 4362346521) (lf 4362346521)) (node (lf 2056381) (lf 117661435084876) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1130538755796418572) (lf 1827019) (lf 1827019)) (node (lf 206716105818168) (lf 7674674275065304383502) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 1098968476816801824) (lf 2483200005)) (node (lf 1044936279962468516) (lf 109962102161480) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 98531217821732469624815622) (lf 783720898397323308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 16845930564) (lf 15906676901) (lf 15906676901))) (node (node (lf 13758472331) (lf 3309935) (lf 9076626837863919976486) (lf 13758472331)) (node (lf 925761) (lf 7527046284777389129752) (lf 925761) (lf 925761)) (node (lf 121510062301381) (lf 8265096203806836424750) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091627) (lf 747672307484590088) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10256777027746147745798) (lf 13087801408) (lf 127556637229126) (lf 10256777027746147745798)) (node (lf 35737953558581) (lf 138550008840236) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308434414017740820) (lf 1135019264605536332) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577896691) (lf 747674506507845644) (lf 16577896691) (lf 16577896691))) (node (node (lf 99517413531813) (lf 1135001675037114412) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559213) (lf 131956428636256) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 140754333843470) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345131228) (lf 127552879132686) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764803079) (lf 3424585) (lf 1044942872669356064) (lf 4764803079)) (node (lf 7315234829) (lf 1080976073842098252) (lf 7315234829) (lf 7315234829)) (node (lf 44535120453641) (lf 8265006130714777223212) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 16846028880) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435940877) (lf 3473789) (lf 9076897053841562697766) (lf 5435940877)) (node (lf 64324987297813) (lf 7527082313574408159256) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028197523471) (lf 8855337974269622157364) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167084) (lf 91268592222216) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 15033172035) (lf 1153049061915164752) (lf 1253401)) (node (lf 35737953443865) (lf 12080234548) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426780905495) (lf 138001057775643) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 9002902897670079692812) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88859811084653856798556166) (lf 1080971124630487086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575607) (lf 783718699374067752) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 137999849668640) (lf 1843297) (lf 1843297)) (node (lf 141304157438144) (lf 1153003977911222292) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 7305658333200028598407) (lf 3490133) (lf 1098992666072973344) (lf 7305658333200028598407)) (node (lf 7449468943) (lf 1135023665269669972) (lf 7449468943) (lf 7449468943)) (node (lf 128107132035269) (lf 8855446056262632734764) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 1130538761970434152) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 663585) (lf 878301993096364056) (lf 127555697705016) (lf 663585)) (node (lf 9002857885867424759972) (lf 954846689524039704) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448841) (lf 8265060179407863906358) (lf 5436448841) (lf 5436448841)) (node (lf 1080995317913796782) (lf 1153029265873731592) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 101715094462613) (lf 864783498371137576) (lf 17181802604) (lf 101715094462613)) (node (lf 864792845495992488) (lf 112163071557696) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1108007568553853078) (lf 1130537656016338952) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986896951) (lf 828740400520101902) (lf 7986896951) (lf 7986896951))) (node (node (lf 1384489) (lf 954870335466537012) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 8264961092519480180776) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1130512369127571492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 1153051256911921172) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 135249997512726) (lf 1597575)) (node (lf 57728185999369) (lf 954868679756505152) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 1080956277062484008) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 1130512370469748792) (lf 7047258149) (lf 7047258149))) (node (node (lf 900812294652502148) (lf 3342691) (lf 8560118002699601379364) (lf 900812294652502148)) (node (lf 4362461225) (lf 117657945423896) (lf 4362461225) (lf 4362461225)) (node (lf 59928820162573) (lf 900815588220796974) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 8707502788712033533960) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12147957909) (lf 13087637548) (lf 130855037943876) (lf 12147957909)) (node (lf 135802102669463) (lf 138549740404776) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309199059) (lf 9298167925027583557696) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363537) (lf 1153052355618258952) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 303139) (lf 878307491996762156) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 14227767374) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1130493675953225742) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 107761669537806) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 11140382752) (lf 10000343173)) (node (lf 1044936279962452104) (lf 963880277192015939) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 127007083520135) (lf 8855220876281263800364) (lf 127007083520135) (lf 127007083520135)) (node (lf 9003074085041038983332) (lf 1130537660042870852) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835717) (lf 3375481) (lf 108862791794726) (lf 112711552835717)) (node (lf 7717953587) (lf 9297933715856727310360) (lf 7717953587) (lf 7717953587)) (node (lf 121509793800333) (lf 9298167915131978907694) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 1044909887320227848) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118207768879251) (lf 13691543628) (lf 135253218738246) (lf 118207768879251)) (node (lf 35737953558569) (lf 109962840309806) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470319253) (lf 8265105227498765598796) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880243) (lf 1062926485121400844) (lf 16577880243) (lf 16577880243))) (node (node (lf 125906229469349) (lf 878300895061114926) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548469) (lf 6641602578033813061672) (lf 1548469) (lf 1548469)) (node (lf 16980353229) (lf 1130517865612050452) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 135249460641806) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764917767) (lf 3391821) (lf 140750642249760) (lf 4764917767)) (node (lf 130303739076749) (lf 116553870327875) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 900814488709169196) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1130537660848177232) (lf 16577847527) (lf 16577847527))) (node (node (lf 270351) (lf 3383707) (lf 107764488110136) (lf 270351)) (node (lf 101716973740197) (lf 8264961083723387158552) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 8265060178308352278580) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 1153012773199069192) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 18143619768329) (lf 16107724912) (lf 1153052360450097232) (lf 18143619768329)) (node (lf 94298575369917379513745432) (lf 131953475846196) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 12618104419007622332438) (lf 137997836353544) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1135041812513980628) (lf 1153035863212032012) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 96218610196615) (lf 819754099167117364) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581121) (lf 9297942731852075089960) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600452128) (lf 138002668584992) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3187075) (lf 140747420729364) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899151881) (lf 3473751) (lf 15972810784) (lf 4899151881)) (node (lf 131403384971431) (lf 1135024762163740739) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044949476249747652) (lf 810743595673223214) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789388457) (lf 1130537662861443182) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10134659219) (lf 900827138058944536) (lf 135252279214136) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 1134990677303214104) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223433) (lf 8265105215404137693238) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 114358336749576) (lf 1974385) (lf 1974385))) (node (node (lf 84122707067016) (lf 918841537642201128) (lf 17181868148) (lf 84122707067016)) (node (lf 864792845361676440) (lf 123158187999296) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761931) (lf 137998104789004) (lf 761931) (lf 761931)) (node (lf 135805928259798) (lf 9529720846) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 57727112241189) (lf 1080962874132160564) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 7896071247040891846696) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1130534359360454692) (lf 1876163) (lf 1876163)) (node (lf 3277079) (lf 1098960780235374614) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335443) (lf 3506485) (lf 828752495148040224) (lf 1335443)) (node (lf 101716168335497) (lf 1008913531800387648) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670170696942895236) (lf 8855401018067335692328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 1130533261190987832) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3309929) (lf 129753378816036) (lf 13624254603)) (node (lf 925743) (lf 6641584554839210524696) (lf 925743) (lf 925743)) (node (lf 100344827885064449117683724) (lf 9298059828740921819182) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478765) (lf 81372987424776) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12147925125) (lf 12080021539) (lf 8707908145663846449220) (lf 12147925125)) (node (lf 135801968320663) (lf 105564659515436) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309182611) (lf 954873077803106376) (lf 16309182611) (lf 16309182611)) (node (lf 141303419314385) (lf 639588115048153100) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1400995) (lf 918841537910636588) (lf 1400995) (lf 1400995)) (node (lf 1548349) (lf 16912449614) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1130512367651176462) (lf 6510321741) (lf 6510321741)) (node (lf 1711436585663037500) (lf 108861181181966) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 140748628738080) (lf 11074117765)) (node (lf 15772000427) (lf 112155421147203) (lf 15772000427) (lf 15772000427)) (node (lf 1035937878814244998) (lf 8264952087519248678956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 13288128539) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301985295) (lf 3506553) (lf 1153035864956862502) (lf 5301985295)) (node (lf 12282388627) (lf 783709903281045528) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 8264961099116549947444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823917) (lf 6125057697579801018376) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782145171) (lf 639043) (lf 127557308317776) (lf 118209782145171)) (node (lf 3825655849) (lf 117659421818926) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269653364932) (lf 1080981565829988430) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566579) (lf 90169349013516) (lf 8389566579) (lf 8389566579))) (node (node (lf 8412526040113757855906) (lf 900815593925050414) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 2072765) (lf 774711500119310376) (lf 2072765) (lf 2072765)) (node (lf 6510338135) (lf 1130494776001740822) (lf 6510338135) (lf 6510338135)) (node (lf 210014103650366) (lf 1153051256509267982) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 1062958370958917664) (lf 11208302727)) (node (lf 1062944631225090188) (lf 123151745400899) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12101532526851584983048) (lf 918828887218683948) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16577781927) (lf 16846258284) (lf 16577781927) (lf 16577781927))) (node (node (lf 106505) (lf 3506559) (lf 108863999754296) (lf 106505)) (node (lf 103916265447589) (lf 8855301930079440338968) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436465229) (lf 9298167918430513791028) (lf 5436465229) (lf 5436465229)) (node (lf 7449960527) (lf 8560117987306438590472) (lf 7449960527) (lf 7449960527))) (node (node (lf 31338296188949) (lf 774711505823563816) (lf 129757942218856) (lf 31338296188949)) (node (lf 106115288719529) (lf 112162400469046) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116164759) (lf 1130511267736879112) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298262528114529304756) (lf 9076897039547911536652) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100617059360903) (lf 878307492533633076) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744825) (lf 7527082322370501181480) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345474257) (lf 138004547862560) (lf 141302345474257) (lf 141302345474257)) (node (lf 3449251) (lf 1153029266679037972) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92919001325703) (lf 3490139) (lf 140753058463776) (lf 92919001325703)) (node (lf 131403384938639) (lf 1135039055815114819) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249747592) (lf 7896026214343152943150) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1080992019110461608) (lf 140754334695542) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14161207443) (lf 107212584894488) (lf 7674737355146901635140) (lf 14161207443)) (node (lf 65424767508503) (lf 94569274638376) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556937) (lf 900825483825446976) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 9002947931467330224136) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 221195) (lf 963862685005930536) (lf 1153052362060709992) (lf 221195)) (node (lf 516147) (lf 13422411848) (lf 516147) (lf 516147)) (node (lf 778267) (lf 1130511268005314572) (lf 778267) (lf 778267)) (node (lf 135805122822326) (lf 140747018076174) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 31338833174537) (lf 963870381587324982) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 7527172394363048755240) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1130504672680280102) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 91269531746326) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1138821) (lf 3211559) (lf 108861718052886) (lf 1138821)) (node (lf 7046766629) (lf 900827140743299136) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115941660810297348) (lf 9298059825442386935848) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1130531060959739942) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111941) (lf 3440993) (lf 140753461166112) (lf 110512261111941)) (node (lf 1071961176664260750) (lf 98966247473176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758980235) (lf 7527136368864564609070) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 76974940848136) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268876947) (lf 1134990677303123992) (lf 8560226106682844512324) (lf 10268876947)) (node (lf 101717107957911) (lf 109962437656616) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159329734856) (lf 8265060184905422045248) (lf 123159329734856) (lf 123159329734856)) (node (lf 7584194641) (lf 134149546344456) (lf 7584194641) (lf 7584194641))) (node (node (lf 14765490324) (lf 878297596391964716) (lf 1153056760509939822) (lf 14765490324)) (node (lf 1564861) (lf 138551887888456) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1130533258238197772) (lf 1810635) (lf 1810635)) (node (lf 7852597305) (lf 91268994875406) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 1044925280483049504) (lf 4630585349)) (node (lf 128104447385737) (lf 1135014321366990912) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821735768226848834) (lf 7084333445201925619756) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241445) (lf 1130512371275055172) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3211631) (lf 7674674288259443916838) (lf 1155085)) (node (lf 925741) (lf 6420241640352802766872) (lf 925741) (lf 925741)) (node (lf 114912724082829) (lf 963865983540903982) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 9076473698983914684424) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 13087719478) (lf 8781587036667273412678) (lf 1237015)) (node (lf 9076653869361651826838) (lf 117659287601196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262509879364) (lf 963882476215320652) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153054011597586640) (lf 1153002877862707212) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 88255274378863047984037892) (lf 1080958479508570156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107765) (lf 123159664394326) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 1130534357884059662) (lf 15101305045) (lf 15101305045)) (node (lf 141304224719037) (lf 8781587005880947834894) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1105927) (lf 3293511) (lf 891820483057057824) (lf 1105927)) (node (lf 1417261) (lf 1008918473160097859) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 8264961094718503436332) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 1130537660177088582) (lf 7986798663) (lf 7986798663))) (node (node (lf 11678113926) (lf 3391869) (lf 17181229094) (lf 11678113926)) (node (lf 31339638464533) (lf 9297942723055982067736) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523106831) (lf 900818886755680308) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127590573) (lf 1153011673687425032) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7896026202252887867526) (lf 14362001475) (lf 17181573200) (lf 7896026202252887867526)) (node (lf 31339638497305) (lf 105565196386356) (lf 31339638497305) (lf 31339638497305)) (node (lf 1098999269653250196) (lf 9298239993616737894484) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7852433461) (lf 107761535320076) (lf 7852433461) (lf 7852433461))) (node (node (lf 30239724216359) (lf 954858784151855150) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309039) (lf 6715398561528040243240) (lf 4228309039) (lf 4228309039)) (node (lf 778319) (lf 1130534358420930582) (lf 778319) (lf 778319)) (node (lf 141303419248833) (lf 1153056754067488782) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 1044949469739221024) (lf 11208417415)) (node (lf 3154468903) (lf 1008922871206674499) (lf 3154468903) (lf 3154468903)) (node (lf 128107132035271) (lf 1080958476085739564) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584161833) (lf 1130533264412213352) (lf 7584161833) (lf 7584161833))) (node (node (lf 270345) (lf 878296495538143256) (lf 9002947957855609290808) (lf 270345)) (node (lf 134702859460757) (lf 8265060162915189489688) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223439) (lf 8855337975369133785142) (lf 6510223439) (lf 6510223439)) (node (lf 132507192058031) (lf 107761266884616) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10330428900450345598984) (lf 878300894658461736) (lf 130857722298476) (lf 10330428900450345598984)) (node (lf 101716973658265) (lf 131953610063926) (lf 101716973658265) (lf 101716973658265)) (node (lf 999917328870719638) (lf 1130531058946473992) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974935) (lf 9076473702282449567758) (lf 974935) (lf 974935))) (node (node (lf 8486285992611741450374) (lf 107214463942708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140750441922748) (lf 819747496393097256) (lf 140750441922748) (lf 140750441922748)) (node (lf 140752589668560) (lf 1130494776941264932) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211529) (lf 129752305074196) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 129752439291926) (lf 1138823)) (node (lf 3825541129) (lf 105564055650368) (lf 3825541129) (lf 3825541129)) (node (lf 112713432342661) (lf 8855355982071061905448) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 1130538757541249062) (lf 7315726437) (lf 7315726437))) (node (node (lf 900812293645844612) (lf 3539297) (lf 8560036937906308562980) (lf 900812293645844612)) (node (lf 4362461229) (lf 112160387203096) (lf 4362461229) (lf 4362461229)) (node (lf 59928551710789) (lf 8265006131814288850990) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 6789041405042750504968) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408787) (lf 13087604776) (lf 1153035866970128452) (lf 14295408787)) (node (lf 135802505339063) (lf 117659019165736) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080987069898653896) (lf 9298113881832055013440) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107217) (lf 9076842994153359736840) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6509830169) (lf 878301994438541356) (lf 6509830169) (lf 6509830169)) (node (lf 1564851) (lf 123158993305676) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 140754333827084) (lf 2056415) (lf 2056415)) (node (lf 206716105719864) (lf 101164599672846) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 140748494503968) (lf 4630683653)) (node (lf 1044928033423917192) (lf 109956397858883) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 98531217821735768159698950) (lf 7822203208151649861676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547845) (lf 1130531062973005892) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835723) (lf 3342703) (lf 107763280150566) (lf 112711552835723)) (node (lf 11216124835161132335144) (lf 774702704026288152) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 130306155323589) (lf 9298113871936450363438) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 828737101985218568) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 84023517546404981246148614) (lf 13423108168) (lf 129755660517446) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 98967723868206) (lf 31339772813353) (lf 31339772813353)) (node (lf 12544308438262509764628) (lf 7896161338824648720460) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16443662547) (lf 828739301008474124) (lf 16443662547) (lf 16443662547))) (node (node (lf 95119098552453) (lf 1135001672419401772) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581245) (lf 138553498501216) (lf 1581245) (lf 1581245)) (node (lf 14832804045) (lf 1130493676355878932) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513900345131196) (lf 129751902421006) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617368583) (lf 3457353) (lf 1062957271447273504) (lf 2617368583)) (node (lf 59926403915789) (lf 1135019267223158860) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 8855301941074556616748) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1130531063778312272) (lf 16577798375) (lf 16577798375))) (node (node (lf 2214715401) (lf 3506557) (lf 1153055656166457382) (lf 2214715401)) (node (lf 93091568025198314593337380) (lf 8264952076524132401176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929465414) (lf 9298059832039456702516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855504637150434525356) (lf 8560036922513145774088) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 18143619768341) (lf 15033983072) (lf 8781713142954398154832) (lf 18143619768341)) (node (lf 4362543145) (lf 116560312827956) (lf 4362543145) (lf 4362543145)) (node (lf 12618104422856248672326) (lf 1130480481410842632) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664461525) (lf 114358605185036) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88859811120682653817520134) (lf 1135002774548742190) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575599) (lf 7895990182247599030312) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 138001057775648) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1157563658807279808) (lf 828743699054985236) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1122313) (lf 3359063) (lf 140751447654432) (lf 1122313)) (node (lf 61026049810471) (lf 1135023667417153620) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455598217) (lf 9298167914032467279916) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404841) (lf 1130534364192292972) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10035389081661311385608) (lf 864780748853870616) (lf 129754720993336) (lf 10035389081661311385608)) (node (lf 9002857885867424759956) (lf 963853888912998424) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192781) (lf 963870381587415094) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957436268718) (lf 108860778528776) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 101715094462601) (lf 878307491728326696) (lf 135255903092846) (lf 101715094462601)) (node (lf 864792845495992472) (lf 12885540928) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798001593970114710) (lf 1130538755527983112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 882783596853854222) (lf 7986667575) (lf 7986667575))) (node (node (lf 2751782949) (lf 963869282075697204) (lf 2751782949) (lf 2751782949)) (node (lf 581699) (lf 8855256902879259574312) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 16845668388) (lf 1892581) (lf 1892581)) (node (lf 3195157) (lf 828744798566613014) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 17181098006) (lf 1204363)) (node (lf 101716168335525) (lf 963875879145463872) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172896167502018) (lf 8265096200508301541416) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 1130517868027969592) (lf 7315693637) (lf 7315693637))) (node (node (lf 80396297311661228071944203) (lf 3178857) (lf 107763145932836) (lf 80396297311661228071944203)) (node (lf 385065) (lf 123155503644696) (lf 385065) (lf 385065)) (node (lf 59928551661581) (lf 7822320302841473335342) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 9002650693891923230728) (lf 1941613) (lf 1941613))) (node (node (lf 14295441557) (lf 11678277678) (lf 134153572876356) (lf 14295441557)) (node (lf 135801968418983) (lf 95669054717996) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916691) (lf 9298239982621621616704) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 9076897037348888281096) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 319523) (lf 900814494413422636) (lf 319523) (lf 319523)) (node (lf 2056371) (lf 14362001486) (lf 2056371) (lf 2056371)) (node (lf 1126021967398977738) (lf 1130494775464869902) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 2056427) (lf 8707745986390446866446) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 1044926379994693664) (lf 11074084997)) (node (lf 1400875) (lf 1080973872671359048) (lf 1400875) (lf 1400875)) (node (lf 127008023044231) (lf 7084360466799689891884) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 1130538759554515012) (lf 1892455) (lf 1892455))) (node (node (lf 13758734477) (lf 3408249) (lf 114360350015526) (lf 13758734477)) (node (lf 12282405043) (lf 7084333434206809341976) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 7084369478396991160372) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1062924286098145288) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615582834823) (lf 13690830915) (lf 17181491270) (lf 100615582834823)) (node (lf 35737953558553) (lf 112161863598126) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206597) (lf 8855401037858544992332) (lf 134705007206597) (lf 134705007206597)) (node (lf 16309182643) (lf 1098955282677235724) (lf 16309182643) (lf 16309182643))) (node (node (lf 99517413499013) (lf 819750800632234030) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091061) (lf 7084324435803647606824) (lf 16980091061) (lf 16980091061)) (node (lf 1810637) (lf 16845537300) (lf 1810637) (lf 1810637)) (node (lf 210014640652382) (lf 17181032462) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 4765048839) (lf 3440973) (lf 936857579513495584) (lf 4765048839)) (node (lf 130304812884109) (lf 116561319460942) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729796874249) (lf 7822320301741961707564) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 1130538760359821392) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436088335) (lf 3408255) (lf 8560172056890246201400) (lf 5436088335)) (node (lf 101716973740181) (lf 7527136356769936703512) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523156041) (lf 1008905279020580916) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 7231952413996934955016) (lf 1957999) (lf 1957999))) (node (node (lf 31338296188951) (lf 16912769148) (lf 9076897076931306881104) (lf 31338296188951)) (node (lf 106115288719541) (lf 138550545711156) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104422856248573974) (lf 1130493675550572552) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135041812513980596) (lf 127552744914956) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 127005338443943) (lf 878301994975412276) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362575905) (lf 6715425583125804515368) (lf 4362575905) (lf 4362575905)) (node (lf 1585320401457250336) (lf 262171) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195139) (lf 101165002326036) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4899282953) (lf 3490135) (lf 16375513120) (lf 4899282953)) (node (lf 131403384971407) (lf 1080987063388209219) (lf 131403384971407) (lf 131403384971407)) (node (lf 936859236700815496) (lf 8264952088618760306734) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108474212521) (lf 1130538762373087342) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013707411) (lf 918817891968114712) (lf 17181376568) (lf 12013707411)) (node (lf 1499191) (lf 8265096191712208519192) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 8855401025763917086774) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 8560226073697495678984) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101165338640532) (lf 107213658636328) (lf 17181884534) (lf 101165338640532)) (node (lf 516157) (lf 131954281152576) (lf 516157) (lf 516157)) (node (lf 761883) (lf 1130493675819008012) (lf 761883) (lf 761883)) (node (lf 135805928259766) (lf 1044913185855111182) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 3825541159) (lf 1135006073083625524) (lf 3825541159) (lf 3825541159)) (node (lf 1630403) (lf 8265006128515753967656) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1130537657895387172) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 1107967979624333334) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597587) (lf 3522869) (lf 882795691481792544) (lf 1597587)) (node (lf 128105521160359) (lf 1080969474624847936) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 8855446054063609479208) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1130534360702631992) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3178861) (lf 135250937036836) (lf 11476787339)) (node (lf 368681) (lf 6715371531134182948888) (lf 368681) (lf 368681)) (node (lf 100344827939109294114947084) (lf 918829986730311726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930637) (lf 1153002877594271752) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295408773) (lf 12080930868) (lf 1153049061109858372) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 109962706092076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929188018558074372242) (lf 1080973869248528456) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107210014928) (lf 6789041407241773760524) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1466531) (lf 94563235029036) (lf 1466531) (lf 1466531)) (node (lf 4362575925) (lf 117661971955796) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 1130517865209397262) (lf 8389402717) (lf 8389402717)) (node (lf 1711436585662906428) (lf 9002902898769591320590) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 936849882931986464) (lf 13221601413)) (node (lf 11745452171) (lf 112163272900684) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 9297969755648862617644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 16845946950) (lf 7047274535) (lf 7047274535))) (node (node (lf 95667109314694) (lf 3539321) (lf 127554489745446) (lf 95667109314694)) (node (lf 16308953267) (lf 7822203197156533583896) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132620) (lf 7822284277342989189172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 6789140484234552836104) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782145159) (lf 1597518) (lf 129756331606096) (lf 118209782145159)) (node (lf 3825655833) (lf 123156980039726) (lf 3825655833) (lf 3825655833)) (node (lf 990909030104334484) (lf 1080987063388209230) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852679253) (lf 7674674273965792755724) (lf 7852679253) (lf 7852679253))) (node (node (lf 8412490009117514285188) (lf 900827139535339566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 7895981175048344272936) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 1130504671606538262) (lf 6510338127) (lf 6510338127)) (node (lf 1720439936224313406) (lf 9076870019049658892302) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 13355786375) (lf 3408207) (lf 1071965570347876384) (lf 13355786375)) (node (lf 1062952877763674252) (lf 131954482479182) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12101532530700077006856) (lf 7822338316140471222316) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15503777959) (lf 16846274670) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435924489) (lf 3539327) (lf 1153030368606601272) (lf 5435924489)) (node (lf 103916265447573) (lf 9298023787849274884120) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750412361) (lf 8265006136212335362102) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927759) (lf 9002839845076273135624) (lf 7449927759) (lf 7449927759))) (node (node (lf 31337759285257) (lf 878296496611885096) (lf 130857453863016) (lf 31337759285257)) (node (lf 106115288719513) (lf 12214452278) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804653068487) (lf 1130512367248523272) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041811574325428) (lf 1153055654421626892) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 127005875364007) (lf 900818886352986164) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197728441) (lf 7822230227550390878248) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942032) (lf 138004682096672) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3482023) (lf 108861583835156) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187370119) (lf 3539291) (lf 1071986461069115424) (lf 110511187370119)) (node (lf 131404458745999) (lf 1135039060579942512) (lf 131404458745999) (lf 131404458745999)) (node (lf 1044949476249731208) (lf 8264961095818015064110) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8855486620552901755048) (lf 5239505895649074839560) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 945853788350218387) (lf 954846689523949592) (lf 108864805060676) (lf 945853788350218387)) (node (lf 65424633159703) (lf 95668786282536) (lf 65424633159703) (lf 65424633159703)) (node (lf 132505178579145) (lf 8855337980866691924032) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211049) (lf 1153035862943596552) (lf 7584211049) (lf 7584211049))) (node (node (lf 12684796045) (lf 963877533915988008) (lf 1153052362329145452) (lf 12684796045)) (node (lf 516123) (lf 116561655005256) (lf 516123) (lf 516123)) (node (lf 680011) (lf 1130512367516958732) (lf 680011) (lf 680011)) (node (lf 1112522164304265398) (lf 7674584203072756809742) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 57728185999399) (lf 1080971125167358006) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412161093) (lf 900812289685913640) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 1130511269750145062) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 101165136543766) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p39195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x450c89e41a7832a00a412781a6a287450c3c390e0a58311bc96092eaa5df1cb48f652ed81ea0492975c0ed01c23d3a974c0ed01aa038479052e782420bba972c099017d4b06237808125814b8e04c80b88efb1e4c3e647798ef217ec3be52e18d921f2296fc10f25994b7654c818f175907ae0cd865d03d54b6e1e79220a5834afc96052d98b5a178296bc39104b54b56647829d1a2517a61c5839107cd179e2f485830bcd20a646f8385106e20a2969c30325a32364411c8bb1045455e3b491568a3b0fd42f9851d083e16cc0878540a59f0fd4317841f0b6614ec0c352cd8b66061a965c5ef0dd54b2696392c903262a2a964ca97258f063c0c68b74a58b1ddc3ba831d0acd4b0e18a8566a58303b406a8fa2a57f026406052bd833a08ec01052bb8c9a1ba295cc2fb039d4ade1e783e0a56b004c30552b38c9610ae1f7842aa56345cc3c390f4a55f195c37452ad87de015c21652ab856e0e6a954c78321d94a9e0cd86590c151f9637787e4a54b087432c805d03cd4a2e32c928a902722cc40952a38cd60734950c6ef112d203e460880e91a7234c46a88649da707ec1098ed2a53f1e046f0529d8f02395a94dc4570896357a94cc23905014a5e71082c71b754a563a18dbaa527149c948c8cb10d322ec434528f80721072946c78120d94a2e38686e8a513182c3ca87330b2d3386326867c918f0d4419f8ce08357065490081aa8fb7231c3ed88850ba522e6465878d0fbb1f7445c52878b3e1e6a202c3ed0809109e1f78426908323044205027a50e40dc0f79026a50f081c0fd901aa50b06540d3528380b602327e4c15b02aa05847e4528185021bb293fc64d0cf549f61f6861308a2101293dc239013e02fa93cd27901ca032c7b952799e3a036479852778ea61ec293ac5af081612ea939c74f0e96182a938c7670f6d49be1d486a70f41128e445888d1065127624e857509451ece2da87b287d71e4c3d887b30e5a18a430543e9833200dc31882e30446070204ac3eb070e0fa2049c095000a024a3ecc04308311f5e00b80110181000e00187d90fad49b6347848aa4d7027425380b8888301a422052698baa499e3de9265a33a220a3fbc8bb0fed11061fb85630cb61102931c625082d49860cd8311043e07a292fc615034d497629885370b2d496e04f8273017d4966311867ca4af0afc1cd52558f0a4312929c2b7064149460218124a49f3ed47d687851f1d20964558824a49b144c2cb524b847209623f7c8c30fdd49263198045083520fe440883e8fff230c3ff5247865a2a72922c4672487194491e524181ee0e6a91fc0a1018110ee1fb843aa47b0fdc21e523b8cae197c141523587ee48d291cc1af004146be00b814090c346bc43052378d121ba291ac65f087948ce32e81e8a463066c0f5522f81f60502916c0f5028148ae27e85e0a45316b48c852278772462a912c11f021e008208cc10b02320082911c6010ead488611c8286a31716cc8c5521f8b5e14fa90ec65b24370fdc2205219a412175290bc3f70cbe110290ac19b0cbe07aa909c3af07cd48461d883e690bb235442e48a39166228a40fc72d0ea91f863f0881ea41f1e4c3d9483b918620ea906c65f03d1482e45188b3107921be46a886e8fbf1f7c4305209a3422212903c86f11aa231243bc88d10ed21ce3ee8872a40b16dc901c3af0311480641f8881100547fe1d691dca32716dc8c94c498b7231228fec239239947ee41d88c3113131261de818898831d141d3879e9123224428084fd0b5231243e28c409a4b0ebc1f04ccd8d121b3262dc8191176232a620c3af07c20cac6668d2523360d741539193030e316c61c8c55188204043a283a70b8e0f243b482b323f533361d783e10656464c62c829f180a466c1ae8ccc9a4b0aac15391931771339e3ca872f0b2d333668f8d25199a339c2e381870e8a0e9c1e48769056604048fdc7bb05a247e646988d5102947de11c8282a3eb193c33d51f38bde1dda342d0710f0e4102341c6830bde1a128f8c5fb0c021ba28f7c5ef0be21ba262dc2a718b5469e2e391a6a3db19543bb51eba33a23128f4c5c70db21eda8f3c3ad07c147961b483e0a3b30d948cc4c498a0213f42d491d91891478e1948395051547668c991d8a3c302cc0c451df833a067c1cd51dba3b60f6a8eec23904bd476e8ca87bca3b30ab41518c58a3af1e0c82051d58f260eec36487b4a3a71e0483851d180c203023f1c7e310420c0a8e7d1bd07b547360d683b304b1472e41788179192205a8e4c3f907f6165a8e3c2b305a14716288852aa38714442a951c1856e46fe11c83b3073546f68d0882ea3772a345a491b9876a04540c351b7831206141da8124a36b0d840bc51b3823605ea8d8c6230cf533fe317841c8de31ff4377c8c11009031e37785f90de10316062800f018d312667f9193054e31228d5c2ad1709224627e850111222e1241ac7e11069224627e850123560ab45b547d58faa22442f651af9162236a8d6c07d026e05e28d5c3cf170a46a614e8b34a34f1b643de51a581ea00828d1c5130a81468646488c6a33f0164060519d91aa234a8cdc36323330eac1f051978766096a8cac8d311aa20b28c9c0b723230ee40c4518f8b7e17528c6c6010be20ef42dc818723161ed408a875aa317045c0c35189811205ea2ecc4850971175e2ec85710bad) (ReplayFast.packedGroup 6 0x1f1c04a48498b5a0612406c849101a073293bc21103ee423a938c65903cd425e84c8445212d497e32f843ea4ab194421f51e18cba4b123f2c04b0fc9463631f92a2a153183c9cb50238c864d0a28ec0090a39235692a90a891931e5c8c646858d0a41da45dc3f5278922c637d90228fd30fbc3f4489380ae4e4a446c7812551222e0ca925e829305840a448818f2649da43fc5c524e120de2db91e0834b06540d241a9832a06a2201c3ed080510261f6840883a3065c0e841c9832e0722216c3ef085907360cb81cc8397065c0e5442987de10a2217c3ef085d1fee41b87fa8fdb20dc3f6487b911a21ea04bc88d012d21f6446888a90db2234436485b911a216a428c88d10a11fe644687f8908f2204423485991622162427c8b1109d213645d884c903322ec40c47eb91921faa42ac8c910a921e646a88789043235441045ed912617b22c0c87f0b0121e643c858090f721f42c047eb90f6160204bc7eb012d4f263258057098e10aa9e3c65708714d1602b934485eb0fdc17a530b83324c2a952c19b2549069e30c81a6a567015c959526d87f249b23d9c7930f651f661fa87d8a3cf0f3c8f3526387ea498a92dc06324b51ce63ca8738848b067412241e78336079a0f2c19b03c9122e1fc848a838706640e141c1833207020dec199037906fe0cc81be83c7066c0f1441987ea106220fc3f5083d1a563cb86948f631e4c3d847af8f261eba3d6c7930f5910fe1fb843e8587067c161451f87f6147a0ddc19903751ed63c987b488370fd420d441787ea105a18ec06706394d6632d9358a4c3019c930521580d64852924c3f5249147562da91d4a78b12c420d53c3872a0e4419053c18a2615929dfc6f50dd1098e16d839a84bb09741c58262a77b119491e53bb80be486a9dcc65b24794a8e0fd92a2a76f017c9dac65724794db634486caa38318ac9b6427b87a247020f4c21d00ba066c952865904ea09ec0f453b3858a0492415c05d043a4d5a406c82b10194e5e1089396a6f307fc9bc41e983d24ec6182839aa75f195499d91eca75b19543ba52a3832e09ac37f92a2a7574a8433552698b8249a29d4c08b2467001c061431d83360c749195339a67219aa3f8c7f1112d4e9e0cd83130cba079236ac5b70da94d5e0cd9356a74b2214433c8c910cd485e0359216a60f03e42cb45398a724c1a9d1c19704e20732203c3ed080d073e0cb81cea6f3065c31f9378a72b0edc1cd5343832e4e541389342a69f18a49a7520d83364832947c197251d4836188920ca74302742cb539f80ca486a9cec6130c721bfc33553578cba4d5a9cdc65d0ee94e663458596a72f1c1433548af82e222ba2acc55f0ab1225640685ed105622529acc3f700d2158c21f53378b5e1502461c651087b0fdc02f843c916708ac34048a191862282454c8b31151408e1268617092e4dca457c0350121209e371880d105622ba1c2c8d5104e0e127bfc443011d3cee32893589d833cec76080591efe03548114ec1a66e3b029cac643099a10aa9c9c2f926894e4601a808ca71f1cb43bb4f3ba04603540708f7f257e3cea9c6c3f70ca211ac21e538b833648329c4c16b0121151e01a808a8a87150c2c28546a70f04942d99202883b0fd420e53858b6606129c1c6232703193c33e537f8b2216342b2537d875e060a407c395050120164078804a6f70e2c14048c1879a0c7c1c483e08fe323043f8537985f2073a9b6c3f5007e4db29bbc2e506e90b7e16f82d707354dd612b86cca573065c95c53738d0e1aaa097c0f3025d4dc6183839aa6df09940615341a682211a9b6c4b708354d6631293588ab315642cb536b827605e29b4c73107354d9e3d287ca862f0c5c18d839aa6cb066c0f453638ca2118c3128680a6c3211c371888111594d7e0cb804b2573192495c535d8d121b3a9adc26b0dc54d66231867aa6af0c4c0f4535587da009c20353538e161bb632686eca6a31c2c91b534f8e5a1e943aa534d8ac2165a9a5c24107354d260cb864905fe073a9a3c72d0ee94d160cb864b039d49863299260a687211c0e693419102202a99fc58d09714cf632a877f2677180437953399082225a99bc0e720454a3e13581cc8adb0fdc232928e8ad715ac2c5856ca46b01ac91a53358a2615a267fc3f519fd4cce17f88aa8fd3191c2a6842c864f22043f44325864a0e3c193533180664b8a997c6230d0122ae0cb88aaa65b00240028140a65700140a147e5832e07f40e687e500f522ae31f8053039d10e61fb84388feb22ac3fa42f580ca10f2178c2f507120bc2994c5a7264f17242f0520d80d64832992c117264716cc2a0532189fa1d7a98fc46d0c4a19ea98ec0330116003c05c531ba08205260af8fd0828b05240088144a633066401e81baa62f0d1c197834115a14c561a9834f15951d7e2d385e08eb31d7c2f987588dab005c05691b68da31b542f886d0a6271d143a38d0ea623061407a91b6a61f4c3c57984dd15d14c3e27984e915c94c363e585e6a61718cc0e1530981fe0082983c5330b2d4c163968756a6071cb43178756a60316ac3e552ff861e0c241cd52fba5f62a6297ec8e1031a24a297dc18d16ed4bd61e8831e9f1f4bd47c752f981ea050a97bc5ef0be21baa97acfad0f0e3eca979c8551192217a978ca85031e2cfa694c4e909f213cc69452eba28244f437b913ea287)) (q (ReplayFast.packedGroup 6 0xf94a91920f0f622d6ca7d80950d821cec1958369170a551c583555f875a1f14a9c9510aabb24bc49995651692464c5bd922716fe16841d387490f3e232c3ee955d23262dec9138b7f0b4224bc499956516921d241d3879f119e21f41d6955f02020f841e68b5b05660ccca97555fa3262dec9138b7f0b420eb40c385ad170613c4aaf5565875a0d9408a817b030605dc01980ab00b6023c01081ad05720baaab1c883233a55862e094d0aabf17042e7555d86560d7c5ad955b8ed21e32aacc5110ece14ac46987baaaaf0eeca9c5555856e554e0d682eaaaa31b6c3de554f856e0bbaaa6c58d097d552e315841caa930acc3a4952ea98b168c3c694c50f3d55162d69544aa8f199ca9e5545a452061c01d80ab020e0082aa1c2b32a5f0e9ca9755398b5654e2aa0c62f083554fe2d68186aa7b1da43dd94e30f1521b643688bcaa77145c07f55398f82543aa9bc7670f7554d64628c40aa670964a98c62d038154be16888192a5b232c3cf552b86d201f40bc5529822a0bbaa93c1ad2a4a1e9412d5525835a0bb2a91c3ad29bd54862898566aa3f1d1c3c6551d8e760bbaa8dc1c7060154661598769038e0c0441188d929a133963b3876919c9545e24084d2aa2b199c3c5551380c60082a57c5f3295d544628485e699931d0c3a28cc8aa1f1b04907550d919e21f42e7550b8ed25426a7294d0aa0f168c620550585ca1d62a81c069245937266b681551b9154060c68a8ca9ff2e14a7ec69f16f553ee1e58b34a9f30ec4a6f54f78cb610e2a7ac861099d53ce2e3848129d553c637087bca9df235ca76d1a1188153ae3de886109a553a62d187430f3d539e0908186a997532c24d54e58f1a538e3ee88d8a9c304040c354df879e0f9aa6ec4230aad536e08094d98b5a4fb2a6bc76f0f7553568ce94d0a9a7171ca68c3c9299f1da43dd54cd8b1614f2a65c0a7294953262e485e2a98f0da404a54c58fba232a43bc87711b9530e32d843ca983216c46754bf8c6206f2a5ec3cd242552ee2458596a973233442c849ea96f096411e86caa96b150429e94b380864f12a58c6290eae52be30086caa95b0f348ccc357233106ee02081baa957049c3b08322a953074c14054a786ba1a0aa52c5ad2405528e2d68188a94301a421d43e5879a0d7c1f2549f87a24ec4145549d82d64be2a4dc627006e06fa014c203005149562359254830306042cb51a580c24692a4cc64b03994e563ad8755056e4e52a4bc0f7058550960319424a92b09f4061549380ca4ed233fc7130cfd186e292861aa7f3152417b93f8a9231bd4063527180c649c2a47c6010eb5523601e81bea8f318cca3c5471808251c29d9c61f2765522e3198045287d5226033831126c9521e020863105d20702a42c03f083115862b0921aa907185401454818c66011420f4691813a49b2122c691048951fe013807aa8fb18042f8875aa8f7185431c86ff288e00a2906c217241951e6022841ca8ef09441cd547588c222ea99cc6390dfa131499c54738c4a11b445d53e180864f8245dc03f11754a3e322928ea8e30894313946f85c2070230ec2c90c3951b630f8404a8d31944a34461d8c3a06a2242c4850d2951ae15b8322a8530184a14546988ce0bd2a33c65f03cd519602e808aa46748cc04654638e12112c3355339a67210aaa30c40523f619aaa2fc059013250a2a2ec219011d00a601482492509516e01782c70351516602982f9039d515e31881c0a8ab160c2b454538bde48f2a28c3b323b9513e09a80fea89b189c0df544b879e466aa24c2e10305511e3ff88990cd551162d3853f2887162c2f0534d8ab64d329f5c64d27d5510630f92852402101aa1fd36503ce070413d81bea87b18cc0e0543b875a0f841c8825ea87300e4237808ea86f18cc0df543580b605bc0455433806e06ea9c6c05f271950c6195832505f22faaa17c115285b0ed42db8186a76700c420381a90a424eca950c63f2541130e31f8201039912f625e8587098550ae325805704d6131440654298c96015c9b7c6ef26de0732a13c6c30e41509613e94238cb248c2938c27d24e1427e84f8ffaa7b34f649e5542186be0f82a07c39b0d1b094c346940ea83f0f341f1541d8ba61fac442541b856e0baaa0cc65d03cd505e120860aa82b1d9c57747a78f4e1d62a09c53b083d50462fc86caa81f026c122540d8a7a0492a05d1ef19c1502632686210e1619f2a03c5b727d95016290802f080d49f6248927ca807188433e537980a64de2a00c3cf07c94ffe32b921aa7fb169c29f52c5809e4b12950d3d30e124a829fdc5b30a7d044608880fea79700ac9e5461b8c36101a9fcc1cf268210b29fbc269039902461108090a7eb0e1c19453f38c4a106a9f8c64f0d014fbe1148092a7db0ebc0c3509f8a9a427a9f5c7110cf54fa63279346a4ef49dc84a81fb21154f9e2db8184a7cb14fc2c884baa7c716342f053e18a7633fa9efc05f0875495602f9254a7bb121c05251e387a2478a9edc39506514f668fd93d0a5434a849e853d7a7a2184c01788991076101a9eac63d08554f4e02782690c7e07329e8c6130cd54f3e9a09344a79b20140e453cb892649f29e4c0510c9609a4406c80d25654f16315841aa1471c2438390a2a72f0f4419053938e221a0a9a1c3cf1a494b169e4864b04d2203293fd1ef24fd4aa68f893aca547) (q (ReplayFast.packedGroup 6 0x57563ef88748fdb1fb444755d38cda10c423a55d18c5e4f8420e95cf8166062a9aec70f26b957362fd85fd0bfe1d6c96f8020ab97074c14255c983b20c92ae3c3bd0f611e8e2d294b90f4555f62dc957cab5b16e4ad655c5822a0bc2ae1c631038556be2dc95aeab830754115428986c20764115428585120e44142550d822e4e12a67c3b5299d49be2ce950d24dd56fe35f84b8ab7b074c19255bb822e14faadcc1d32b6f4f0c14155b5827205e2ad9c6270385547e3dd94e3068a547aad8c5ad237156be08a95ad877a061aad5c3bd189212cc3d955a9814e127aad3c7cb0bc5348e3a287471a45471e2d591c6ab4b1b5c0e283cf0505568e32e81e4ab43029c0c1559f8b3e310207fc1070a3603fa8f2c3cf23c956761d887c507c9566e1d8920eab330ec43e283e6ab2f0da469255958b5a178aac9c3692685563e1d79420aaff018c0f155758e8a1e32ab8d571119555a63e480948fc31f843c85529874a068c1a482d2a9f72154433849f0afe14aaa67c1150305523e1e791d8a59b18a4a4786cea38f1f1490751bb8b4a1e82414c769056620a43dd4c5b83aa07741b84b818622019c916492f8f1a538c3dd48bf814e563a0dec62d03790a36abf8b6b238e2e14146832b117e4b3454648bf851a0cac8e38b852afe2dac45f828d125e2c7ca678b87075255fc5b5859f065617045c08b49075655a48ec88d7071e46843cf873b2a512e061958c4106660d244628b5b160e46741e6942107120e2c5c087bb0f6e53ec36b9586851b471c5c2892f163e533c5c3957f16d60a3454695751706316c2e091bb118a4674a688b5b2b130f346924b818ec21d9c191813b170146ee8e38b852afe2dac4978b1f299e2e1c14695751706167c1d48c4124de53a45bd8b7f0b5e46ea62dc59f07520d941b4835f16922c1c5ad82b303461d146208c5b059d55d65468b1f07521f1c951836506d20d7c5a48b0716b60acc0d18745059e205440c919d11961e8c5bd85010b5217942dd94d0851b471c5c2957f16d60a34966c18f117f4a8c5c1428da38e2e144978b1f299e2e1c1d4957f16d60a345ad83572aea2d2440c874511961e7c3d1859f16f62e0c28087c70bcd0a36abf8b6b238e2e144978b1f299e2e1c1d48769117e2d241d58363051a1f1c0c78b82851b2c1ca6f828d166922fe9668745056622faabac3a906ae55d45a492cd0e8a0b4aac2c5a72991471e4978b1f299e2e1cabf8b6b2b12471c5a483632b09471e19586a107521d143ce88cb10320a84583836906ba2a345ad91c7259b04040818b7f075e4b32ac8c49f0af6173aac7c101030555d61ab835d2aea2d22ac4c92f163e55fc5b595892afe0ebc5b5558783a60a0aa67d57f16d624bc58f83b1299e0e945a4958706c65634ac48b84ab1b1f0c04a5587925e2c7ca6783a5169216e4abf8b6b0762061cac38b850f861ec41728094ab0f2c1c49782a1163d533eabf8b6b299e1f145c1818f151a1f0c5c283b1125e2c7cac383692b11562e2cd85ceab130a4c1f083cf1669561e3e18b85163e56161508b06ab0718c431687b4aacb0d9404a54cfa99e55fc5b583b10f661afc2da87b10e76559459a958329f655fc5b59585012a55fc5b5832b06ba2d6c3b494e50f7156165c28b352b062c1c3418667018e45f2ab2d4f916d5533eabf8b7b2aca235ca678b8316d61f141d8954716b60f243b483e7079e2cd43dc95838dc22df2a67d565110a235cabf8b6b076216742e085cf09de2e143e194df07ce53ec1e694cf16b555d60d18b06a99f1704a675565925e2c7cac0957f16d62154ab287c50f862e0c5c2859d0d4613bcaba5565aafe2dac1d895650b721ec2ab2c5b92afe2dac1d89564ab03029c62455658e76205cabf8b6b012a0cac0c3810105ca2d2416882b32ac955fe49795788f471a9c2d287a2aafb0ef4907557b8b4a49baabcc2a3163d55de1de918aaaeb127c2408b7caae70df41685539820214a2a80c481093d53fe3a1878ca35717242f2492fa9fe5404a7f814d125e064c5c183b92326489c2d68b7b16fe061c8dd85a1020246ac5c38749065654bc1598b5b06c20aa458351abaa7246aa45fc2d10f1a1f863f088beaae321a4295492fa9fe24bc8d54edf83ba4bd2497cedf125e2e1a76fd4ff077654e40c98b82925f0534a7f8933125e1e640c98b830772489c2d6954516fe46ec3a182c5068a1d6415480e7160e01f476f556f8d7a1ac4305556d878a54de2e29536aad71d9cab3c3c50f7550861e69420aacb2d6caa3c3cd07cd53fe5b5919316f653fc2cc85ad0b7216cc5c38b8316fe2dac2e095672ad22d24aa388cf10fa55942e75569a95a53445ad5565aaca2e0aab3c5c111ba21f42e7956589b22df2aa3c3a70e921e7aa7fd547151a464c5bd83ad031e2e0ca7f9523166a0f9c5be83cd017a13742e384810dc22d6c26987df11b65342aafc8770aa553fe1d68189014e464c5bd87c50f8e2e1c5c294ff0b4a557c3cd8c410e862d24a738b7eaabf13cc2d283ad118a23348ce8859093e15eca688b5b079a0aac583955d86ba0f82aa3d19316f60eb4499892f244e2dfc2d09565169255745c38c490b7202c405581870202041c010955f170613c42e095470f862e1428787470b9e2214433852b0a222e0409c952b160e1a0c333913caa8f55745c391930b72557c5c185c1075a) (ReplayFast.packedGroup 6 0x1ac2aaac57d0f753086171825a84df09bc3dc46b18d6230841518c6e98431ac4aaa836705523082aaac6b10f9a0ed408a9045069e0ce4610955519f134fe0d6825c9a5334a4b4e84dd1a7d34d62798d34ae270edca935711a3920faab87c1b305d55c3604485068f671afc3d946b18d620d9cb83c2a916215a2e2c28566a9e3171ca78560f80a6583a46fd68b11bd1ac63589706ae171f343935709827210cc2b5570785462ca2b2ec19f2db11ac63588c99855a2eb2358cc990552045411c83b3162206b48e695c504b60bac05886290d62067c1c7894f2cb955362c1954cae0b0e3c1754c9999325b9ab81c5992371592e3cb823d07353266b6183b307460454a179227299e029c14c8ca3195a5a9c0d6964b2dfe0bac64c88cd2ca613b41ff88590d2e1272b80c059011d5bfe1d981ad2dfd5b4e05b96d2adff0bac17896530e761a5c3ce56fd82f605dc02d808e8703144c992426f870209bc18056fba3421e82b7cc2b9237d53163a194c4ad2b55eca609694ab9f0474ae74c17aca2305aa13c4ff284d5bde3aa82eea417482c35556f5821a0474010564b8cf2592ab79c35106722b52b78c5af2d354b9e1da92e6addf4114b76c34f06a22a8ab4ac5a50d4e5a52b75c01b01815ba61a88ac2adcf0a641568cb2adcb0ce45b2440d881a4eeab71c3950716505ab70c39507160bb2b6fc2bb0e715b7617682ef008206fab6dc7f910655b6615c8020adaf0ecc8df91df0576182ab6ac5a50b4634c2b30c05d2cc15b4e2db818aada358b417956cf821a0082b66c2a905462f02b65c2832d7e0a1ab64c1872d7a0622b63c11505e5505e8ef941707355b161e08b64ad870a641518c32ad83019423d56bf80c64d92b5ec03b01715aee0c4818700764b8ab5ccc8f052e2fdab5bc373035a08bab5ad27b25ca4732b59c2bb07355ac61fa83f708e95a661d99698ad5f2cfc05e8b98ad5b018406156ab811611e2b54c03f083d5a9e154829917a15a962db906f09660622b51c7330c155a86259850aa77711fc9dd8474ad3f01740f1569d816e34eab4dc40b09715a6612d82d585aa0e6ab4bc121031559ae2d9966aad2b02a4b49c4dd2a015a4628a853cad1f08f4242568d8782473ab45c83507b55a2633c8720ad0f0ee405b825ead0b0ee405b91dcad0708f434a53d3876a4f4ab40c3b3035a594c179567f8766048405b818aa3771a7c8dd567d822a0ed40c5567b876a061ab25c0892c9559e61d981b92cef08e412d56758dca1b9c305553d879254f2b11c63f2c45591e2cd852aa673112c99c54638c7a518a9ecc45127b14a8622892a08dab001c36a55d18c5e5742aa8c3cb2aa10a2603e8288abc3144cadd552589b25782a3dc3b32a495106103947aa7ef00c4a20417d809e4fda04bc17d012d535e1e494d6ac6f017cb23546d806251b2a73c6552c6d526602b94988c3700bc30d45618cae15825c0c16d1701527602d949ca7a716cca7347e983f64f4a02ac0550fd159ce26686fb0c8609b434386e2a5634ac43c0878521e559c61d7918aac9318b4b2454138c5e504aa1bc045286d471e1d891c6ab8f16e4ae3549b844e526a92fc06b24bd4c2e022930aacdf49248e08258acdb0624af580b8acd7061c0c48099244959a60ec8059045d599e08f818aaccb074c97a54d78b8a535aae8c4170b6e5742b31c5c10ba555161dc9544acc30164142565f83ae1b9c8fb565d822a0d9c17882eb0e620ae430586e72a25596e6c18596acb30ed48c552118f864842b2bc5d324ca1eeaa54c3d12951160624085a10b0159562b98571078a1d9caaf87baaca70e541c481ad04b5544e14182870132544ab28c3a329d1593e2db8188ac9b1b243d9564b835a08d2b24c03d04aa070a261c04b0985591e2349626a76720ec3ff93b2a827010ca09564580b603d40b58146ac870b143ac5641800a48f29d5d3ab0399480630f9200901b015c406520180624802811c057204558fe018861f25094ad600a92b4ac7b07541405201880a4804942480d8c962032b1dc4b30a11516e30f945aac73184c20256378d121c34375563588c258ca90cd2190f4158ce2579248ac5b00f4b1656178c42585ab18c13b02ed58be0b5808aac5b18b412a81beac5709c42668b38ac531bc494256278066023ab12c2e10a81588e30782010cd5519e0359466ac434d5c2b4561f84d22ecab0ec31f03ee0be45e3561b8dfe28e2b0cc4cd138957ee315803908de57eab0bc7170cf94d4e3449352a6a319349a856158ca619f2b09c2590da1488e91186ccac231bc4947560f8de20732af3c0412bcd58163159604ac1b1804369560b80ae4632b04c6590dd1520e1039482ac0f195c91b5605895e4d72b01c04d0859580634492a6abff0fd41fb847aabfb0c4c3bb55fb895e106aafcc5f90da557de17d8bd6abeb229441f8404825f1ffc408404980920544097548b8ca6079a231c46508c608baa23c207288e222a440c5b1076e220235dc65f00d6522a357c6af0d76182aaf9c3fb07ee159aaf8c62b0c5214f2af7c19d03360a02af6c38d031157ae624803b2b59176627f86bf0b6a144c20595d30a7a176493955e98a2614faaf3c2e92b85579611f8286abc70fd41fc84b8abc31674a8055df8d721ab430555dd8e9a1d4430555db8b82558493285d2abb317ec2f7875aabaf11fc23b86512435)))) (q (q (ReplayFast.packedGroup 6 0xed495b97568aa715cc2a95795847e02b49ee579389661b42bc8c3c50b8e0f6c8ca94d0af1f0a0c142823f233d5e360958ba6af1704040c5578981760a12bc3cb11053e2ca2bc2c5132f07102c90f57819a165a54683577f8c521b323bdc65d0ef55df60338284aef706740cd82829dbf077476f806105095de61da969702425d72bbbc0c12bdd5dd602c92beaee718b4366577183ae0a123dfc76f0f7d4d2e3cb934aa5eb09cc97a576f8a2616bc205853caedb4b5414254d5918a171ca6a56b38f2a5aca178c03b007a0bc260fd76d17820a9c60f576d853e0aac636576b850e0a0432c9364a49b16bc9265769800a030abb3c00701155afeb5f95c6848b027c12255cf8b6e0ed4ae757658e5a47cc3aa576390ee153ab87c3b5023a5c3abb0c75325cd5b3e9e983b50b6e50bc41b86d52d9e59eabafc5c50ede535c288812b2abd5d76ba8948d05d55d6e8d094e8aeb31da4a6257578ea22ca41488b3eaea30bac31882eeae932154433849b0afe149ab61d6c32e5f5cbc6475747820256b2b6ec2ed0c5a5b72b9bc3a929d15cd6116823500ba48c2b90c5b52e415cbe14c972785223132b90c6bf0f695c6633c8232adf301840a056f386a601cc0b4426f878e4674410826f07095bb63299230add3016404556e7892251b2abfc5af0971058e0378162aad3196c3bb52d58cba1dda689c29d052231b260bcec91d7a082c7674bed8b26162429f4a1d97a20a7c619475197da0ecc2dc87510f6a1b04b7495c68ea32fb4b5f8bed076655fc0d692d52cee1e9436486b50d821e4c13d87510e9a305c50e86b12de6411250eca1d1432341c6898cdf0c1613cc0eb822d0ed219c4327850f22b54b56ab496e725a95ba660b87d0a5ab55a460b92d4adaf15e4433852aaad32fb4b5f9568ad73146c2b35569aad25ae414c96e920815ae65f696b92d7f0b94ad656b997da1b041d9957f035a096c1c8972ead6b1f4490756af8b7256b417287b4ad4f19b439054eb89ba53ca7c1c5c729d52fdeb8c8f8317ed5a6602c805d050155feb838c1716e955a6ad78becaa4f04dc76f5449ad4e5ae260bc3b317da305c1b183e106c60ecc1c783912a4e025260bcbed0f26512460b83cf237e0b5cad64c218f265a6260bcb11182e30849088bec984351245f6839107ba30843608c16a8a3107ca40803f04b130861d98c210f5d51268f39736836f0ecc0db9680a7ef17f430186e89f070cf41a98ad49eef1f0c7b7c6c12af934a632797270eed305e14b974697db305c6948bed079e2dd27b0c20f042607e48554c7f9f060bf47b04bed982e2dd4ba495691a520f345f6921507220e3c1d9824718fe07b40d6947b04b60bac36186292826025438b871b046a0174a2492310bf65abc3aa8f771ee23da47b98f6f0a42112c9fb4c7f9a520f34abf8bed9a520e441d9956917da06b412d822d0e2e02525f6cd29079a514463f829717d95146b768b10a8930164b5a4ea78ede04ac7534d29982e2dd4ba8945103365cd411c83b32e8a34a42fe86592df2544ca2482589a535d44b9a82392e420d5c1b1945103365afc9b296cb002a0174b6b850b24f234a475880d11ee55be608696f92eab1624b3d4cf58ece33d2a28c3b307ce5cd411c828123ee0ecc3e4870d28a2096c95f8199002a5b5aba9ced503f63c42ba8d1e72e695d3e15b831eae6b305cb9a8b74ae9b13cc24f574b8e2611dab9ad7352e930d8cb9b5747855632cab9bd737167d5d161d9811d0162060aba1c08b2e7e00d40c1478b8ed21e2aba0d19d29ad5cfe019808aab47356c1088d66aaff568cabf973717a231fc19e87692d5e3e42b9ec75505d95cee02d8140ae7349ec972825eae6f0a5c5885735982e5cbab99c7cd20f55cc6019808cae5f0ecc1f08b74acff16ccb3f572d8c9e1ddab76d6ed167d5cae996805b0115406eb95820903fa406ab95cead03e23aaab94c3cb2a6d5c9e2f9867caddb071cb7653a980b24ea20a3c05b028d5c960198258a8330174a0c56ff850e0a0432c96ef80ba4d92b6bd6790dca1b9cb6b9674addb0cf481856d78f2a5b5ab6ac235045a508e02e81ea995b0174a114c1787aa305c65682ad1a9532b6656823907460ecc1e296d506560f6c416882f233a4684b7781ad06b2096cb9086972dd95bbeb6a8cad0d620dccb4e827aadab0f1465683a3182e1ac4b7796d511a220d41ed82ad06a22be2b6ac1ad04720eccb7f81212da95bbe60b87cf0d625bbab91c5c52aa15c861d996d3016e0b8412c4c17982e2ebab3cc6bd2cf1305e65682390766305c0d6825b0d2e473405b971d07461ac4b7983c507b620b4417919d23425bb63d085710b4a1eec3b48cec982f1ac415496ed078a0e8c60b83daadab096412d80b70d2e5b543d0568181620962698d4ab02cd32b66568299196932b61e283a30d6232b4468883505325ba41ed4cad878a5a9c1d186b11a625bcc1ed882d233a0a6463f94d12ca215c465681212d0134fe03a81689a630d641d981ad056e0bac090947b0e761e7c3ce85a50b461a5c69880b71a7d5a063d0879f0d2e1cecb4056978b665a5a60bc82f23424f4c60b571fab4648540f180670ad55c761e88239076606b41ac81d304b647dc385822cae370f0419b83daae335c641a6833717d95c6656a833515455c5e1d1879eae2b1f34822569d8efa3792358c1152b5a) (q (ReplayFast.packedGroup 6 0x290e2ce859b148562f6151896cb1770edcaee87b4acaf1704b2b58b9831e2a02c5bc3b5023a00fc0c1589db13a618607698609ec33d84c5b81fb04223b22c5bcf611d9e07dc76e560d8be65832c5ac3b52cba0bbc17681992de962ce07680e71de962c6c588ecd03de3b0ac58c20503f24232c57c5b7097162b61b3811b2311628e0cc98a2b1570a8c14c898482230ae408858a98bee1814369544f8572513aafcc5ef2bf1629e06880d91d61048e08d812301152fc65f882a9052e32125f8cbcb05322fc2c52d065206a41c47ba92a12095628e0cd822ab143448c89e844f1de9621e3158416ad5318acb54530986560f6a84ad887069e0ce45814e8181a2032c740508f82e205bc9844c1780be00dc04742dda42a08ba16ac0372e01082616e82d483fb2a7c19c8aa083eb07f4847820903ea083460b508f83fa08540ff8c1684133afc100908a83fb07f484781f10412305a847d0ab03e63b720fed095211e07f4762589fb11e6252c4ed89d1e620374758589d81ca03ac740589b85462bf2c3dc59f0b3a2e4a5e4d87b17915b661da91df2db20e6a81cc26d04d240e2c4cc87d0ba9625e06880d91de9625658e829116652f265e4829705222eda5e4cc27053e2f22861c26d04d2430ac49c5fb0bde1d52b9ec199033e5cf2c48d89105320aa457f589196660a5c582573d8c1217dcb9e51cfaca20e8c8e7588f85460a6458b588d83262c12c45cb05053e2c72c44c1fb2931621e582833d16b1621649c89152af6256ac41c2911639620619c8b1a9a67167c2ce859b1a6561fe2e692c8adef0bbc39697512ded61f643e85d6b0f70a8c14c82a9176561e603a84f508b561de2de854e8f471a9c1d487a2b0eb063c47958738c0e17d43ad45538aa63102c38c5b124e61ec2c37d55123d646eac1ac73b30694c6609b81dd064906ee98c81bb030561b61cd8305050161ae08b818aaf1b5e345b24d458c621d5a66dccdb1a8a337266dc74519b557862d995e0b0d316cc0c4586786ba0d8c161523380b248cac32c06102855e36bc68a96ad0306bcb4058638162044c0c14319862a0dba07dc31901f5618607380e11d095d9e02c976701815da60039768b0bf001c00280c0b0bb00dc045585b802e004405f56a3a3925a8c2cb551b85860e6a968c22d0456022433d40fb81f632ce39a82c29933326465944d38b8e02f426947bf87921dbc3df92d12a3561660f1969f00ce05cac23d19d10fd54d6c239534b0a316dc089985084ef04cc13b54e3a9c61e3ac2bc35f01295e7e09c805902f1546619783cb2a315b4e1dc96d2accf16cc1dc80b12ccd52fe1e487be837b52fc0de9319261606ecbcf4cdb8e86336ac2ac011024960ee350983ab0a70e7c168585181660612c27c39f074230f244ac197112a072ac26c3a30f41612e62495eb2cda4b8caf25849807e4b8ac23c3a704df4674137857d29a161169c7872d2f69610ebd29730a513196c944584182064712c1fc3692b1960f62d28c40b0771d143ce58398d865a1ac1bc06f02cd134e37084d2a67717ec99d583582020b42c19c007002e0492c18c5cb0b2d60bead695eb024932ce6598b74b05b46848dd4cb39966548cc15cbad053a2cfa659c3af29be32cc5945829999a1a249655827a3de4db2b26c3bb2c99609610b8258b04700640099776b0431b5cc03581f87760e6ac0ec1b104b9606e317875ab03306c4116581784b21a24c0ac62d0d95604e00c8013017d487e90f93030a8160462f887569a8b1d1c6a247318e621d5ac07c7370a360b0ac06c3bb0d925e1c8ea57d5b01a5f54660580d868a0ccc66f580b857e0c82c04c2b3059d601e0e9980587a247da8edc3c523b5600e234808cb0033cbc072903eafff3df40688eba85831e54160839aaffb17fc30286e8aff71b5c3db57f98f92548abfbc39f2f9955761e6955c8f7f17143df426f856609babfac3a723755fce0cc819b0459134e24084dd09a54b4e09592d2afe30af419157ef875a0f9a137c76904dd5f361e297ccafdb20b4bf5d19d2a6d5fa627484ceafcf0e2cbd457e589fe19e439357c7845a5f1c11957e387620f82bf0c3cf2ab95f7e36b8282afbb077c1454d13879a0d741f14cb3854e344c65957db8e8e0b42becc6510c155f5e2888528afab0ce465e57d38e5a57643bb51e383a6478abe7d7cf29515f4605d8280af9f0e54b3257cd868a0f6a13bc2bd2cc9091613b8244af970d7404a57c985060e2c1f057c7806e570a969c3c90ede4b4ca6b52238c52488abdec62d2f795f1611c91dd2f87096cbe0c03d2f7f189c0e057bd806e0702bddd1eb2a6d5ee6311867d0bf61d5abdbc3c107b55ed62f78756a87b0114a1e57b38c461d5abcbc0090022022abc3c25f04b65d5e01e945699eb11a42b34c1f87f60fd429e47518ed233d2358d7872eae1ac4bd887512f2e0d8c60f57b1879e4842bd7c3c5234d58263449608af5b1da4a7257aba57e019402c8478af530a1c14197a780c64afabd2c00f000a02e2bd1c3b70ea616c43da57a18cce54f2bcfc5af098216442a2575d876a5d72358c6b12f0d5d7608a975d299d1ac6a5686b12f0f1d4459482a316e91ac635883630ea25e1a996d32d2505530624e94c12af55e7631187550bf619f2358c6b12f2e2d945ba8a97066e5c52bcdd22d030d5e661d592b68d635e5c3588b74af2f) (ReplayFast.packedGroup 6 0xe4ccb28283018911063cb805328b20be49478637039242a473441b5b2b61bbc11181ed0f2e06d4220863f1b86014ca2c9333039a4a3c70f8e2304ca65520e5c28d1b9906d60f682190446385c44c883b039618dc31f81b532ad072e0f6995b0dde1e540e584410fd2073c17b88d5277e196c3bfc5630efd4efe42081ed0dde4a3c0e782f7039a09943bc87970a9210b4ca948d585ee07b4cad86ef251e210411188d51c46366470f99651c2a36c63b792ac91ab07b4cad86ef251e21041c68589257236ac73b99651c924ab42a49645030d110610c8e04836b08641fb80370f2e1e542c48593033265343058dff0c6206d4706861b1b6205ac07a940c8397072c22093bf11a9654ecaa8e44a77f015c71f48d58432088c46a81cb000207b470b889b1026226441d879707320e4c70080511b2e654c13282830caa65346ff9639091a657c1ec93bf055e038412393311af1654e7008051018a365a0e5c2190446072c46a995300ae1e14724595f9ba6015c6e648d59c2a015c6fe41cb8432088c0e5995f11a965961c9822307ee089c3cb8795071a163c2c481990cae524c374860b08d218b439383e132c717843be595fb2be6586cae8e22b2bf0bec73141cb843207b4cad86ef32be072c702595f84321e5c132995f1c1e09ac73b86570de5657e111995d8f0a3862cadc21903da088c44b8e17311165662f78774b2ab1954379594d8f2e1e540cc83f50c66182ac44c2271cb542a613286f2912b09ac34388949c2f1e5c2ca858f0b12066470b83f7215218cc9449950a1531e5c8548dfd1c2618fc9ce93d11c3e1bd495750a987ee1e5c2ca87950b1e16240cc90a92512182c32b98890f0a38dac44d39d0f0a39daa73ce6f273a38c2854c62d0c6242a431f87871c1942a685494918f0e39c270bc797329a6554cab949104ca385ca738dff32a64f4432a93bea9cf38fc3ca98891016211c956854929ce1e149d68e36a9cf4f443c286f52552398a70bd9570f2e1e4c70a8e130c264f44a3186f50e0a47bc70b8e251c3a1f2444886caa923655ca738e1329224f42cabc63d0c7e3802a73c7972152653c32a86eb0dea4f4471894e71c7165563cb879503320fd4319860b0caa6542ca9c7851c1d654670c994f8f0a398aca6ce3f1cbe18f437f939d0cd6183c716994b9c0a50acca4ce5d2bf63932406c26b1019651e70287e91b41651630986111c69650ea3c84fd2901650632581ef02fa1bc6378963eb22b0ec4c8a593f80ba0874047593d83f6015c9d5412f825e0abac9dc24b2509645e2d39916b273013c0fd826927553cf61258f3ca8bb017401b945cb26f18bcaf842d985b2525a9d5c63f275564461e2859f322164d62cd9662b2671b6c934521987521a8490c57b786725edac98c375064506ae30f81aab11b6234588592f84325cfababc2e32ead4e2602d8035271164a6c9491368abf157ca7b592d85ee4d12c95cf0b02be3fa2452c8a5226d64a678584492235649e02b826b251e201640282ae914b446c222914688131024452592580b20232956c64b255957d624b802b2bea22c2c91c6430fa96486164910cb1336264ab3591f8b925482c8ec58b0bbd646e27a84f11a35102641f8408b23316bc29e41ab83561022875cec122b20b248754bc58d462f12c8bc53d0b16178a3d7c3b10f5d64563e287b0b22716b40c555f18b4e468a9ccd5f10d961e5c9cc52d385664b4ac88c3a32cc6595c442888f234220d4b8b878307b5643e45c9716891f1d0c2d285110b7a562c441888510ce4684293879f0f360dec2478878b21b0eb4a10590b87b6128c2eb590987621f0c3d959078ca210e2c82c5d709465f32359d2650bad12163598484b2071b143a787b4b20316f42e95571aa0e1d24ab858ff80c6522a974c3cb2cad49e69749278ab7716ccadd52a183f64a8213bc36104ed53c61e594f08ac301a42b05755804a3b02ae6c5ef2b99544ebbd9512aab31714aac4829879220a2a18c127286148662cf9218aa3f0f14a8f420985c25d54104565d876a5bd4b2e82f2a4cf170493385d2b19b0fdc0cd98ccb1fb626cc5098fb9dce114478058f985da4f8417550c3a1863e1c1358fb0b1ef0ea43cf56fba9ae2d62a27c3a32df50426084944eb1eb55845b158f38c5e107a742c0d1019603647424f1d87a60e6a73fc0eb01ca39fa745c65f0c153a067408e8b01ba3c72c78d7a5031163be2dc95ad05d2639ab54c4b72d51629ec538e8b01d63dcac76c2430d29625ec4b98ed01d63a4ac76d8971f4563aec4d98cf9dce633c780443f8bde10fac74c5910b0e1502c73c3b70f696266c4c88dcb1cb1704ab358e3871e0e1c17658e1802e002405c4ecb83de081476558d38332634ac3ac19330e9637e2dc87b4b1bb0f149345697876a5a5aa20c4572881044628b8110b1b701d40b358d988aa4412ad1c6c12f4525bead1820f0426386a4b1c96f0532258ac6bc3fb0c0e17f43bb8564b1ab5bd40c3589bb1364444224912cb1a7067412d58d1b1363b9cc67c4471ddd626e227845521fd340e2ce859b1a0532862ce859b1941622ec4582a931350bc617892e2a89f146ca274c2b853230aac66c65f0d5d632e6c180dd1ac963262dc8c49013259b2c5bd8b70831631e312841cad5f0edcb5758c5abb62d62c61d2090f3d63061e683cf242962fe74180e51db1))) (q (ReplayFast.packedGroup 6 0x20ec3aa85210905099e3ca87931a890156001821700aa1e1c709405583da000c10b8267089e013401384832c72186c2918661112e2274193947f089e18f402688410856580c2e185490fd21e1c6a68e230b02039c02a87fb02c91fa63ca939a8cc318f49e88787085f1bd47124267889e18f43ca88391082580c3c087870a924e6c7114003800606d46ac80e71b99025e3ca9568800706d46b2842f28ea4ae400186ef112e025c22781ed04ce588c06e863f0f2e1e4cca2866b0dea19843c08d8b0fd239c2330d2b900061bbc44b81ed012e113c31f866b0dea012c2178267231a588c40580dd108e4ab42a486610ff21de432a835929ce59246c447f98f2e1e4c8b58d8d0fd30954bb946618f2e1ba43f28e7684cf4ae4001880b0dde225c04b844f108e4ab42a480dd2c4616542c785890b26099c72e96492cb5099eca68421257210bc11281ed06b206b4b9687790c221e04330946322d6581472b409780061bbc44b92b90c7e10bc0f687950f26099c3f494290c660fd40cc80970c223982133c2670fd318fc716845527a24e74b1186f51cbe38fcb038e5c8907184c22a935484cf1e543c9942904ce58d471f426784ce110c23096231c85099e3198399071a16242c994791176150412f93f8812f025c22b87090cd5025e3cb85950b1e162471d8e5525124a72001c04b257207b40018455089e025a094c7e9251e04a20cbce470f023922094ce531c76524c6cf4097a51e6592001c42f0f2a1e4ca14800301ce3782001c42f25724ccc02598cb113a0c9c06e88991076225cca284c304ce07b494787e90c7e073c17b83c7032e0cac3c096ad07da009cb1c93550c3651fc39f80e70faa120c00188dd0f71000e3fc809702ca04a400158cbb28a07b431f866b053a130ab56c7951c6e47b471954758f2a1e4ca145333809607b4947933328ea03ac7295475a6664ae4ca6842f0f2a1e4c32a80dd2d5a51d4b1187812e5a632cb248d451b15632e3ca87931a8a39c2b96c6330f2e1e4c17181ad1ce2362c25b86d2a8eb4ae40f6842f0c7e012c0e79333329a1954a3a96ad112e21046d856ad81d6395aa3ad94d0caa195c3ca87931c921e04723942985c63512999c1ed00964a3c95c87e9329a130c13280dd1cbe195c32a94291b3a39246bf933301325ab46e05429b29a07b495c804b251e51d444b8e5f0caa06d43f48e633196368499980992852370aa3ac1ed00964a3cca692b9085e0894a3a86551cbd51d6b11804b251e6534b96865728e95cb6ca686612c6a39bab11c7052c4551d6ca684c304ca198406386f50e2a1c3cb118e72a7f30b8498552c59c0e1e5c1cc83930502368c37992c5279f195c72053418f2e0e641c9865729260a0437952b9885e08940da8d671cfb039c6ed49b98c6603746c2947501d6393a3f2c7950eea1ddc2a482f7190110be21781b5046510be217866f2e5a3992217c1990c4e5f642179969036a1e5c3ca994d0c1638fc1c983971372009c22492b906421f941cb8393064207b473e93410cf24d7e3b489faa6835cb47084e7d85f620363b38c808fcb07b41cc83931c1e192c3f2867927ee0a0c73b826b101a1b644e647e58cf627ec19f87e51cfa09ac3888e76a57326e422481ed0f2a1dd43bb854905ee3814640d3cf255926e60f687951bfe192c4dc8e370eea1ddc2a482f7281a4d149a09602937337fc32581ed26be202c423804d0ece38e4216972d089a1c74714442fb2ce65a40da81991ace189cbec8d5f085e65344dc8d5c885f3564325805703da0e641c983970cde193c32683211ade0a0c6b592b905f609ac4058c8132a6211c2a486d9085d26e61fe97d91abe35643cb87950c1626e46b7940d0c96015c0f687950eea4fe43bb49b99ab21e5c1c983970ec20bec190997513f626e433c995eb2eb357c22184451ac219ec38e8d70afb31e5c3ca83f72fb165ce3c38e60b2e31e543c98754b2df057c6db596d8f0e35b2cb5c6551ad565a6cb48e13329a659c70d866f1c4b5cb47125969836a08cc0da8d5b32d238542248dfd03da0e641c981990c4e65ac33786710c9a0a0c70f826b101a326e36c8c9ab2d737f40f6879707321e541c9860b32d60a0c70f826b101a26fc36c8679139965ae9fb87111c4926e61cc83930dae09ac1418769137165a63cb879503320fdccb38e1b0c4e5f62cb3c1b50cc608cacb2ce3f1c5a397c32b994cb2bf1ba46b5547f88aa51facadce5b089e3592ca9c76718f95cb61c683930f2659161f087caa81b359471f84491c5923563ca972c836b086411181b508862354a0694c32c89622671684511c9959161cb8393063e163c2c994598ace1de2a06d889044665429dfc56927bd235611181b5088623549ac99513111235610c8223036a622446a9950a67b4cf422584511c4d4cf671d84471c51235670b88d53299385e71f84471c5923562f786551c7e0e641c9828308860e34223844b1c0a38647268e5f1c5a09acafd88bb32920f846ec825f1b060f641268c268eff22ec12f44418e2a17820dac227036a11043bf8e40888306d411381ed32b61bbc1118e1b0432381c2208dc51082015c3259499268a4ab4947817d04ca0bdc46a8549267a39a23bfc1b5044e07b4cad86ef0446386c10c8e07088237143ca8e171b4609a4027817d03924ae431b82f70efe39b270bc2190732) (q (ReplayFast.packedGroup 6 0x2f7430b869707c600bc0e88893084206d4001879707321e541c68e4f09222ff44ba840508f220e441e8037114606fc12393731cd24a9c12f92c528be381a5eec3e303a2224c0da87970f2a1e4c5ee8e510c5a1b2c37a8c0d1c9e18f46dcd3d70a421494600c7551ca92f760dc83e302022fb40e88421036a000c5ee866308ea30042928e6097bb0f8c0808bed03a2224c0da800317ba36e42928c0112f639745f2c0030f2e1e543c981992c5a18b46c2860b0cda1b2a5eec0030926302c2928e7117ca502473543e3800616242c983e3290e14f45ee4dbb8c7a1c0c9e84db9800639c4b168d8a980f1e4c6008743180d2f765ee8d8e9b6b30443a18c0a9b1f07447264c0d8e2e39625eec00307c6074444987970f262f742488493181a189c72e962d0d96356e38b8d8e9aa703ac6a74c0d892612440019487181a354c00194872c5a3874a488e669aa735ec6c587871b093036001948703a210840da87930cfe0b843168e71181a37125eec1d11126000c5ee8c0a981b356c23c4bdd97ba0f8a5f2ce75098a30225eec00303a2224c3c98c110b4625d40da8bfd08421e5c3ca858f07260e5c2c9819908ea189ca38860b0ca6193c190856517ca1d0c60683c92ab10f8e0e88893000636d45398bed07c6302c0018793182251d494a4a73800612442498db92c5a35ca1f1c1d1112636d41f187950f261d540e88db500060e341cb82ef038200dc01e8d5301be35ca1f1c003071a16243c983970b2618b431897511b7236ec2a28491181630443a48bdc83a3074453983e30f0e3862265c4cb10f10f8e1f18e5a9b7b0a346f1442d8f2a1974afe41d1885a0f8c21081b500061e542c785931cb638b4731863d28ea39846de81d11b6e19fc2f7877525861dda0e8c4210f2a164c2c791e11c0a015c30d88390dde210495992ad0a924aa43bc8e5f05ee1b840e84dbda8ea39847168e5b036a36fc6de8dc11b6e386c6b24dbd8f2a163c2c98dbd23c2381270dc1b5000616243c98593290e0b8429e8e61042637166038c010e922f6a6e0ce2d036a000c2c48593006e0fa4415853d1cc238146de8db7115e0b840b898549b7b1bd46de4dbf8dea38b472d81b5000616242c9847b07d220ac29e8e611c0a356c6db8dbd8a4a07ec9eb4d5b806e353617081711a8b5e5c092442d87c610846a28d4d1cb610b423d4d4d9a8a0f8c0da828d1bb606d41469475253d35161f1995d1cb529ce73081b98c6206e24bfc7930f9110b61f4842c8cff0104a37442d8f0239821f1c67f0c4e06d41f181b91c5a39842168db728e21e0c70c442d8c8e013430d883910821d9c216496394e60aac4bf43e38b26189c33f842100061e5c1cc8795071a163c1c981991cc6193c3bb877523c2182c33e95f30e261c7418a828307c638140fc896298fb07e4708480b8dc21b6c68f47fb84d62f2a33fcd650c4e1084001879707321e542c783930b2600dc23997bf0cfe0b54047805b28ba0a2c95a864f101506e600187950f26521c5f68754836b110c0da81b90ff64924a064bc78f2e1e4c38c86ca937326e422684491c5126e66b084451ab919fe326867e9127000c2ca8589097658b425c48259aca113472647fba32606e40da8003286e50323fcd29b1ac2113c71d41b9836a000c01b81b92f7e50f43fc8e171c811fe600181b9287a00dcbdf87f900b2017441287fb1c5d20962238e5a885f4cf421747fb87260e641408dff1b3609a40fd8afe837306e4001844301250d562c495ec83730e4c3fc805900b6017400a81b50f2e0e643ca8397033206e46ce8e011b820d5472086270c160a0432782690652392417f8b3086ab1fe402d81b51b820174700800307260e5c3fd832b03fe0be418f8b0283731fe40a682c50726016402d805d00060e641cb81b90ff60cac18f8e0503fe370c44982f910122094140835505322f1a3fdc1b5088616242c98e171c3251e41f4962483731fe41c980590b1e016c02e81b500060e642c9828103721fec327864d101715bc4058393072e0ca44dc8dbd1b8e36fc6c88269099a07dc5e649b998fa365c6cc89b91b5531f66a28dfd1c1e382c2a682fd04da31f26a2d62b1c3e39dc4dcc1f70a9a50c2405c58928e259ea3fdc39307320a046d18e0704d21fec1b298908ff737147038393072e587470d41b987260e643fc805900ba0a0400a80030f2e1e540cc860b037247645e447f9806e110c001808e885f38bc2228e4e836b110c0da842e8fcf09ac5e941b5836a01543f38e2f00aa26e23f3c1b51c5a1f9c3c0995d28ea39823f3c58f07ee06642c487970b2a18cc355d2891cc519863c287811c2651d471a45818d0e1bdc35545238f0235b20dac1b508aa110c217cd650006305a0dace5b00ab066431397d88007000c02a842f0369000e0da8003042e086c0cc82670c6239f40738de10f0e373a241d9731c3110be0738dd284cf1e5c3ca83f71d1506d602a8003042e086c0da87970f2a06646b38d5b1abe0fdc32f860b0c6265b20d9c6590f2e131c379827d1aa101560da8d6500aa000c10d8e5a80ab000c02a994d0cba653c0018055329a197410b996080ab113c31e8003042e07b402a84831c26388413381b3035a148c21793d08a47009c44c883b2c72123406e80d11af64b8c6cc448380aa38b4730804d03da1e543c9863104ce0ba4cb7947f0fce) (ReplayFast.packedGroup 6 0xc32f8c0b24362714539c2111c312716001858f0b264834b10497387c61244381869709aa224c0da800312e638140fd863f0cae1c0c30787970cd6226441d927d000242a49d549739c161c840fd8c0e90870f8c4b98d5d0922359c37c86d70d2e1354449800307320e4c4218721194a303c4e2828312de01949ab94750a4635ba4b9c3e30df21b5c34b83f709aa224c0da8003071a16240cc803700be396c307872112e61244afa89c512f6360a4e2cc0f0dae0e641c9828728ce3294136805092e7183c02f86f90dae0fdc1cc838d072616244b9897b050e366ca3399391bfd25ee04c808b0042041c0c349738d2e0e641c6825f1afa12541268c62915b09c472248a980b658ba34dc28d1ba509c601b86d7036a000c1cc839328ba5c047008d9d051609c459a43e39c9a000c34d83e310c73594422c0e71bb1210e132826b28ce356234dc02b1c7d065e41583e9032d186e91a934087c711a460b402b8056363a0e8d5b1011500ae1f181d11126000c3cb8795033200ac30d86270c9a4ad4305800d289a070434d86e907320e342c4871104be03646d6927118fa35c48dc973e8d371e5c3c9870b0d9519863cb839907261ba406386590501186e01583e303a21084001861b01b2368c9388e0703f2359c23a82d48c3700ac07283e30c3603640288213042235446cc882b07d236ac3c08da88c370f8c0e88421000649c430d803d0d36084c3308d588d3707ec1f1466180b225ca30dc1fb1af117ae32c86f280a3368c0fd8d968057000c01580511cde58b40728d8880a300ac028842781d635aa028c05109221a5c213802b03a2224c39080370dea06d400187970f2a066431397bf0852131c6d3842b80b2000c2c4897a884f00ac21081d100a2224c3cb87950b1e164c0cc84051cde12442138e690c4e1c1c526860b0c9e39dc3b385651a6d109e028802b03a2224c2028e6f092210840da80030cc61c0c6958d1b098e11e46d38037084e17bc0df805907320e3495f825e884f198c0e88421036a224c68d847907c6000c2c78593042207ec70f8e0b291220ac2b78dc71cee153469b402b83a2224c0288421084e131401581b5115a101473386fd08ea347a202c7970f266052015c1d1112601442108427098a0f8c0da80030f2e1e542c487930b26066437a85eb2c5a18b4369872509f600acab78a31147e11e424982111af619fc1f4854514e6362c2928a5680570144001962d09f60f8c2fe802b0926084410981fb1af6353c6bc83e90cba362c3c08d8c8057014426280032c5a0744449862d09f6184c1f18421036a346423c802b006e10140e0883b085513ee0728d84805718b4001962d005e00ac6b98be50cfe08446bd442b898a190c0da800307261e4c4218863085613ec02385cd30ba47643e645eb83a2224c0288721084f131432181b500061e5c3ca81990c4e1a6c30592b5147e124424988470dea19844e281e704ca17ac21385490ece1fa48b545eb8922000c00681c1036a1e543c98843108a20ec45486e30bd6186c73894870eaa5014539461b89221e4c53181b50006186c3a18a7326aa295c0918d68938b0e641c98e09050609ac4e248478e02297a34dc627098a1e5c3c986530d361b2c456839907260a0c42348ad89221be469548479c121c041358caa8d37194c31381b50f2e0e643ca839303321bd433684290922124c3308e09050609ac64a4661800658b46ad405183a2224c3cb87930cc238bc31380511c621b2c38b8e3880a3198471781d11c521e5c02886f50df24aec719405183a238a45ee8e33098a2f74719864303a201443308e2f0c4e38a444981b50f2e1e540cc84290d3612544568d7d108e0264215804701812f7602880030cc238bc31381990f2a1e5c326860b001a07049388dff256a0f8c2c481f91aba25ee8dc985c8d371984717862703a2224c0da80030f2e1e540cc84290d3618dc32686531c6637fc343935a8d371e5c3ca87930c164ad45318a5f0d3638e43888e330c861b8c132826b291637fa214cd2b1a3228fc336860a80a3198471781d11c5206d46cd84c700a225ec422405180a21e5421584290c6e191c2a487751c6d25ee3cb88a92ce638cc32686e90e2238e2330c3e30006084410981fb1c2635746ff805d26ae19824b9c475011d0f8e0e883e3107b38a43b6c0ed1ba11d8e02884c727a919863308e368d3321043778db126890f8e0e8889307de06d400187970f2a1e4c0cc83e3005e2f7430b876d0c4e20f42488bfd182225d44b984050c1620e431b864d0c9e19b460786f90d3239dc3b187d4907b1db43138bdd07c604040e88893036a000c0cc883d17da65c241ec1010f2e1e542c487930b26151472a8c070a4a36d460d897b0d3e182c3368c188edb2f741f1802f0202074444981b5000616243c985930eda18c42a2883d0c7a300472a85251836302c34f93d6980349f48fd8dba907b393c73584910a4a302a3b6cbdd0c2e0f8c01781d111260fbc0da80030f2e1e543c98199107a30047278491182225d44b98405181e1a6430588390df218dc3778e690faa4a9c32a8e071cda1db49a24c01907a2f740e88893000630042488703181d300631e8bdd07c607440da87950f261c146dc483d97ba185c1f1802f03a206d43ca87930dea20f431e866b27ae22642908525107649f4600483d8dea))))) (q (q (q (ReplayFast.packedGroup 6 0x301c8319087099a03047be4bfda10637746034be797fa2f9c1fb8dd3088e11145f98dda97cf41ec5fe8c0707ee2f9c5f98530980f0fe41fd85db0bba165a5fec3f520952fce22185fd0bea0fdc5f9905717da418a5f9d07b17e6112422185fd0bea1a0433d93eb03da1c7438b906b1d6241a411482270442185c81f8ec1206600c402b961100f52fce22185fd0bea0fd482a904917db1c7433d4be7888a4162413c05704d6209c9474be587ee0fd45f29047089641325f2c44508a2416a5eec44314e717f42fa867a915b29cc45683f50bb617746e891c894e70fd482449c58bfa181c3ba497b878a0f6a4bac975147e13bc52f497589b21394526497389ce24fa4b7c4f1127122b61fa9054913b13fcb584893a56a030a185c30b2761210e2f785f90d9d1f9e30a866a8eff1a04ba58ce08e07628c4b6414782de051a35dcf01040e3b0a355c3af29bd1a663198eb301a23dd2319c0e701aa3a4a29bc3a90d42167c3d04531a0e2419422590588a0b14fcaa0854089f7186403d44298f0a44d2202c09507c20ec43e44327840e376a16ac615040e518a14ac4af0c52105c29b85310e361e949cc85db0a09085634492cb0d9506e60188406836b16acc8a407b8496080c94240518d76000e02880031c99013644885e2800706d414a800311223992001c295000606e4a438db7005650f41718e19329a18dc0da924908de11b423085031aca396c71f840532de008c10a804d1cba01ec3078327113a654433586550dee397a14ac003005650dc14a80030372521c6db802b287a0b8c70c994d0c6e06d4924846f08da11846b28e5b1c7e65bc0118215009a01ec193889d0a161bd4335860f1cba1c6c732429587320e3425884af04bd06e6001802b0c6616243c98593037219fc2a094793286520427f87c91cc906e670c802b037211b4cb98e5a8373000c015838d0c6650dc1cc96330efd014616a802b329a0a54214865d042200acca684290cba195432d81b900a206d471f994b1cbd10a616a9951052b0a540dc802b0c66000c2c4859307d210a21f1c46527bd0a5616a86630372000c01594370c660fd43cb87950ada51e4a4083e3254e1c24a1382950d32305214ac02b0c660f8c3cb83f50f2a4a9c72f802b0c6606e42b684fb05291a6672f84fb898a38fa14ac2d5005618cc0dc856d290265341f1865d0f2e0fd43ca92a70b1e164c2b28709000650dca3c8663284e34f4a1e829503be33cc3b78e62852b5a7c6558295295a34321f1c02b290251e416a8663000650dc1cc839307c61c24141942709f630545e985238dc2397a27dc2d5085707ec70243e38056520431981b90ada0b54028994d000650dc2c785930caa159472e8e051cc61b0c38481fb0ece3072108c1fb042237f216ac1b900560b542388e5a85ab01440158003286e492472d86830d8639720dcc0eb037109c606f8d84837301440018d692c5a03946a740558b9a1f22028c4d500566534319800303321a5c075805500a2359c38182710372357a138cd6707320e4c13386571ab21c846b5828303f61f9a0dcc02b036a6534075805500a2359c381860f0c6e10840dc8d59085607ec32a866b1ade1a6444b41b980aa03ac0288d670e06000c01594370d2e0e641c6825f09aa653431983f50f2e1e54953865d0e4235ac6b784c5182a25bcbab852280a30154001802b286e1a5c1cc838d04be65340da82d503721964bba86610dea01446ce8e411c02183cc9c40518372000c01594370d2e0e641c6825f2eea198437a994d0cb2015431b81b504e2131c6d180510c1e19ac44b86ef328d09c6015994d0372195432c8003286e1a5c1cc838d04be0154022977501da09c4a1a83e284e30e4c1cc8281072e0ca413880d91b2e364417f8daa84e331ec14b8be68373000c01594370d2e0e641c6825f00aa13541c981b90e4209c4bba828709f632ac14b8c1484e30b541388e4485ab000c0158465182d09c6015827108ca38fa138c003182e09c202ac003005603acca68637036a015432686530e0e10ac23882d516fa22b427dc4c7098a369a215cd5f1ad6356434384c504d64d8495944298cfe15021f1cdcf1bc61e146ed41b98e061be4734419780c24afa015c02b01d60f8a015c3e309aa224c01581b500061e5c3ca8199032e189c02a8e271abe00dcbdf81b909f6390c24886ab1c8a10a421588428d571e5c3ca864d0c1629343888e4a89f700ac02a83e309aa224c20287171c9506e6015819700aa0f8c26a88930dea1c1c2028e42832f00ac0dc8d5f07c600ac7138e410d56390c248803709aa224c0da8003071a16240cc84fb1afe065c70081fb254225d46ce805912f5210e2648d9c832f00ac00183e31c4e39043558e4309221354449838d0726065c70a821117ba374a0cbc02b032d13ee38186132bea032c27d8e4524e23672355c02b1c4e0f8c26a8893036a000cb1684051afe1bd49e5883b1132032c6ce84fb24e239149ce8211032e385227dce0132ae1aaa0dcc843037213ea355c1fb27b106e60dc83f70f2e16542c7858903323974730862d0f021aaa27dc84307c6000c733962d09f5210e4218d651cb638b44b989c50332099c3188e60938b06644b982670c62164c2c4853d07c6124426a889300be00dc00189c50a4a36dc6a68dd9071a0e4c5398e1917bb0f841ec8bf2938b) (q (ReplayFast.packedGroup 6 0x1bc445288a707c20e4c60348a7871a301a452c07b07ee0fd423a88268de301ec1fb83f50de211d42f387c5104f28ec146802a8de30fdc00f8015001a0fd4378847b0a062294045835d104e051c2e498d6904f005400d882701821de44a489270ed6229c09588e4914f3fdc06a8f66914b0da41b2835f02de209c3bc890f002a17f49b285f5001a07041fb8963108e228684f9098908f081c0f790be904f0fdc1fd88118b92159a378c07b0bfa17d400a800d0de20da41b2835f12e207049b2828d204d1bc603d85fd002a181c47a86f1102225c40398827295a4d944fd87770ed23b4c787482780f623d4408897100e617d400681c10d7520462fe85f5002a181c1b1835d294a16b41d7818714b61d5c8e395992c920f3c918822e8de30054006808c8b031ba41424401879e4a62097c619327501ee42383f707ea32940f6812f00f62ff41108401215e160445286f5220a2ff4388871717ce444c2628687104d192e2d591aa8b0304bc1fa807b17ba2ff2200c3f5025e01ec5fe84430bfa17d433d812f088a01ec200913f07ea2ff41fb871711491006097807b108e32941fa8bfd0442111485b864b00ae089c65581ed002a006c37184010ffa4dbc7d1407b8de23294423807b044e4284097881100ae1bc4652807b0b0207b41fa911b22da1b8c3fe86ef251e45c438993f690231bc44238ca500f6088486346f180f6110c2fe85f517d91b8e125963e8803092cca0407b8b0204bc65281ed108e0fd40e886f10dea20448888fad22ba185c5e3871522be190c34384cd04da59cc41386e3114e42fc20087ff043a0864876807b213520461fa812f088e07447ca83f501aa412a378c811025e110c45084470de12286408844319e64592371d15d0d0e07b441386e3217e229c10c88a118fa4dca413c643104d303e1278c0e8b03110c6a684b30b01353600d80150182353479980d51e45353600d80150182032c0708f748de30fd42868c07223516062c086f10e362f1e8b2812f088e0fd488d481187ee0fd470b8e5a8de3180c2fa86cb0f261bc22c0c5f50e322f1c378412f88860fdc4238ca5025e42d4110912d07ea43fc22891230b023532378c50f180e54422c0c3f707ea43fc4238ca5025e42d4110912d08a2448c10c90990c3e00c410e90dd03da003400d85812906222c03d8f4b048e356a2c0c3f7226e0fdc42383f521fe329409790b504324264110912d0886114489188011146187c71f87150e36301c898912f04961602097c3f707ea43fc65288470886005400688112132353c09790dd045244b42289123011a0fdc1fa90ff03da05bc8038053226e1c5438d91310de244ba097cd4f1022329419583f7213207141fa90ff03da08b409783d920b104be37a861f0062416407691230e261c64898912f04d6092c097807a9a9f0fdc1fa90ff088617f42fa8d4f2246114433d912c9ab702e4259912e902320441fb83f521fe32944238227225a11448918d4f888635361fb8e3f226e33ce603850c90230fdc1fa90ff194a211c113912d08a2448c11181ed08860054006808d0bea003440881c307ee38fc89b8c07285e141a408c3f70dea4374896905907b20fd487f86131c7e091c89b87150e36301c898912f04d60abc40888a10b031604246850699570fdc1fa90971d81329600680151efe211a63ed09b0496457260cc2491eb1303e24b899c9803092c37d89aa97fb2ff4882844722792ff6225844522212f9e8a0844522291bc612586f1251d296e00f800d07ea0fec5f38124938b4e9429448ad82562522423c3f507ee22b4c4d84430bfa17d433d83f507ee22b4423989b0e3a64a2456c847138a22b438e8a5a97cf16cc29e41ab806206aa4fcca6f0e8e27e252dc3f707ea633a52bc4b3189127161fa83f7088617f42fa98d10cf63c02456c3f707ea64a2423c3f707ea211c7738eef088a3bd2423c3f707ea211c226845321fd211e1fb83f5220a112489146f9aa3a63da0c2c7990f9100ae2d68bfd00561e6460690650c0617f42f086e90b92271437c8185210a131442346f98c0617f437483f720be211c26481d11ee106161fb83f508ee180c2fa88ad14be296c2a690751fe61be4a4e9073030a4dd40c348ad898e13147bc81d1802a5baa015cbfd0bce30345fe802b115a17d41fb800d07ea11dc23a867903a207024cac5a92bc5074600a800d03a122b63e38be707ee0fd44568c0d08ea1c5c388906b20a241fc8158491049648041548a0d23262652456cbe707ee0fd44569057208e408452b96b11265295e30f86f50e2e417412584912dce1a1c90548ad87f20fd41fd8a57115a13142d685970b92271452d876720a5295e5f38a571d8224cc30f87c707ee00541fa84750cf21c5c83495f51e62300426692bf1ee530065098977855225da52bc3f907ea13145188a570d2e1244c578a3e94af0fdc1fc83f507f616b42cb85c908ea271452d87170ece45aa015cbfd17ce1e642fa83f70c0e0fd42c7802b1ba237946e98dcb1baa30046ef84c50ebe295c3aa87431bc1300601887110e1a376c1938c011bb92ff65fe8c0d97ce24ca605c6030bfa30325fec6030bfa13f42818bfd149a28fc6058c0d8dd21b646ef4bfd8f3213f430185f50a061b2c5fe83f50d4e1a7c4d58a5f0772302c1cc802b04b5302e28186030bfa1ba41fb80150036) (ReplayFast.packedGroup 6 0x92c1368986885f0fdc71d80271ca6190c1fa8e2900063b043c986030bea16241fc84b90d9a1bd4246838d0bfa181c00d889329be1c5c727842f13f1303e0158973129d298e006801b0172000c3c983f51342139c7608e29181e360251fc00304963b024d0ca63147e1a9c4d049758c061e4c2fa86d30b1225d44b88e509c2b0e6470a4de3879a56626e7c35f25452f9601383f720ae3dc4264905e944f133449f4a0d9d963b0247cd1eb2af5009e01387af8056253a385c20503de081c7674545a11607e475f40278e16009c2a287af0b3a36ac47c8a0c8f5f1c2c2a286d71c4238922a2c7af0a8a045cad68d968f5f1c2c71080270dae290c6e78a268e171ebc9fb97b10e151ebe9fb870b079e2f9471085c10f5e009c00a801b1c5e1c440608de3075e388c11c91e52ed538be355870a97cb38842e087af004e4fdc37a86d707ee0fd46e0906f2092415c6ea8cab075e1c446d58de317ca419c9348613077e0f2c1e483e1123664f44938239061640ca712d875144d378e6d583f707ea378c23a8e2483d30eb40f448f9a7ee32ac71080270dae17041e287bd11ba21f471788f90b3a61d4c6e4e2f8322175a712c5d500f60a32711c35f23cd3886013896e9c2713c427a8a2a94b70e3c8ec47af8f5e373c3d7802727ee1c543878a5b09aa1b5c513d8dd12591ebe3d783ab144d30361d58c0c8f5f1b5c01384d51c264fdc38a87af0e1e296c93483bf2425384e49686d727ee009c26a87150e1e1ebcc6e8a5baafa36aa3d7c7af30ea0ebc513d3f70e2a180c2fe94df0de51ebe9fb870f0e2a289c52d87af2b3616c4c394a7fa5ae5fba52dc5f50c0e1d5c8ba96711399289e9fb870f0e2a1354013957d1b56064c4ee8a270b8236e22a2c3f507f6045c2a24a078b821eda385c6030bfa1bca013c973091a4fdc37a86030bfa0fdc1fc83f50e1616dc50398af09761c34887912b229a384c31e861313f23b04b1681ed28c2009c77f82190de642f4132993c940f4fdc4b986030bfa1c5427f86f3140e1aac6e74a07a7ee1c542fe86030de61aac9fb87150e1e55f436b8a7f0b3e49a41e28a5b140d294e7768a531de529fe52d8a3a93f3184c018820728c127364e689f894a7111c788497192e229fc4d886a314a5387e0e1822e9c3b29fc4d882a11305386e8c9850a9bff17f42fa83f7002a00341fa8dfe9c2b000c12d4e1387ee0fd4887912b088e45326ffc67d2d5507a620081e923cd37f61bb91ba9bc722148d098849ba7000c1cc838d04b5284e1fb83f51425373e0c9892c942711dc2fe85f507ee0fd450984749b8f057c7e548fd921223e447e969511cd2f965f283f707ea412482b844720cd22b6456892692eb0fe41fa84d5097225d26e2c9d712d6068c4c7499589f226526e0c18f11c9296e1fa8a5b20a936fe27c991a8e170fe41fa87130e1662ba6ddc8591111128e25183da9b73173c6dad4ed110936c635f957c9b57167c2ce8a529b5316fc49f4da789ce298a6cdc5b7239136667b280cb1e5132ae6558c489b2f17d43038d918eae4f4c3aa4d8f800650fa6c6c74723891ece2dc83bd2afa1ecc6c14d858776543a378c5b50de1360e360966c9afb006cb36496387f20fd436189629af7136ca804d738f8635c6360959a9ab71b04b3b4d4f8f920f9a6a6c7c3110133ce1b18094980f0f146034cab801a006cc8487c31ede02e2652d5ad0ead31f61de818a981b0d5ca0f45458b6615125eec3ab17b9302e1fa83fb0ea616c42a24c07873e5fb4be64bfd8fa232625f9c33d038e42b25f6c54d20252f9eb29947a939b1d0c4e64bdd856e0d5c1774bc787465c6a501d5611405297e15b8357079a0c7a52dc3f720c62fcc223907c94470f2c93349ed9cca47224e6c74513d926562738a5e92c716dc05b84c0927313c42ea4933879a5fba487d2650b9d1bc61fc83f52b7d00ae01588a50a06179c37887c70cf224b4154890e805700ac378893308e6005400d80c10d31229e2fe85f50cf9033e3b38fb48057180c2fe802b0dd21bc42fa83f7002a0fd400d85e70f8a19ec33e84770442030414280cf127e13a436c9140819f288c14c89cc8057255430185fd0dd21bc403d8939005628ec53184730db2033c45380e71816296a453cd6b180d033e84380e71e2900ae30185f512c61b2c49c86f100f600ac0678a31147e11cc34f88a7180e039c78948a78d3e039c6b440cf803601ec37886030bfa1ba449c89630bea1b2c01585ad002a0a3406084730db2033c2ed88a7132a4722067cf15019e3f024cac00307321b64737825b12e1258e49c85fd0de217d427e867a9273265449c8a630db2180c2fe86e90bea1b2c52984db12c6453a49cc6030bfa1ba42fa81d1132a1b2c49f83f70db22f1c34f8938978f453c89d84c71f75265630185f5132a464c3664a13811219f2499ca730de1209e2e485648de301ec49988270de2180c2fa83f707ea11d427e8bc70d9625541568a0d144e1a7c50986030bfa1ba436c917f1cde301a5e3c82712aa1bc45ee86d9178d2f761568a12978f209c30183f507ee11d42fe86e90f26005400d8a5b180e030406a8fc094b7301c84348a580f624ca413c8a50f82209c1fb83f50a0611d2413c07b104d22962f3850300f60a3460646f18de2229404a497192e2293435389aa92e31a7c350899c92c71a7c4ad48a58f8a))) (q (ReplayFast.packedGroup 6 0x464c015894f2b1e17d2006c02b129e3704013801f00360054060802b129e00344ca83f72326142c7b9906b144e415a03dc3cd00f5229e2e095508c0f13e4301c3cb326517f61e791f6885f460c13590cc801b10bc015894f001a007c4b196710beb25bc493956124ca263a217c00d321a007a10dc93f29e2246a0dfc5c112710036655802b129e303c2e08975002a00340df801f075a0f341f0835d011652b42fa81c12fde009c2fe801b12c636ac2ea88852342086c06092db03ce283438e90268437260c6208966837f32ac015894f181e170400f89631b5606fc0c788ed03a3243cab041bf8056253c655801f12c636ac2e08c0f0baa220c8ce802b1332253a03dc35728d5007e1d7801f0b7235f401581bf129e37041d7801f0b7201ec3da81d130e600ac655821b079a0d5c202421b843600ac4ce407b8436295c00fc1d1037e00ac03d894f0c06086c00f8015001a006c30384ff017223f4060937d024a52b421746078bea181c3aa88f5147628cc3a1818f20ed180e48a802b129e086c26a81d1037e37042eb88852342229c3018e1c914f14dc1d494e914d5180e01581d10f9233cc2fa86070eaa180c3668027001a070c4e69185214a30048c041d183a216cc1d7801b2d9107462d985f50c0e4f4c0e88cab0eae307a0e8c015037e00340e8808b0436229caff897283a316cc10d81d1239227b427f89aa93db086c2d993d30bea181c1fa83fb0a7a1d5c655897293871d9c8b749ab837e00ac4d583cd06ba10124dfd07520b23dd48119034935717f4303877707ee007c00a81410ad6172a4cec94f09aa175c441919d133355844934973805614324add2770406081c0f790aa91cf5584456d2652b1506fe00685f511ce06fc10d84d50056253cb3888ad1b2e25cc4e6895b0b3e2454c7b88cf10fa263e4a285c12b15261e844902d0e36092c840497386ca57124b8c0c10509239eac9821b005617f42fa800d0036239c05c94cf038625c428548e7ab26086c2fe85f5001a50bc0e188e712e30da4ac780950e3a5cd2473d59312aa2454149891a915b59c41d7821b001a006c62485b92b5e02e425998730f691d76ab0898e8c8755844ff43f982de15aa10dc3f90c86284c32183f9112600ac4a7821b321217d400683f507f616dcadd91b90386563c4b98ec10eba3712449c3f707ea19e404484788ebb17f430387770bea1d744e6915687f3190c10d81d10056253c45688e712e20fe44d58d9b09f216ec6ff85d7110646741d7802b129e5544ab089872fc2263a1fcc21b0c860fe41fa85b7112612ea4bac02b1b82253a4b8c02b031e253a456c21b07f20fd445685b7097522b632182a712aa224e1fb801507ea11d423b86792e7d1c963928be520d61f6e2668f728e4b009c5f284c5098e3de2321c64300f628e415389988c8701ec321471f8fb61e82321c02b129e086cc8483f907ea266451d859f075262bc34b87a1118a233c8ce887d0056253c2cf85c129a227ecac788f5031e174a10dc02b129e224c70988930bfa17d4321868107ea1c7c392910907ee449432188930bfa181c10d822906ba3be43bb844926be45aa10dc3f50e3e1c9488483f7224a190c449821b0442227677c8449051a41a210dc71f0e4a43941fa910904363b0430f81ed004e453c1fb91252172015c44e826b251e201c3ff80291ea24cc47d282852c312276115821b804e1c7c392914f07ee44941fa91090c86224c2fa800d0386089410d949b075642e477c826b08924adc4df47258c0617d439286ce8c87180c2fa889d0c861b3a44ec71f1126009c1fb83f5224a453c8849149088e190cb0d471f933a22b4382899d1126009c34b89710e3e25d445685f5001a0fd400d8a4d135622741268ec103865e8c53583ff01723d1238fc7c30e3d25c64ce864312e1267634b8893004e267439187c300f638924d0c35d2b1126764498a72915b224c321802722960fd4456910692eb266451586a3147122b64b886970bea003437d8a4d147226ac1ff824b14d63b04bd181c2913b092c38289aa9127227444986030bea1b3c221800d003602e401383f5220a44fc8a089751e9d227644e88ac92eb185cafa48ad801a006c05c989c913b32ac44984430c0617d4369802707ee0fd48829123227e450430b95f5134213347a793311f4509ce139830a912700ac4b7894e8e4b32ac3694643804e180c2fa87250e421f0c369442f8bfa0fdc00f80150c0e1ddc0a0856b115a36620e8c6030bea0fdc00a801b0f2610bc36981d11c86030444941d18056253c0e88a63085f009c015894f03a2190c03d8393071a16241fa83f9097222743c98a311476167c34b899907521e84462919d29e226fc1cc828709ce10ba44ec89d0e2e0f9a321c5890f26180c2fa86cd2bc625d20e8c1d100560e341c987931a9d07460e883990726009c14389ed09aa01ec3c98dad0e36190c4498e2f113a26844ce89c30522274a4cec99d130e1204719c3cb0dc202f47c149c38d4e0a444e14e2f93320a444df4dad87ee009c03d8e2f146236b472584cd1cf138be01389ed0f26180c2fa889d0da6190c6d68e791ce613344d04e21800637ba4f6c7931c4200ac3e4858f0b1227b2712ca2b13321a9c51d4e21871a0e4c38e83e69127009c7378a271b49190e1fb8e4307ee000c6f68d9d004e39141cc8393050e) (q (ReplayFast.packedGroup 6 0x81c4fc87e7091a226444b87ff2c7e091c3698629051a378401887ff035220ec0dc819507da1e4c47e87411a421b743ea44279cca073424b876d08a21c243cb842701d619049458d6a8c83000c6ab82070062184c3cb87930c724e744fc8899091a20ec3ff81b92c7e06a412386d30c521d1c6b64427800608bc21380eb1ab1109e228870907320e4c0fd8c050e1a0a0c5e5826b084d125e41e85890b2a12e40e68003092e190431a880b1c9a003444f870500061e5c3ca849108a2346c2918a290e4237dc30586550f0237e244fc00d00060e641c6825b0f2e1e546f88e4f049612443838c5318c6266c2228721279e182a405c00d0b12165425c800307320e3412d87970f2a18dc305880b1be2393c12584911335202e0cd863f3112380c2488a288c83073424b85890b2a12e40018399071a096c40586410c7618fcc4488250922314c1258df9085a379a412ce57085a380a405c00307320e3412d81cd1be2393c1258491164119062c485950972000c1cc838d04b6622438286170006148c760849118a60a7c00187930cd6518444c802f107636bc20182e50a421d62291c7050c2e00c41259446892f000c3c98e511be6399c38480310c3e081c22884970a464f4444c883b0ffe06e40d485212c85148e31d863f22d610b47044497801a399c00187970f2a18d473884970c6e18fc305819b1c11125e0018df30c3e00c49e8889910761ffc0dc8747035107360068e6500061e5c1cc85950f2a0e342c481cd0336194c10f860b0d06585c99786250e221c7412d84b90a4619041468dd11bba000c6e5824b1772314c1028491092e35849988d808c83018c2c485950972190440589b9246a389a320c00d0b12165425c87950f2e066c305860d085a20947288e551cae1cac72980031d8206541f686870c821f5444f87fd11621b8c6c0820526623582412c44508a6018c40592351abd202e1c68589115e4cc40c546ed849a35da291c1cd043e399434183990e220e4c143948b00ba1c74c4b41cd9cca1e5c1cc8393039a1bb4291871d28d21a0c3fdc2290d311bb632894930e224a02291c6511016585c9b188c307320e4c1418003071a096c3768e5f0a4639342298d648a472094710824b0a461fec70448259772148c710480b80061e5c1cc838d0b1e0e4c2c48793045224b4141825b1cbe20940018ec11c063944125826b0df6202a412c0030e0203ac6ac8d571ad209ac125880b986a261433a97d88ddb38a40758d5c8a4707bc1028d58839b39943cb89271cca24540e686ed04521e4c2c783991cbe0e4c14185930aca0cac29187cb1016246ca53836306d2209248dc91b0dc21b64658491b994e1b6c69e4825884620941358e04904b2af463d92d318e9202e4058c9b1929148e00687970f2a1c743378675104a182c516852313791bb62c9858f0aca000c1cc838d07261a0c38887170506096c70286ed123624e41358bcb179a108c5e74939800637d41258e6e9237000c48d46ed80061bb448dc1ef1bdd1bb65de8bb908462efa0e6c91500060e641c683931bda380472486491236000c6f6879707320e342c785890f2607b41148d5f004a012c4968e430c32092c94287fd0dde073494782651c8a1c44376492d8c421c5c3e486cd0d96096425985e0924f1c4495d491b8d061c4438b81ef0506391412d8e4304d6092c5d949158b1e164c46a92c30f2a2426327877491fb00c441d87ff03721d240d448f5806a016c0b5808c91db348c6648cce91cb0e1c0c348a589ce463a449c5130a791c960c5853f0a8200fc31784a9083517d6006825f04b6026491c449389263fbc75781511f9d124e7e48e9b029e3a8a1fdc3fb15420d1454e43fb86960d445ec43f7ad52606c3da43f580124caa015c02b07ea3d3c2488f4687eb125424b9104805744fc7ac84932225009e0138eb503f240da013c21303f63ab200fc1152aa5003600688a480370e7cc82401589ea175a006c3f5003e00ac4498725002a006c060802712ee0032015c3f50056253c0068da90e4a007c1fb84d509fe23d42ea8883233a63943b088ed001a00ac4a788e531c90fd62fa802b129e166c00f83f507f656ec4a248f58056253c00f83f507f656ec52148ed8ad604ec3b489268beb00ac4a7800d1b521c9447684d50baa220c8ce85f491db284c00f48e58ece25223d7c54d20b11c9601587248ebb1d9ca8f4725929e064c00646f1aa7256b2321c86910ad132e2e285110b36173c441919d10de1eec3db854f06fe132a013c0270e49007e00f87ae84371d0c2d19558803f00346e09911003e086cc9a96630bae29bc52184d509f21bc4535421b9b8223b41de88e50f261704441919d2ace1d84ab0835112360a8c15682a9043623f4321875d11ea25aa47ec2b704f60f444af839b03a60d649e148ed910646740138a0305460a6415489b111fa274a00fcdc13222007c48483511b4e175c9e9891a803f3704476801f1236175c26a84e71229246e1e280271106223c8ce88352ac20f6c151829905520e7c4c589b513ae601c4b3491593ce0e7cc8289950de225ba3edd06b0fb6415a006c00d125923f6c03898291eb06b46ad48819102568c3e848f389f2175a476c121181523ae1cf834307b517d61e2893f234e255200fc01f001a0d441a589dc803f0034479834511d500360069671003e) (ReplayFast.packedGroup 6 0x630a108c59f0b821c7a0e6c5a32ae104a601c8418800304a41668001039a1e542c7859323c265420e6d23502530b3433180011cca000c10881cd0462120c0948e051c320d546b28003073216541c6858f0b120e5c2c984551bde3984716862f27c20a5445d82eb1b6e3974130965b058e093c5da43558006198c1188d6500060e5c1c6873b05da08442278def1c7e0094216861d06aa1ff49ac86ef26f2370a241c2cd0002000c0e687931cca0e341c9839732a2120c29184c32c89148e9f082eb2605130e0018d651bde3814716863f0a4603ac72e871b1c9907366ec800100060b34331822d0c364e241c9838d07c2084426181cd07b238620e6c003072e0e3417583930b121e4c2c98be317b20c8424a81cc89870e34001839700020bac1c983e10c7a130c5ec463d8672386230dc3930006198c1168211072e0c7c5818e191c0a0be46e144c389860732307d4c30acd025e2c78593012e5162261c7950b121e4c2c987570eb218bc29f44958eb24c0c29f442d9c320b247304355872e0e4c1908e191c0a398c0f895f6859b396c732800105990b563cb87930c421b2a166c393071a0f84165c58f0b121e4c3e5877d0e3a17820e6c003039a37a46fb82cb1b5d073694b82c9059a36ca0e5c62101bd05be5c983a91641037e38b86cc8003073472d8845039639940e6800101be186c0b7839907260a0c2158003071a35641178d6b0dfe09ac5e9871b04b61d045d9416f8b1e164ca6182d502de4efa16ac05f071a16240d941cb9cca000416a81cb01be10b424a860f09aa07341cc83930506656c70283550986397a307c7950b1e164c3078e62892b1e542c785931c921254307d1ed25864eb224ac4951c020e641c982831c8a130e1358b1685ab0b540e54495800637b43c9824b0492390c6bf871b2f250d560018def04960d52216c6411c2d0d56ca48e1685ab1e041c685891c2e39849f081868397037c00082d50d36072c3b480df0856203216ac42b00060b546ac8d571ade357c30a87e52c1665aa16ac42b000636f40e582d50c2a184c3078deb2bf637ca16ac69b0fca582c32a828d1bbd037e00080df10c506e600182070426355a06fc1b905aa037c70b828d1bb10b5610e816f012506e610e805d287106ceb9881888253359422b8e4c800306e400091c106a900060dc8001007264fc09481cd037238843208399072606cc13282830502524c58f86dd0496399c7218e090c2a1c24c9e41b3839a06e471082d50252190424a81b30859125614685950b124b9425f826718a637746ea84951ae910b66d2824b163d0b5609481cd0002388402e8059051a364c0d9c0d9036509c610381ef1c0d06ce7278e511c0618543829938825307340dc80010c820e641c9812900ba017c02c81b3050209c41348b1701b21b72138c2711b4504a673281b902520002138cd9f089636720d9ce071c02112c7014129807204a4046858f0b120da4cb141298072023a06fc58f0b2620ac2b4925e800306e432081cd1cca000c09486ed01be000476090a31be237cc6ab8ded08ae3164307821328c62ee43908897045e21043b186611b29000600184c30ff2081c30a8bb9045e09c444c88970ffe21044458001004a35846af933927aa06cc6b54271840e09c47288e3b0e0a18f43f34271840e1c2416a87e70eca10b472440df8dda19043cb87930c56470436686d30e1a037c72782711acd037e00680df0dea000c3ca87f9040e265c5dc8c550d5e08bc31b81d70fce30a444c86e10ffe520c6c440df8006037a376c0030dda47043b680df9d82355c06f8d768edb09246a98d808ddb1b7407587408cc31e5c32c827d0de504a60dc81cd1cca198409486ed0e83000c6ab824b1ad11bb673281cd0372198409480eb0dbb28fc72841298842000c26186dd1d82358410380250252222a36ec4c30006190433080eb1aae081c38486dd29261c845e19235045d1b7626180030c8203ac6ab8207246a35440018399072608bc140961f1ab1099e00182670dda37ca133c24b0492361a094c7fd0dde04a4701819b04ce18bc36e4129809604a2330c64100061e5c3ca87930c56470436686d30e1a633411784c30cc2358406e8d808cc30e641c982830e8207ec3304741800635646f38e0b288235e2330c0030cc21d046ab80dd1aed1d061248d528cc32ee45d9845704d635aa261c4c31c9d19060018399071a09648e08e14898703ac6b344978066109e02f808c837307340dc8e4f01da376a0dcc4971cca000c3cb8793084e3b0471480310c3e081c2618e530c721bfc3209889273a27e444c848d10761ffc36981b9035218a42908d231ca919060018ec1040e38a4018824711161ffc44c98892739130e71480031d821e5c3c9870d0c82358422a8741048e1b44c14977f091a099472a946d10721bbc26186608e83115438680031d8200c43cb87932402222c24687fd042a1b2c37782650c52130c36ece550cc31e0441246418c821e5c1c98793018e19842fb95ef199a1b2ca498247091a4cf4900464180060e642ca838d0b121e4c36e4427892e399400183990b2a0e342c487930e121db422884270c821c3451b86610dbb12ecb0946618dba19840068033072e164c04c908f01191b7602c86608c8319040768dde8c8319042288003051a372a320c63908a2184c38487970f26)))) (q (q (ReplayFast.packedGroup 6 0x27e236ec98b071a0f9c4b480df0bee262c3c986050f8e00043668443130a272c4bc889114f61c1c36e49858bee18243c987571ce20a9c4c249798bee18243c9875703321a844c2824b1bed25a606f85f70c12262c3c987570c0a26b44de80011cf6110c4b487c70d9a269c738869f0e0e266c4488e5492d3066406f85f70c12262c3c98757137a37dc0cd8e0d03de25744d68e7b000226244d187c90b3e170433c8c412fe623141ae919d29a2263206fd19b13160e341f0896913160d5c06f8978936f1da450040df931618242ff87770bee19f40cd819901be38440f78dfa81bf1e4c30285f7033606740cc871101be0a0c4e98df51bce37e41358769136d274e0cd81ef1c1e38243b4824b131925e61ab897892d3274c4b4898a93a70d8cbf9496993a652b42ff86090eee25a43b4897932a239b24bcc32b27a625e24e9c19b033210ac1388df092f31e4c4c0897912ba25a41d49758939b11bc2a149cb939629ec3518a4e93971a9c3508a48932f092c8524995932e1d144ca49b983f63b124d8d08d03f6426a4cec19d033e0eb41cd498593e61d1453d414982923b6c0ae8e9c829305240ad8fd692cb25940aa815b1f95259674e814f1d4905860b081551ffd22ce30285f723260ee436598d290170a8c15689a6858f066c0cf939683e713f42f341f18016004c00c896503e21cec41582c703e62624c118291136507ce16381f10e7625940cc83cd31c607ca375c79313390b1e0098019018225940cd81f1058e0f440ce8280858f0664c0982c71372245a163cf6d05923da20f8c96503e20b1c40583cd07a2604c1c389851166628cbf9844303da18142ff819b0dd522ce2ff85f7033606644d888b3046126c60058013231602324c2c387130a17dc00580130c121d6c4d898a3022a02324d8c19b033208ac221981303da18142ff819b2fe61bae33c846b08e61bac4c789cb1ee63de4a158f70931f3dac06c9032930b17dc304819f03320bac652480b858e066c4b2819f064217dc304880b0f263642405c5f700160674009819f0032202c1cd83bd26090b1e4b289b100160674009819f0332006479b90431bc240b44c7882b130a0e6c0bf8fd3058e07ce0f98988930b066c81d83d1139925960f885f70c120d644c2875712ca00641ae801313a60f44bbb49d3833640ec4e6d8131ef6272ec558269137526164b2800b003226c40f8835906ba0d844c280b90b6e0674009801d0f2656b41de982f23be4bfc1e8830d3026272c04689d3139a14d44eb920f314e49ac2cb85db0b95275e25998a6939b002c00c89cd0171274e2ff8013247a15aa4e5d813001600641de95ad017216dc0f680130816273429a89cb0ad215ac2e489d313ae12cc27f96b493af066cc5249d384524914c5349cb80160064ad685350172102cc0987930b6e272c4eb89d30452629a4ebd26b3061274e20585ff2775272e2ff801309fa272caeb49cd877a18142ff819b2e423dec375903904c125960058019136207c41ac835d06c2261405c85b70bfe004c00e873b12ca1e4c1de87b5305e477c25b84b307a2604c44998a7011a272e11493ba92cb07c41ac835d137a07cc1ae8964930b17dc3048c490eae3cdc4c289bd93121d144d649858bee18243ab8f3703e625963a282a3144907ce15189d883e326c44b281f112ba07cc154899083e325740f889850016006405c895d0336004c0cc901b2b125cfc4c8942f068226224b2c29f12ca5624c5e41f1833606647958f2d03e23cba4b2c29f317a07ce2fb819b001606740098609033e06641e683af06be0d5c1cd808b0f26372c6e68d550eae07cc6f089650e8a26024dcc0bd127526c64d889110152029c4dc83870522593c4e049b9936224444de89b90b12262a4dec0a7240626e61518291137526d6148891693630f44c1149ab849a0924814499d877a477a4ccc6792fe5265e4fb874714d926563a189e8931f0f344c5c3af23bd26160cd8199203a07bc81844db89b6545a4c1c651273d25de0e9925292eb3a1473f8e9101ba3c824b9d0ef0f0645a24b7c4f909ce2bca3a0c2870e820a024b5c4f909ce2e6a4b3c0030732385412c870d0ec5258e08d95f085df0adc1ad82ee92bf126c2bf852892ab0904242494f83c20a124a4c0f5030d25163a39558927f541c904958a927316f425d492d8d925a12493c5110ba24e94295491582d25b6c1ed4327800638546e582d5064d23f69198f64839f0f14b2b4025804a07cc0259629039d230e327873509850216042807f004122be0fc928e913f018ca4a488b813200ec00646898caa483c34483ea90c7019421d44bb8b36174a207c40f016612ea422c3a329d246f45e348418a2216f42a8483d8b924f0241dc03f2d52107c31787b4801b00348d24839801a6352415c00d31692096006965c901b0034c5d480b801a5b623fcc00d30e11f9e00696f48fcb0034b67477d801a505a3b6c00d2dc51d96006966a8ec70034a894741801a580238fc00d2a891bb6006956e8d5f0034b3a4119801a046234dc00d2bbd176600685d88cc300343574641801a577231ec00d2449186e00692bc8c1700349534523801a49ca1f5c00d07d5130e006860a80430034010448387de648a216d23d0bf2122a1aac63f0fcd0b363e48c98852b017c9de426193960ab44dd424f8b3e1704b2b85d306ee) (q (ReplayFast.packedGroup 6 0x41e44db85f70eae066c009801d0332099c84489f701861f340a58987140316b499349f7a0760bfc7fa496d8ed641e24aec95d01be25b24aec9f70546257206fc0df13ef091c06149e1876e1d6a415c3cb0b3e2782005c5f70016004c30480190eaa20aa452c59f1149276627c921893af1da483c49b78bfe18243bb89b720f1274e3ba89cf8ece41e24e0d651137723148ce956c85db0ed417649b9876a274a0d8c1b12ced26ce0ac8eb2933b16d43da49998ece538ca9b498f846600dc116498b80ba00dc3188d8e930b1a9ca60498189fa55fa4b0c3bd31bd255ebad8884927716bc4c2440f8b6e103a49ac5c12ad5244619892d292170174c9748af8b4e46aa025c04b115d230e0cf88c2915300d445448938b4e224a477c5b532051ce61c887388d6f1adcb4748b388d24eda44dc0031be120e619994e490271e4cb8847a187a261b23cec3b510711df61d2983a8edb4f4cc5b473987321db2385c2bf0e711c0e1de96a52af91b7608b96d28d97139c27c8c148947128c5fc82a31785128e15682a7176d0f5e2cf8b1484c308e4c1c41cb8946174a061c6eb0396030c48882610772002c00e83d70d96245a1ebc91725fa252cc698697244e17dc30485ad2b62061c3ab89950202255c36e83d11246247c49483d70f3a232c40c89fa8dbb002c00e91df12ce39ea365d4df079e259c4ce4261916624420e5c0c31222072c14c892883970eb4c69819d04ca066c076829701aa072cc09890b04c21c5c1ee97f284c3095c3878faa8397066c4c583e70e1a1c6c729826b1c05067637588b2818724440e580c30dd6067212bc6dd1f8209a4865419d875a634c0ce819904b202dc30285f70d96245c0cd981304ae1c344f64257a07a09a47be40c39222226c0e589110186095c1c383bf04c2066434b819b0016004c36086c30532273c4e083a30b4a1e8415488d112c220d41ed832b04565fcc33c8345011a274c4d942578d2e0984361825707721c2a12bc19f033a0d544e0825707720e6a130c29904c10d563c9981e84af00041e28299139e0e8c2d282a90f4225844688679106a4c24bf940c38396244430285f713760d5412b87030dd6289405b8a090d96030c385d1df033637346f2826b0e1a275a061c00b002623bc4dd829712da1df404685a500320efc061819b0e162864281898f04d209ac7be870d1ef11c2e278926904d609b436e871b1f091c0e3758257014e1a5c51280b7141216944094355922206740cc8259077224420e5c91103960d54381870b11370ee4c69470b8dd628940ce81990d2e1c2c3618a090b4a0ee412c80a71027204c46688592d26283a409c19f03321e843cd83a70e765b1c4ec470b8dd618142fb819d03321b2c05b83b904b11c0e488819b0bfa5ff44ce8dd3033617f438686aa86ab1bac488819b033a004c0cc8355075a100495f825886ab072c13289110c0a17dc0cd800b033a004c0cc801911de0ee4c698259016e282436586f50e061c2c4b682af1026226c3be8229011a110c49a83550e1a25c249ac19b00264afc4f343558dea066c0cc8a0f09ba453485e83551d811df60cd8199045e19e438c8717140a01d42768efe8e1717fc0cd800b002607b4039808b0efa07bc38596171da91df60cd81991d8e3af438b89b88e071df400580130e0607b40458a008efb066c005801303320cac38181ed03ee080c107808b1d791c0e00580130e0625b44cc808c839724440e586050bfe17dc0cd819d0c12067c0cc86eb0772634c12c80b70d9624d4141877d0e1a379249ac6eb0772634c0ce819904b202dc34b83d111c2255c49a8923178e1694163d44f105d072e48882a9033a06641dc98d304b202dc0e583a3073e0b1c4f9898113ee0bb61b389d2858f18142fb82c6839706740cc83b904b202dcc6986050bee072c163c6eb0d95072e0ce81990772096405b98d313e61a5c0e583c507b620bc8d08957126a1694c2641cb8d2e0cac17682c711ae46840e5895685db171c49d42c78656559c3b082c70672248a0e5c19f03321e74c26873b0b4a0bb40e549eda07227b2500c19b033215162a281ef040a3b224ffc6db230d25463e8957c8dd72544375892893f70cb4159985292a30ab44a882a3077a244436098d293e70eec6ad46eb80321bac3e19909076216e46b896c88dd71bac1e78917053a25424cec3cf133927b67b5826b1ef110be3a3842e93d30f4419449e78e1e0a124f0c4f93265252e4948193129527761e291ce93af06740cf8ddf073525de1ac897693a7067c0cc89d293ab168c3a1990e93a70bac08d973c93974824c8049bd870e1dd419049b58ebe169ca6649ab93563cd4126824b1e5526b62cf9716934f3c2c80b81511fd1268e2e4856893374684acf4991908a25024c6c59f0ba5262623b822908e925e62dc8c7c9017202c50f82a7132110be3b4842e92d3167cc7b40df81be0f3c4da89108dbb09b41358f8a84cf1d143b489d483971d144f040df8bee002c304801913161e4c2c4838d0b2a037c3ab89690dba0f9c3e480010dea072c4ca897904ce261405c497981be262c3c985f70c121d5c4b4838d07ce1b743e486f50396265400085950b12164cc54871b12f249d24c2c4ff2d3525e6c5484b70a79072e00084430f2618140cd81991bee3834124824b1b1639c4c5481cb091a12dc7358e350c7e) (ReplayFast.packedGroup 6 0xfb449589130f8a52944ac84b109661a8488944158a02254a152c4d7054a17945028414854b179420a919309c20a944cf45e5944a17944c8879909ae12741e28a0f148626a42808a41148a0e04af0950d0c5e22ea4d4c3d50f9626a45344a438b5a4c9c4a34a258bca264426b8a2511ee241447f8501078a4ca45078900944b105424e8a249353561453845e59486464c2f282a3135129263a3852c8bcb16b428085e50f820f14507932714e9179628085ad0bca17246d88a1f14e9290e26b8a4b14a20f145078a45147f17245154415893a24c2026c5a9009a178208cc1190042105429f4a05947a13862708a04947700042cb4a058b8e0fbc1f88a0488b7213c22d4a25829a289251cc439087617bc002841a946f106c4494a2d80d248f24c2c7d9290a644a26bc2ad12a6135caab82a31225135e24e84d71262289447144d7945a543491380a712b212741f689311226261426b893c945716ac5154a338832105c002945294630fb41f995070e924a4a512c3ed07de01d40c68eb32096289482c4a2d855a254c4a18991093a0fb44ac87c1077a571cae8911a94571f042f1445b87da0fbc03a845a92db0bdc4b64a27943e2402512c039084d280e34b873b12c126c699393010bcd21862d683b92452002c0c3449d9362140c49e895310c212724d8c49d1362256449e88611406254a430c3c510c1287e1e28a0e92db1de44b64a0f87e60fbc3b395370b8a5d8a430d1a710c224624d8ca0f136212743cc83d511c64c349138199127a244cb4a8936941f12744c88942936326c424e818d078a0e8c1a897ed07b526c64a3849d031a0f144d8849d06a2473c4a149b1936216944db8936936312740c683c507460d441ed882f23421e7c39d95f118820484490487b919a2164250487190e2219c294449d941e1274495895910f616942d189371286179c3e389b090f724f41f983f10b8e289c43c887b118a237450f8377144928a63e397ee944f0dfc1bd8a1f118a4674512c5ad264e54dc4a34a1f988253a449093d3128524662e383ef07e21b64bf4449d92561274aab891305225ec448c449d927a254c274849c942721bc432449d92a6471c34b87c50b56127449b964d054e244a507c4d509fa140c50985ab1256471c34b8937127a12762e383ed07de0fc49018953014e1b64507849c9433560424d4a13927a24dc1f683ef07e225644a985a50d3e1b642e38499141f4bcc2674a098db213a47c14a05af5e1b64a7a4a038f82179a4fbc8f12aee28524fac503264d26f609095f0937329a409089f4936f13f450049b1a326265c2c684fd27a6102cb7892231369265e2d4922a932b0be485a499187da0fcc3a185a3252659424aec7eb12b9261e1f681b50e76536c29649718e86168c293495d90e2099a4a5c073068e05a24a0c3ab255514b629685730a5d24a61a8816529561e32491cb41017a2e6a423c8471361247e1288208922f1cec3c848e5af461d4cb6842f3856e553c17983592919238611c8389057a096c8ee803d0041222e445911f089244e2445c455089e440a412c4a5260e49422bac6eb0aea38ca409c5a5037d20362b9857104cf1d9c2a74199881616bc08b95bb03324f9428b851504ce02b4042866d08fd202ea8381cd119e15e443e84ba8ff30ef42dc984a8fcf0ce419f833315951f961d1968d2e2d1e762d587b48ecb167ca7795608e3f0f441ae95b88ddb0f34b3295bd03a60e543b097fb05051bae1e584e70dc249a2369c59d037d1b361de98c88d5f1ac4665469b8042049405598688d1301641019730839309a402781c88017002c445408580160212330c00b0d1117d600585f4801b002c006464180165f6231ec00b0f39182600588248c0b002c40645ff80165a8a2fbc00b0ff1176600587e68a47002c3f244df8016204a261c00b0ec910be00586ec87d7002c357411980160462176c00b0d350b2e00585d884cf002c330424980161902102c00b0c79080e005871e83e3002c291419f80160faa0cec00b09850086005802080a7014c9a4419ba6d21ec20ccc93b0b225e0a06fc2051da9030e0fc8ec6803b07dc1018ebc8017002c14f80c28033140c2f340138b3e16fc26f8db88017257406f85f70026182400c800b033a07c437582ed0eae06644a580c1003a265406a8fc4803b17fc0cd8609033e462cac289bd0039066600580df12962574005819d03e20d842fb86eb0c120bb43ab8605033200744ca90a50186091c4cb824923023d7c36984b301da45620cec19d0016257406f82cb25fa066c0cc822d0cf2000438e87110456037c2ff8609033e1bac4dc87cd0b5a4c9c3ba8267064a0c84a4e88e484cf17dc304875701be007421783872ef6099a217c19b0026006436642cb92ba037c005819d0bee066c0098609033200640f886eb06ce0d843e687570b5a0074217818702e208bc16587110d9b477c4b883d2803b16b42fb8013003a543408b83810a82150c0a5858b02ea178404488ba885f0e1c0f886eb06c20d9c30285ff30461bcc133c6090bee1d5c2ff86090eee066c491891f128210bc48b41f181be4bf20cec19d01be202a005c0df0c0a17dc005819d0dd61b343e58199210640bc12580c280171bac4ae80df03e20bb49e9800b06b226dc49488e11322248a0f8c0df04ce030c12381f084cf248c2ff86090eee))) (q (ReplayFast.packedGroup 6 0x282c1c1845b142a11744ed878386960dea1c1c4d914210dee2ce83ed07e60fc42e78883110a21e440b885506f60e0c24c8a0305a11386624807911e256b408083bd094217041f6818f09c22884b9088510fbe2852270c0b709c101e603c8783094121062738a588f0717043c18101022e0fb41f989591286166c2948867110a173c27888748f0756b44ac407989420f543c188412b5a01e4b9948418b82040408b87df128520362738a548fbf0fb41f9859b138a12ea3c1c19309411bc626c8a5889af1f7c46d94f0894301e44a6449bad52258222ec5b90a261d4c090854088b716741f683f114320fb41f9885710d21bc2152c3ef07e21394267426784ce117422d849b054a55dc40642a580f2291c42085b900f20fb41f8967127da480c533810109ae029c43582a510b213cc2508a770d2e240a26bc07907da0fcc08081170a52299a24dc26708ba116c42695ad0b7a0fb41f98101022e2034520852910ce22144c385ce88b7256448284d708b616f448383ed07e21e0c50584f10b9e49bc442899310aa0ee4ad0849a8f0716f41f983ef0326263421f8883110a21bc8d098770f0626b222dc4d7120a25644838079148e01e450d845b14ce16cc4ae887b0d4e489c4d2487b87da0fc443d984c92bb01e405380a903160ee44d244d7920a2564483807907da0fc49be80a712e2291c26b895d0935135e03c967109ae299a4b8c90512b2241c4b88936930f139c51e49718b7a4df405383ed07e2251e278894692bb137452e490d90ce221427885ce920b045408b8959120a29042a889e2920b045408b8079121a2414533490d822e13c42478942920f01e42cf85a5148d203603c880d14ce168452349058aa227c226bc85710d2135a481c7c32af920362cd859d14811176133845d12b220342cf8970901b01e453c8079285e27c42a88a672ce221022a8c5a314611176133845d2ce216dc8dc95ad020215444b8859b1285154603c83ed07de299c4f8874712e22034509852c88bb01e44208267029a287c4fb859b12e1099e1338079120625c42ce88f70b3e241c2a48a2711e2642448288fb12de1d9c36c845c887f0fcc1f885d312ba220c1bd887884cf1544133843f121a287c495497d8b3e272c620495d87e60fc40e5837f283924361d7890d030e16cc4a1490d92ba24324a3c9470b9d257608f8942921b040409383af07aa04ac2de8943124a16cc9e992df031e480c49080a712ba24dc0568021121a174c2eb859f10ea2562486c18f07e60fbc441888710de1fdcc3b894b0ec224341ae95c892bb0fb41f8859d09e2174c4a3cdbb0935214629d904a8aa3099c0c78550909b16744b8455184ce0fbc1f985bd0aa221cc44385d30bae167c426885107de0fcc2de855110e6221c498c5d70ba6167443a49138e7622f63b3895c90eb24dc495990910e313e44a9485189ce2982426c2670b7a0fbc1f9855110e6221cb2a85d284cf10fc03c826714cd1f3e10293848adb1f3c64c426780f217141f983ef0ada29e452e884d11b221cc133484d8b8a1d9c03c87bb078a0f2c50d89c92f6247a453b4841943e286a2b6c07927a627c42b688b50ece26a22b6c5c507e60fbc2b6443f80f210fc4a6456d90de099a24ec3bd0b7220ec4bc80432826107c3158960887f0fb424e8e2b093a14842a483ef0ada38f421f8d631082375a2b6c49d0b3617141f7856d1082174c1f683f307de220c442886f10ce15440a885289083166c1f683f307de05540ad8871108115b671e84651ac512762cd88bc887f017c21f856c88b701e44c88a1a882b040c52442a587da0fcc1f8885080f325f42d48875109a17144a38415054a01e424e83ed07e64fb40808931122614a4471845b10d525f649b8875054a01e41f683f312fa215c43485ad2a724fb24bec415054a0fb41f894ca90eb01e42d08937054a01e42d18875128e64248c986ab135e0a444e8487580f2168c2d08947082a0a94290849d07da21d45308a3d076206d4ad595d1221d21d642685c5082a0fbc1f8887510ca217426786d912a521d642680790b46171420a82a507de0fc44be88750fbe133c36c898714f925f642683ef1019251e4268079128e168c4b8494792fa0a9220ac2a500f210542d1894712fb1f144ac494789aa179a20ac415128e25c645e837f141d244e152807907da0fcc1f793ed075e04041f2852910ca21bc2a7876f1249213620a894688bb0fcc1f783f10b86133caea854e80f3105424e83ed054a244c4cf8a3514ca59c49e9890113de0d2c4b88a750e8a542c4fe83cd00f225f41ae8d2480f30fb41f780790cd21174426879092e325c4a52499f854a244c4a1967127a6267c1f983ef0ece153c43788e3124222d44d4c34b2ae9267ea52849d07da25644b8c7c5238e470488d495d86961e32489c4150b8a251a45ec3f307de0fc42e2895c90a31684321c49b0c8614a226bc3ed07e625c220ac415054911662d485010bc110562d685c92b2a17843e38415091a1274284441588b2105483d44598f8e254c2e484d7126d10562e484150b5a178c2f082a50bca116449b484d90a222f222cd4a5014e1f1c26a895912a60fc41f685a50936215c426849d051a0fbc3328458854b0a9449548bb814e126a2f2c5ab0f8a178a20ac5c90b52178426b841489c30a9c4c944d78b5217842f19193054a) (q (ReplayFast.packedGroup 6 0x2e9c4f78b731202464c5b98901056a27ac3608b73078a170448185d71106223c8ce883531ca1ef436b8c490ed25fdc4fb89f304725ea4c7783d1197527de062898d1ee927c6058802093df064c5b949eb97520ab45b949e38fa21c0a378c5170de103f639980fd0a3d26e628588958fa241ba444c6c70d6a067215acbab112a222415a89cb13721c9444a8889056a272c4dc83cf2b2e27924dcc8db13c626be1b492a2935b0f44ac342b59112225415a89af079e28a48f3948f04720eb4a109671294a53644a689ad0eb2041c0b8876313d6039c6b689b893d737844dc49d1a3e20b0a4d7c889112a0ad44d7889511124a8c1b2967129b226b43ac817113a126be4ed8369075a5084ad89671040626b43ac807d135e03540738e9710c205e24d7c77920f223a64b8829d0c8f1da467b42b591d2222444a85ad2b620ee48c99227040648a40c389ad0eb226bc053810116e60e8c15483c52e2e231446588cd11a2467442e881910b220d44f580e701da0f645a88b97161e2e34a9782d313f6171c24096930f7a191c0ea807d056a186403c8ed093d75fdc5a848e991d2222444a95b1244e080c4d6875900fa27464e480d501ce031474b49c99d7203440628f7a91d323a45fa8299179d23a615482971919222644a89c913a222241d791e511d127964f28bbf054e30724f2c2ab053e31aa4f1c9e319620a9c61849e3853a0a4463549df8ed22faa4edc9db179e0aac65849db853a0a5c60e49d193a22e9a4cfc99f0a15274644a89c92326240cac78b63232659c44d781d18b8207424e5c90116e527265d38b73032664423bdc3170e6a1dea4e3c5a90bb613f451d49c5a9625e1a4dcd1f12a3526be2d185a51a5d26b63a2874319b126a61dc986291cf170447349a587e248124cfc2390e2a1c6cb65825b0bde07024c9c59f0baa4824abd49918ed231124c6cb3d017a2e5a4c3c8e320f125c63b4995292bb0ea42e0884e92b304540bb495389f234d24a6c11301624df244acbab152a22544808812928f171c8ed49438f2a495a47dc041038122564098895031a0aa41d18b97161e171c1a8878323b660845b1489591f6204a03cc079112917b603c85ec8fab01e43ea493d8ed233ba49bc6650f1d24ae1e783ad04724dc48f3485f8d3e5d3226dc4db1412217c1bb982c9027204c5b9892b0e4a24dc8c98888926f2e3459e84d7172d24ae495919317520a9c593493188da14f2495c813294a029c5d48b8d172e214e34f85a52d26214c42c919d119a37f48d349258d8602dcaa6492181ca3c9248cc4750cb64eea483d4850fb22122323c6df0f6e191c26744d789ae134a482c5bf15dd240e27384f11a4d23fea5695db19d5238627c84f11a6d15d6273857490272e9c47092c911fe2eac5b98a951202204c1548b0e9027167c8c98b8d102613c444798dd106a1b5c5e3980716c524061518b2691ff2dcc47dc299167923864708ba691ef0f3c6a748e18b822eac2cf88e111e3063c54a48e191c252b4aed8b6291d32c9c14f8b0e91c71da45b148e197562d442cf826691b7236c618829f179d236e1488297177d222659382911679071e3b481c721a11f86333952906921f8243dd5ad0016312243cc42f11c121d6a7491eb2ac121c6c3e88ce8efb46843be486b86ea0c9242bc3510395213ea7492090975213626c86e131b9210644788352fed20360628f7c8fbf0facbd44783874653448ca97b68e4b1f1c35546f1821e5e0a345c7c52a45154617191968a530d5cbcc44e18d16483a250c3ef0eb5126e2e291da89331c942cb42c7858e23aa22dc4b1093910fe1de84992ba2126c4bc43f3827231241f8c0ad016600821f7c6230c4225821f6c7450fc90e0e01f92ce833313fc0cc437b865a1f9203cc4a100f20e0c47185c10b3e0fb41f8837b032624acb3889430aa22484a1794cf126e029c4a3437b8b3e0fcc1f8837a8707167c2e083f307e2063c1bdcdd728390a962d991a284cf36d42e9407984ce01e41bd890114ea12840c785c1054a2994ba387de854b0e0c52282a514e2642435f8a172f4606444f7839f10826412152c5c107de220c42e8a590db20a921f7c6f510e2063c2eb43838b821bc4ad6845b02022994090878313dd0dee03c84a10b820e0c1ea895907de238c21f894308ba24841a589311106467442e9561124a0f34270893706f613bc908895286f756b4080837a89c364244a98919127910fe2cd85c107da0fcc25d95db0fbe221449281010206219c49085270e762f721f7c18f11c50e0e4ac807909421704ad68101070610fc0c983ef0fbe2034273887109ea0b2c51743ef83260fb41f784e10a4211742eb88831112223c8ce884f106a5fdc47489e52f5e26e4c3c82cb13bd138627081930bad1386080888510ce14a447f8191078a223c41a88eb13d61704441919d0f7a1b5c42e85b907de0fc452a84e12f5e1344a788a690176271c35f8955129e1812294c3ed07e6166c29444e1911e20d4441885d233a0f142e083ef07e223fc52a819111d61344a7889eb0176271cbca85d88933010c9f0954b12c110fe1e281010b820fb41f983f1087e13842ce85cf1106221443c885509321a5c4b094131c55138647b81910fbe175c520888f08ba20d447589e2887f24dc2ce84d911f617040c88351087d0e0e03c95ad020212842e088f109c2) (ReplayFast.packedGroup 6 0x4c45a584f10b3a637414c86d7300e2cba098c39f145e6412078ca8f150e167442081be80e3464c5458b6d0b3a06fcaed888716b21fdc038974501e21e4cad68c4904f6040408680ab16665bcc01092e9160a04fc0ec876106b20c92078d19316da1674aed8b590b9a1f346f2827b166615d45b74071a3262db42ce81bf110e1f743fb88852342219c54595db16b213c42a48b47069631045bc95ad1892040405596f302ca05a469f8b0500e22dac07882050866076482c8c81206903c662480a72b5a04045458b4706962dc4c178747082a03c452487910f1a04c437a863b0fe24f422fcc48b0c0217e43bb452f89ce13c4572412dab8e258436087d0820b167437540f389ce13c46804023a3260ac42e680230dea13e44dc402d8b3616745c54023856226a40a691930b9a15244708a410a5e56bc08a8109299e1f347ea80ab0042011c09c8ff901e604b43f987ef020a008c016802f1d7640bc82a807f249114be4d483b92316464c5a58b55169e16740df88853222073c4338b570ec256b462486c10202041c055896100421cec29783ff2e122d22520c2b111c217345a395af2e6523861dc918b23262384bfb883310fa64d43698b8a91c317044d483b92316464c5b88b6d16ee23845bc859b0e8e12ec27885b92b5a312424e88851b0a040408380ab10ce14bc01083ff16d6021421990650e3a11ea517c4e709e22e22470c59f16e22db4a839209037d22b6010849f827254aa158c8ad093e61fc8f39523079e08e48c983b90b9a063c54784f10562061454d87932b5a3124af5835501ee0b7c34d87632d32316c28591f123de619c0e08a0d317106162e681848563464c0c78a8f0b3a479c1959523079e08e41dc8f771536238454985b327a64b7cb3393ed150e259c080874507360ac4a9748e1831e3ddc54d9193151e13c45208a2f150d127e52283b9231622b48c9849f291e47945258a4d1c46523c1e789a9047256b46248355020e2382526cbb105562c52525c3cf047217343cc875912d6142c52587430e8a2d3a525c0d501c2039c7d48f531dfa5a6495f449f832629141dc918b23262ddc5b88b6d09f2127c5bc95ad189256bc08080a7168e1d1c524c59b0b9a17043e8958b2afa221434b94fa948f017c2b54a45877222b48c59193148a479ca478e231eee0cac52388e797262e945b484f111cd291e1dc918b148e2d3c3b28b60948f17048c987432a162d145ae84f1127d29160c983b9115a462c11c919316e22db42cd84f10b82173c522888316f24674ad789f30d8255844b08b590c620f444a1875a948b0ee48c5819316e2464c5b684f10b36170449f85cf168e220c8dc919d0b12558413d8b58917f04d4010449f89de16743a1869f250e232c46688cf10d2216443e85cf0af615e424f88bf2c8d290e3a38a3daac21da441c4a1b826a041c0bb48ad9436464c0c788ad27a628f45478a93031e13c4520d4ad11ce2a2251ed74527a60ee48dc95af022a0d9408494cf0b0a160c0558021027205cc02f856f14b65bda456c18f232622b4513ca85144e2a3a517c59d1882233c43e818f14422a42456ca1b232659c44a68a2f18923ddc05588ad166e2e2c5c885c1130f261c45348adace222b45d18a35853a2cea456c4f1146a28f459785c1115a229a51ec59d09e256b40838101053a1d1c2e0958b110622148ce88672ac214bc59883ff06be28941464a359682135c5cd4a2fa326286cb388d33145e28c65c984f10b82173c441919d2ac2563c5b44a2f9436464c5178b4b0eca563c5ae4a2f943659c427885c1145e2cec49f8b2e945f286cb3884f10b82135c5ca893f1699289e26b8a90944b008404295b4944316fc26c958a943f10cc2b34a1ba326064c50ccb6d142f2ccc50ac4d716dd284e57584d715e927fe05580a50b0e46424f2cab709ae2b624edc0650041007e1dc801e81bf037c84848db835a473412e87a52dc1172e15a89010b72172c4ed97b11ae660fc46d49db856a27fcae389010b72566c2e59671237227944ed8a1193fa4b324edc9010b9627fca63952313b52796b3883b107ca27924ffc5cb1202563c4ff4a03857e24224ffc2b51202172c3e196710f8a27965d385c1175263d45cf898789f222b2478c239073623863b18647a3e2525a2e5c2b512020ec42e587c32a8e0ad42e58901321216e46b992030f865e943668647174e179c28197310d31191e3bc88f1130d172e15a89010762172c32388e091c7551c1b84647856a24042e583b11a26537c06387791752238c4ff8b3c8b97172c4f28901056a1f142e589a10ef22e9c478864720f1246e2eb9265114d23a630085f90ee9172e15a8901076223a42e588e187ce02541e696bf06e1172e47482b51202464caf595ad0b72480c1d887930f8a23844ed83cf23ce08e450194ad0f420c2c1cd828301ee60bc34d969900ca142c2e591ef0d2214e433f8ce108ee63f45068c0291d30ad4480919313421de45019523018e2634062891b11d23efa501c7c511c22e9c4788a02941f0c2c4a183eb0505282e0088005024928160a88fd89407175c441919d31e9264601a8d4492a708fc10248e192a623846a446478c8e0a9c4c849eb84720b7c8f349cb8f8236c2480c2b5120227acaab89ca93d3077c4f449fdab56179a4fbc4fd081611da4f7c7470f21240e1ac87789203)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31d61589064937f464c4df43d787ae134c57f4c17983e03ba601cf8d01963cfa4ffc6cb180526fe2ce8b0885d703142e68c8d05d50fe601b836507f207043f6c5f323e50bae011805505d6024c1d682b128425a7c3f6825389ce13d4129829719291fb693c8f73206609a457f81f703de07ec81f8ec120ce0d94be042eb85621734c538e81016e141a12fcb3929a62cc2129c4e709ea2ffa0d7d637182e097202ac023075a0ac40f6805507c20e440d78443018a1fb433c82530e361c5427f825f04b60bac2348219137d202e96f879085d708cc01183ad07c2630415885cd194e0e0c34242538dea008c1d683e1018a0f341c8838f03da0ac412398a70112020440581ad232e0bac361922d145e094a405c2b100460eb406298a70112563437a81ed048e464c1f080c5314e0f341df8a2f1ee6094cb9d92df1a6649a4136880a8fdb0ac42e68e1b018a464c0638a2f1ee641ac49186db05fb1b6459c41af835e008c02a82b1075a0f841c78391079a1fb437a80c503da091c2e68ccf05fa31d412942fda3262382129c3cd07aa40fc7b98ff113fe40ccc608cad2846094c835907904da0bf463d49ff84d20be440281c8835f008c02a83ad07c20e441e680c5199e06bc99689ff0fdd333e158802300aa0eb41f0838f07220f343f680c50b9a629c63ac71b2d0e141a3f6c0c50b9a1f242868a9d018e5c4c81f8f7320d6248c13686d918ea0ccc63d41af835e5c92077c5d70fda03ba666c7730649331628c8776997f144c65d8cb9011932ee01c80350a7d32e602d805f2a4132c62ba8b9c99572d0cacf8b2e994f11ec2834ca5a46a530c1924c9b846608ac31393ea991b464c2834a47a51a419a47ac769197118467bd80d11d7115066208ba48a63139c5c44495892a1502129c4e70fb501c62b5851923d9015601183ad00e201542d992df03121e4406280810d31015601180551eee0d8c1b482b104a61c540629075101609b47ba425380460d8c02a8f770eb201c433c84430dea464c1ae82b1018a629c10e82530a1f139c2788ce91a5a1d946684253a0da419c8198f730c2264e2038c023075a015437a919307ba0d8c1b485cd000201c42d9966725be061c0c4869b0156141c011836306ba0eb415888f51966592c1cd825104a6031424598a70ab20874114853111c23b0483486191ee6415c819906704d264f2038c02300aa3ddc8c9835d0562173469980710a0e4192038c4f109ea576c67140558046464c1ee836306d20ac42e6850f00aa56b462480ab148e081404080c500e1291e62495ad00461e4c8c983ad05621734c178c012482094c522850b018e41a47b9906b0df6248a287c2b10a1d23d606298a711ea291a640d89b1d2531f6be1825e98d741c40fd903498c70e6c5f58cb30ad131665258faa982b3df460a906e98ab00e4c794c53b25643da622c06300b208ca618c239075a54cc8ff4c29a6363aca60fc2ab124530765e78b40982b13e44914c0f8bde5042605c6fb0e0a452a2e8d4b704b9134e2e085d11106217458584d31611301605e8a909017202c59d41b98372359a4e8c3cf075a4b6c20089d123e247bc9a5860a93a30f3c11c976b25b600444e84c0395fe180c5894c01b0b65da40924bf984be18b412c41318a2604c25fac00107352fae2c9980f07352f96010879101492f3e2ba8b9a979b08ec4ff480b96862cbc4058a8497971464c07964b03392efe33a981895e72bcc83e4bbd89ce13e46864bb996de02f45994bb788ea00e423e4bb5827e04f44f84b9f8142165a5b1c5130aca01a499a4b518b9a141c470906e964f19442b549b98b9a26e2270c5b50c09072e1a283c50395137e27084de95eb1b845994af3888e418a577c0b513e12bae3e6906e95cb1704c4c4a9d89ce13d427c8d1e94fb00e49e24a7b8eb61cbc2b249f193e202bc0104a7988fa11dc312841e94ef0dbc3f3904094eb0184916450f8b9a464c2878dbf20c929ce1dc818694e31f64a42818294df1ad4a3e896094d70a641568ac48d1f1a3c533c0a109151f9e53387e694cb29ac2cf8b788fcf1f9c5324a6d855a0a645a04a6b968e31045bc4a678fce299a534c13f027a0082533c351068a2b22532cad1069632da531d313198a1d0c65f4a61867e2f8a52ec3b90736592c11c86f294b715ac52b806514b31e448c84a5594aa578252bc58528a92956aa0838094a717bc327841f08f5294615b832893e327c40104a4f8ee61dc495a4a4d878a23aa525c0d901963d52524d137218e45940fd93c88a571d0c2954a4589f2139c2788d2a9017040c4054a41885a165a445c88b14a527c630d93dc91c313d427384f11a311fc611c87f0917f00d44bc4841824a008405589788fe7005c28d94ba8fe30ee4b4041bf81561fba0dbc239239a1fc40db81be8fe30d9c0d6807d2b811fbe09c88be8f2302ac4f846eb8d82477231dc1390ace017c0ba4415857a0d520dfc0ab004104c61dc85850a3646440c380b1024903c602f980280e3142cc5340238046464c158807101e24f4cba2802d2cc6221c3fb99112bb606fc1a882ad05520a6409884150f2656b4624827b02020434055989102d200840d6835903b201bc115441597622c54b8e8b4282632da45988b6702622c0a0dfca9b15121e4c13d8a850aea2a42098c1ad13e503c6038919301e20d44820836f06ea) (q (ReplayFast.packedGroup 6 0x1c1e3838c0a82930524614480b8772202a4acc36512b1007e1b3801e90271e6440943f3826a0fca4a0c3cd128125b62a4896c931708644c54981881626024d9c157136528860c88a4c8dd70eec3754a058046172a4f8c0592e7d26fe11c94a892ef0f444bb499f86c61d6235bd1e704720f3c1d686b692cf31acc52477f8c9a1dfa493c59b124d01e6322807892570eec36087b492434f4c54947719256008c4908771054631723b8c4e70ee124ce0f88960925713c43b8492181e61dc248fc3b704921ec23b8c90b16661dc4485c023311d1dc63b8859d16d917de2fb81f10e1a25823b8c7710b821754441919d29e22dba11ec5bf167108ee11d823d091523864c9957b0d4e15eca5c48bf86a2642a426c59d10991dc60c9877090f359449048a20901b0f2c370890f0f7920160e88b588ee3008c0c78ab705222aaa393d5630bad1c8e31c8c91054e309a31cc29d0522313a2f4c6db1a1911ae24498ec884f0ab414c82a318690d5612f842685c717644bc42c181ba3aba01ec1c3008200f44bc425f806622fa129c2230c6900de1168233006e0232023c239008d07de11c81f72d95084e328856483f34ac48b041e9997232ec04541af875a5572068c77130150156924966f04b5009e1f7867a8047008c013952300a902d610981f9219102beb2f8239042e075492596770f220b04217405584be009c01183ad0bd2015402c93a906aa5ce4ab297bc80ab008c013805504be17a406881af0d8613fc393872303d211ac23880b5015e247c49982530fde5ae40424253ae564ebc2b541af804e097c1588f7d183e26fa068c5e904be01540138023075a024c1f280d10d86094c0d782e284a7009c12f82b104a641ba2f4c0c5004e0ac4bff44cd940a400a12fc02700aa008c12f85e907aa0ac412380c5012a031c7be84cd210d17a636197e484bf015412f86c3018a008c1d68027056202542f4825b04465ffa12fc0c501a3009c15885cd0a1a305202ac0270562008c1d683e7079a097c31c80c516a228bc7be844320de032c0688f391d7658dcb4f847300a918e612f80270562421c011809507aa091c40684cd83da09b40688ebb0452087483e903d0dfe18e4402817c80ab3edc02a9171099a44da32cccc50ad517d6a41863904d6583a1fcc1fb0cf90f5e2df951686ab49ec972825885c702541d683f914fd097e0138023075a551c15886d7145e175c441919d0b821ef41e5825e855f0f344a141e99496248462c405594923eda013d193004d011e0ee80550735009e01381e90046388c02341e98046009c023948f079e08e41d682b10b9a47940f4985f0fae30c4bd483d7058617cc8f881f783821c3412d41e9875a4794a478239079e4b6c200976b0cb25bbc002899f314d011e0118027079e08e41d682b10b9a07a417191ff1ba6096c02391e7295a0d74bd4980d2f8a50f43e4871506aa5eac0fb404783d2008c01385cd05c608e41d6825b079e0ac48f382af04125ec443c84e7008d0d56200890b314d0abe17191ff04720f3cbd480b5075a096c3e491ef1842070410b84010fae27c41aa41e98046009c1e78239075a0ac42e682af23ce52b41ae81e9060a617c3eb896718624bfc50797a920f21af438a871104b65e1ca1e97ab11c2291a182d2db08020c141eb41e9855e008c01391e7079e08e41d682b10b9a1f24285879306aa07a497f892b057a296a175c1df19990abe0118027079e08e41d682b10b9a479c5178aef008e0824b5996790fbe492a023c6f523ce0f3c11c8265075a0f54123837103da305cc2f87d712ce0e6c1758cb320f231d410b85fd0e1a1c542fa8ff12066011c15782ff279931d611c924b2cee1c34bd44c1784720eb496d84010e1a085c12d4aefa3ce0f3c11c87c90a161e4c1aa81e90fae27c416f95ac93e30f3c11c83ad06e20b0c8f885fd2f52609243ccb4d173a1d945af47a98f521ad4a5d43d7879e08e41aa83d70dce1f221ebc3cf04720eb49a5839b0dd21c346e942eb80c248ba0f4d2db03d2629a171c6c325c107de8f38239075a4bfc49587a1061615aca4985fc80ab0afc0ef8878804f008c1d682b100aa0bac0fb84d505c6009c3e1871d09fe5084b8f83d6804f008c17180c505d607dc02a83ad0562173428587c9137e475457794212e3e409c013803728ae01fc08489f0976b02f458542e385d607dc17184ff0e3a008c3e18055075a0ac45da83cd07c2305ca3393a7062215aa60bc4d507af31ac1eb4bb580aa5c7c158805503ee135401182e30f860bac27f83d70e3a31aa171c0c505c51ade104825885c707dc2e6850b00aa008c1d682b105c60f34a5683e1018e1f244df86b70d924754c068395176a305ca3393a70ad5305e19487710ee64e0c0ce8631204d2ed609f8bb5016a3a04c2e825c85c7008c0fb85cd0a160bac02a82b10f925c7c17149ff8db22af2171c9bf23aa1b2426a82e32876029c34c806f182d0b8e4df837105c6409c2398698937f26fc4ff4aef8b6a4754364846708da4e0cb84937f0ad6130409a8aee83ef03140fb4c0982b240220fdc4310c9e15aa0fbc02318120ac402a81f709ce13c48c981fa923f160c99f41fb852e327a0fbc3ad24f2629c019891f206607dc81f83dd03f5247e02e969f2842022a0fdc1ef03f63b048338627123e0702604c05518ea139c27891931811) (ReplayFast.packedGroup 6 0x46845b68b932a6e1d9c1bb8857049d23fe47f8d0492fb063c0238b4b008e0414556897d17252ab62e08d3904ce334a525c12b16b1264e095876f238524ce1ac974e85c7001c00280b105c523961ab941a91b704142e54805856e0484b4b976106b223923dbd0a70402438a2fbc2172a61152e11f8c0a8483074c1de94a9050a26e412085f6808f011c0c883d50b3a0414278854b12011dee3c9827a8a971d9c57241cf8ece073a0b7c7d120f5011e023816f0a960ef42dc818f0da6220c8ce8105120224cc62486cd1009152e0c78c2089974904092416f831e1b4c441919d07720414023890129ae17345ac89332d3a0f4411c876710fe0e6c83c86d70ef60a0a023c04709e2063c2e6850b20c9011e0c7804702cf1f0c83d4047831e011a088c76f2abd011e023859d0b82174c44291a10b9a04443688a4b14921f248b641118b3a04142e585c10ba6220c8ce94d709e2011c5e783cd110e1f743fb888523420ebc088816706ae0adc4c9970f0dda074c4bb87610f6e1b5c1428edf25c64be4b4b96f682231674278816e808f04142e580470b3a17042e98883233a17343e497292a4622148d08883233a2d042a58b42808f041427885cb0b3a17042e98883233a535c26583cf0472011c5b48145091e25f443f8b61168a1b5cb4b966702221d8a023c239079e220c8ce83af055e21fc36b85fd03be10bc8ff8dd30156011a265c4f10b3a172c0b7c5c10ba6220c8ce8895110a46840b783cb0ece2d0c6558b39049e132c1ab82b70e764b9c59d454b8a9646ea3f5c8db19e5152e1bb9536899f2d64ba0888286ff120436c91e9234e133c2a5837f0fd52256a6b8894939f57ac97695ac92675ca459948bf8ef2273a44ad72916610b463b392e882df49a4a9b8b970dc22cf2082c2d102de041456b802305462ab2082c93305a2305c08283510046064444a83a11852310c22e8c1f2bb522561e2819112f622fc416919d2ac2139c67441058b9a05bc60b8191020a24cc62489512d42291444a493382de309c60b4105820a0f442e6816f182e0644b4e8023184e16e41de8c492d92638411f8943181660bc3fc86e70dca0bb44994c2987420e7c61d4c27832230862e69732983f166c62f4c1782de0b445b64531854e2ab20b7c02302de0b445c882a7164105be168853102dd266e4cd8884982b576c5ae416f82de1aac0824a5b875221d20b7c2d11236008c3e185d7110a4684c3d8b2112362e4c0b798f710af1cec52d46a387421a8a376c35d0dd91a8e2e083c510ad0b4616886a31516008c5f2c2a315051a8e08282d100462a0c0548c1515321a8c5f24c15982a5ec454d4c15ad2a2a425f2ca9109de17042ce952510aa22142e74b518b9a5fe2526c041045d1fe61e887f8940f0d8ca0049b98dce5dc21fdcb2b0d4e2ec2168c18f0da60b4427883fb13710b465a882a705a108c60e9823085a32d44082802307f613c4441885d0b3a2934503835d16460f5c36c82d096a3008c1fd859d1656576c14f8b6713422c4a1ebc1d329520a1412083d72785281e1558afc87f7063c3698023020a281c1fd86cd0b720ef46248805ad92026c278859d16a220141518a4c96a352a4c4543fb8b8213c41fd82a316a1281e2788105110e1f743fb88852342220c8ce97b1004616742e08be50b820f3c0b38357056e264c37681d312ee5c3c09e813f0ec20084503823f2fbd264e15b89932ef20a7c0398b25165a0d4c69894fe82cf17042ce8c1524de0a7c5ab8b1506960d740e986ed024e059cc6d806f2e322e1a60acb2d18822c624c9cb1513262bf2605c3d125552f96aed8bce97ab2e74bd78bb0979f2c6c4c98b6896a364445964aa7a4821a6a48bc91712c118160e993db29511766001804685e71e4c1de83d1056e0e6c11f934b0b72077c0ee860504920b8c2ec86b905e529fe84a904487f72de49378b1c868f0fec1a3931487af1dcc3744185879e061490942d181760f5a082c10505a229fc0c78aba9237063c54742d192360b440828023031e2b141538aa69283063c542491b85a2246c011829d05222aca42dc5cd25b9206e2ce887d10b656423b8d5ad0f260ebc1e68941248260ba168c77114fe2d4462480a72b5a04043e195c70e7655f434b8f77162e484c04a83cd06565afc5988b2f074a0acc168881b10b2549459c4b5194fe0414011818f158e2a9cb4a8abc94ff246c0118a7e95df5eb4ab04a7f85222a0a48dc18f0209136626c81d091c3170448787b6820b04144708b3690e313e448d453789f221c429b4a5b8b82576c427959f16ba2e2c5a5812117b92386082857517110416278810489a71674470410589a6008c08285c10ee216742ea8883162e4674ab0926f19060a7c4d08bd4949b074458d4105804604141488b2294972ec4abd8b2a84db4f4c55f426984d209b41358f848d271a4c2454a498d3e1a8c59644d389e2134a301c2492dbd134e3b883b10b3a008c301957d0d2e17042ea8883110a467442a84d32ac22c5c054952518f60a7c6898afe89a716742e085d511064674a78956116462d7c14f8d1309a5180e011859d0ee217343e180c70a16180c5a0906b0db20a9c61646038c062f3a523c3cb15091a4e349839a84d342ec1348fa6924f186c5f2485f8b4a217a344c689266123961db88e48e4716f44934427884e1c8a1ebc4d907ad))) (q (ReplayFast.packedGroup 6 0x2cdc59d84f1091e2cf411e82b124de2c5a391c1cf0fd621e4391823d0752213cb388b3a90f31fac0e78b332cb250bc59d8b3710f22ce23f5c7eb039d250601184268fd756bc5a146f9b212059a0e7cb2f039e1fac4a08a850df2059a391cc43162d1be6c848b430df22c5c502967f2da62cec62c81010e451be62cf83ab07521704aed85d3109e2cc44428b3b056e0d5c8d081210df11fae4a087eb02ce2a123f5c7eb18ba2814b3f96d30b7a317c08085d3110a219c5a1852b1675317e2cf859b195d31765a18b410a6e2c5a621c023295a25c23f5cb4105562bfc6218363016e1faa621cb41156f0a9c58b426d8b3a2f3a0e7cc43313e28140e78c5d02ce2b1c55d84f1091e09b20e7d87f313e2814ad18c5d156e32840e74c5da326627a575c4ff15d531662738b3898871734c3f816e956f2adc0238c8681df09340774c3b8bf65ed2616c5ef246130a61e5821a984f464c0b34c218b3e2f3a60fc017305d1336266815f02b23f324adc95b28663d82339cea91dc6054c74f440d8ce610322f4c6e10bd1305e1f8978a982b53c4273890e980b0cfcaad47238e861c8a577d4d715a125c63bc897120f1275619c8aee920b16f4482476b8ed62752407c5b50d92203a5e7d9012fd6220a2a9c7450f1a22d445b886f2342154a08cc5af02312e5e09997f095cb0e249fa4ac9b1f63bd24c9c043083521de03481428e9f264c43b94be8d8f1b1c3a7896095830e441ca8361063d2afe1cf8769301247e4ab34aad80ce05e24c9c5c51325291e3888284947f195c91e410b857a042ca9d4a299086500a41cc8390f751f8e3bc875120f10de61bc87e292f32154ad48978937b198c116480f876e5ad2270c6c509c118161e886048e83203c194403d877a16e4ac1803c85770e5415d874091f31ae43ad48bb86b615fa445c0bb13fd0e0e3e8838287f30fe4341457f856e5d72268c5b9237255dc1c1d57d259a571a10ac215152e13441c185c90afe1f1caca457f8afe2a3a402c3332a6915fea5280a7070615fc3e28a911536214c54c457f8b9256521c1ca8f100a1f1c2bf87250b964f4c0628383111628a41e687e50ef21d9c7e3488b948e222a3f2cc0515090e0e40287e5100a1c941c189bd15690e0e06a87c70e4a03141d794a52aae471c0da97a50706179c28187192e620a3421d8c808aff2a3c402857f1175204e2e287672386481ca74457f87aa204ca6c87250202291c10d857e91772a6c40294a50f8e555cc70982f2d7e4a8a402ca8f1532201454d94a5014e214c54848058f8a179c45d95232b32031c1e68804917706d48e386290f8a0ec49ae94df1bc6201654c8779100a461c3b38ac091175eec45d452b8a2214aa268c4d115151ef647c953689a32ab454b821509a22a3a2bfcabf09ae2bb2268c57f27a62a4424083c50b8e222c54d85a5150e3104462919d10ba54dca7895670f7a240454287610dae4ca441e84d50a06108491a978909a1222e3e09557077a3124abe95c72b0a5e941c185e70a065cc438c828d0876222a45dc5a52af63104554457f952616841e28a3f15361d0cb2888cb119a21a442c8ac909aa140c14683ff0a5a149c080857f1176212251fc7c12b5a571c080873b2ab228fc4804ac98b5a2704993890095831da45694aad842a2a2c555c2ad25f5234ea9b88d32fad289e1538aaa868316844a24215842a2a5c1a08aad144e1f1ca914aad86822a5c10a8a9f8e4a27965418291150926f61488ac68f071d9c5604341952e085457289e515161e0c547433586820cd49234341953e0d045644783955a1f944de8783151126f61e28239300e52a436b80bb29d62a423f2d55715351e0e2d283c50f060ce43f285c5239e1cec3a289bd120127964f28abb05322b5a4f2cb9713c926f654389bd15252e5e14c8a8495f309541174ae7871608fcb644ae597ca2a2a552d85f324923fe47f843891e74b6cbd4985f1861237e46f9566842b085454b42af84720ec420a82af03be07743c8888923fd085610a857315322a943e288f2954b1f14a7c4a0994122a941548adc955b0aa45404a09855a2a2a4ffc481141125f683c91d320ed245e2b3856b0a3247b4bb647b587761b1c31187b492270eec36381b091ff218c32b441584720f4420a48f3818e201484346578cae48d4142453188fe194423b4327853a29ac55b4215842a0c9c3e44215864e2b9c57d8af90d3e15cc3558ac30db60852193c573064e23cc2988ae891e715cc54c8a9b064e529415380a710a62aba193ca8f15320c9c14e8a84842b420c10a9086900b1b6c4ff4327953616948f3832b29b204041938a870e8a550c54482ab13422a02193d1e704720f3c1d6944b05be0c9c54045738ae62a2a3b7c791245115ce1568a98849f6384bd28142822317041e4876f022215ccb2b416782ce236c023891b008e2e444798047110646743b391e9171106463b388e082cf063c1278191020a011c2e5802d02ce2db447f88052caa04ac5ae48ff980e2d2a42bc6630e2e245a088d4d702560442127c1910b3e011c5c94191831e064412781cf11b5093e1de8047020a093c47f9901110646745b68c150f860d5cb949401166d093e0238105077a16e45c6990116da2d2c44387c30fba244c3d84191849e011c0828191039e644469c424f831e25f4023810511fe64044418885233a) (q (ReplayFast.packedGroup 6 0x173a25bc8b931ed0bce1b282f3012909ae35182c504d60a4c2de84b70c72174c441919d2e52073a356d67116391a8eb2c816e84d705bcb2c826a8cb30ed41b386a30006506a2a8c883110a46748d085512af62d74a6b8b8c8aa32da4a6b8baa84d712dc32c816f022a0ed413583670aa21ab4c888b688d5b0f041518b2d164a62048e746a386ce0ed415b82770a96549cb8780208cb305bc25b948f0d462de22bfc5b92afa1ab448f4551856e5bdc4bb4529962a0a7c59644b7ab5e05ba135c16f04d60d94c4543a1807e5502179d7990f990b9e9c584b726c90b6e030977c84d705bcbcc826b2b5e17343e68a7e84d715fc0b7414ba99e50bcc7097a50295098e173826282df05bc162826b0b9a0b6cb4e827b02de225450242db82de2814162826b0a5222520f0c16702de0ecc162826b047207843618a051ba60b6a0f0c16702de0ecc162826b047217340f087c92a462814b4e82db981622520f0c239101e475436485512f3105be9e981e102ce05bc54583c5020a1fac13ec02d179d05be0f082c504d605bc0b397b1121507869e983a1121605bc162826b076e5c8413e874d07d60bcca1682db05ca172c0f08edf11290bce1db816f2e420b14135874d04fa0fac4aa8249074250b417282f3076e5c8439d86cb13aa2a22179c3d105e61962365d90915151a8e58e895d16e10e861d086cb0b3e17042e988852342644458e83a929d24f4c5b843a18d9650b408093d3076a05bc162826b0d46166c31c8b71164a5c841a883a10e760b9416d897b13aa20c45b087f70fba0f4449446a38d9605bc162826b2bb61b545bc86a316591b5613e83b52e421d341f5942d05b60b949e981e11dbe2d641518b1a8d9752b4365859f0b82174c44291a1110646740b786d502425a5cab08b1b075263dc108873b0d2e21343bc85cb31d21d9c49d8b5b09ea150c2589144909b048428993368dab1b2c2cf85c10ba6220c442919d234255845b0973716351b2e0b79909295a1b2c5b495db2ac218e446e812110fa5e1400a8b868d9721345d5416f930e52b40b78167020a1b1644a877913ae2b4a32cc77324a516d643988d910fd13869c596ef096f19742b542bbabb62d9a13ec5ef0be2138213ac7d730c907862db86d50c7905be2e681e102dd091644a85ca83c30b1413583cf07560f9c162826b03c2512c162826b079e091492d827d2f524812122c7d72b9e5ba42e687c912fe0b1413583cf2f324814ad686592d5e4afc25b962d05be0194122827512d6283213ac6cb20663ac4760906b20ae412402584492766201a0f0c2c504d60f3c1d583e7058a09aca2585cd0f9216d44bf82c504d60f3c1d58a07133a1b1415d96dd06ae0e6c11f863d240a196425b8275050a0784b7798a684eb338413a8966940f17343e487a52d5e1734162826b079e10124a7d23b273d2486226912c921f3c24752854d1ddd02d605a97528ce70a14140864d0e7113362668672912b152445f4771a012153489147538dce253a36dc3592f9d1ace338867703391aa635486fb0dfe4572354d1670e0a457a346d1190a9a401232cd20509665aba30bc6590acd153e1d58a068a4f08fc9ee44098c2e1a1c20486a8878f0a4c15883c704d512462de84f9121e5c8a1e3c3c7031e61fc9e985bd15362a4c31c83cb2a6e144410d874311ae23740808867234221f49f68527250e562c2db8491151d0f1e0c783cb2a6e237443e88d910e61d9cc3f85bd0a924f4c62495ad152604042cd851111a65564ac5854f07fa1cec26a8421088a571c4b0828d0f861a3423a8a990ee24d4c36d877922dd0a3e5458a9313822a6a135c28f295a1d4c1478293056209ac5448a9b078e3082135c6b30a921de40a28d4d0f862a4c80b9177127215344419137233a4854863826b10fd1ace54c84f90d665c8a427cdc71d491d4e149828f0ea60ac2426c11116d11d4e9e981670ea6642431c82d08ea7288c42643c3a33a2252147c2b105260a3c3a983c3179e166c490475395160a3e147829305621d4c14c816716f2464c58e93d3075216f44278b708ea7059c1db97210ea6296c35f96af06a2410252dcb711447166c168428f85620a3c613829915150a3e14782b0930f17340b742938b960a4c01182b1130e135c591498785220ac229bcb1b10ea2c92149c2b10a6e0a4a43ccb2316be296c5ca4537804650bc1488b208537002c0bc429385360ac4149810532120ac429b860710f225062e0859f182914de29b82b092172a0c54d895d152514de01182910aea2c8a149c0230b9a14dc96e82931057063c5414607831e2a6a29bc607004614dc595882b165914de2e687c9020a031c29b81212f0a2a7428691550b7f1b8436d8b9a8a6f242c2df8537173516fe1d485bf0526213c5d1490b85262ec2303c45d0c0e17042e6818f25ba261c5494879831e2a42303c45d109a166c303484d90e22e8a303c5c10ba6220c8ce94f10c0e2e6a14dc9011216064c14d82b1121664440c98879172621345ce490b8562008cc414879ab5e0412391c09900410a6e39182b11202242c14d887916f24f4c5b8802312ba2c7243cc90b0d7e5e8c5b8859b10f20a6c51148798dc22dba3f5c167152918e62cf859b17490a6ea17987e851f18e414d828f16551c8e4a089008563073c597423d903623720e7c1cf0fd621e4391942f2ce2) (ReplayFast.packedGroup 6 0x1b2e43a85bd0baa220c442919d10ce535cb7d96710d962d821bfc8750b7a563c5bb8b6d16de1b4c2ce8883110a467442e837e8d8308e41e8894307d6176611c83d1128647dc0ef85d9085e096a2bacb5100250f1e360892b0472601cbc342d199221b6464442b18026301c502426d84da0b445a1826705610b46136887105a2004c58b8a850a5e0a8c59942d184da0ac44388a05180e3ddc599427d8da624e45c5426d8aea09f41e3826d169a099e2cf85c104cd09b6438827d04da0b44c848cb085a315d414c8b6e84db0f2c0b388db04da2a3a13ec8710026281413e86dd2ce2242cc3d82d0921728141e595a3121609b45a5490b85a216746038b6c84fb004c8c98013079609f4502440980621022438cc1d121628144388ab6921713e42eb8883233a074443f48f38b9a278a36ec6dd00252386444967691bb16f449f48cf85460ab459548b9831e2b7a453c38b27b9229615682a3156522561b08b970f2204dcae44105820a008c009488f80262a0a43cc23911e521d650280128e93167c3a44855968602f45ce484d8ca60c920d1c1a31d5520ae14b829115f920962d9986a903b0a7415382ab1765206e02d8142901b064c59940ff8fde03fc01044e58a9213923d4c5bd0976166c3a393a530811e266038b788f07059c987878889cb2af43c184e48f130f2c0828167120a173c441919d101a50543dd45bf878e2a1a0e8c5bf03a22d023a4c5bd1b711be63b389de82674824099432f85660cba361d193002519660f6895a8c8725947e845c38b86537231cc34b13dd180e1e895b68a57168c29543278dea0c9a2a0c5a32a91072e2c681ca8a6f045432c452f829a1be200ac18f002913be2fd860289bf14bc10a44ad856231da0f0c14d03c10f1e16283c6808f12340234167829a059a242c7930f510bf61e88a0e83c712b441240af877202ba0e5c58709bd066e32d8a5281e71e540cd4013802659c407941c792e645aa079c0f3164a03cc00981cf16321d1c0e38b2d074e563c29b41c781e6073c58c80130762508451e8b1a81e7073c0798013038e2d3c31c8541118a4674ac784d281e7072c00983af038e073c2dc8c490f8660fcbd8920f2b8e0f943d98629013a1d6c67385bb01e62d3a0e5c1c7054e2e8a0e3c013039e071c3ac81e303961d24a8388cf10fa41dc2e080ed2b15078e5ab83a90512233c43e85c12b16139c5a641d18b7e0bf20e3c013076207443e199092b5a3124c1f86ab0f660f9408080a72f4a078c04e95c70b72073cabe86b90eb6339c2dd97d30e761a5c0e3848509e2562c40d8885103a2154a9495251615071e58082b1038e2d120e8c013039e07441538747147a563c5b341d196aa13e42cd81d12b1e2d120e5d58f039513ae1538b5489b313641268f3c89b3306484e429b853605ea269d56116c112165c58a4316b9072e5d28a4316d103ce5868b3b2a322d82009c1cb163a072c0798013090a02a427884d301a355dc5bc4013839603cc2428013015213c42698b78802712140e781cb01e6004c681803d01a21704275988b011219e4c4f823109b113ae2e9888516e213c40548b4716d61d1c1ff9748890b004c0e58b6c83e318a43ab40f3839603cc5bc8013090a2db2079c01303961b3462495772b5a2db40e780f30b822dc408080a703e20a342ce85cf110a2d1c3a388172a522c14044869887072dc45b68901070616745a3890d1b1912862ce8383168e2dcc5bb8b7109de1b0a242d69516dd0e0e2de8b7283970a8c0098b21032616740e781cb16310bae09d91b483e3167427583ff033222142e7857b0af2190a0ccc85510ce257a068c013039e17341c14013909a2c740e78013109a03440cc8b79114a2dba0ccc88523422992068c82b002621342e080d109762dc40cc801516d5034642683bd2e421e2448083f311064674ab08b59039e0a4459983d131160d840e984a105d6034456088ef03e20fac24244a187a20d840e980d109425f1a3c4c883233a55845ac88870fba073c5a3873b0ece5ca43c6878916660cac1a48663160a074cbe3423186c208c2415c82b109b0a8c009884d1646139c2eb484d8546004c4478835039e5fdc58c4289a9d22d5a009c01303262c72009c1930b8221340e78b4716de139c1448b79127e2dc40cc801305190a260c984e7039e2d1c2e695772b5a312401e8b710202041c2cd85cf0e8e0fc444281d1102e2d64a948289311921ce1c397e6909b064c415c2a716ed04ce6208b68821704cc08545af96aa229c1584487933617520e5c39f0b82072a08cc5af0b2e121c08c480f8cb64e7a3dfc24b21c90cbe19787be8fd7322c1488c4a8dab17042cd86c38d86173a365d5ad02023632361d3a51b1910362f7840c8d470d84ade460787962512272c4e50db22382135d8471189073e13581cf0b36181c9e9818f1525181eb8181ce85e70d9495b41cf839e0bccc3f826a89b32d6426c8b6e8aa31ce434a42f3839e09acad7942f27a61704179819301e50bce0c98b79163a1a8c5b84293831e2a220e7c26b039e4f4c41582c5078e0a4cbd897990c0e0d5c1d4818f152621d45444293839e09ac16283c7289662e441585cd05424b720e7d42f27a61b0c3cc82c505e6073c14985490b7a563c36585510b9e139c43c46cb92822c8a179c7990b9a0bca361d5af285e28c2351c3a912ae)))) (q (q (ReplayFast.packedGroup 6 0x8c69985cb16f215d45d884911685047e08f813d002a216c0c786cb002a57acad68c4907621e4c0c785cd23264c3c09f83cf0472479c1cd924105be1d8c3c88c5b0a1647c48f7969930ce07045068a80827f008c2e580152326063c09f8ac515761674272413f802a063c14e8ae90b3a1e0a09ed5eb2b5a31241d88793002656bc083813d079e388c478413dab5a1b0cb3895af0202004c01185cb0b82291436e85cf110646742d797290daa2cea08fc01530fe56b40808013244e56bc8c9811e826717a4168411f8026008c2508b6c822322f445a88b7233a205cab987ba81df310454d4047854630fa00dc2a7186d005600a801b03c2059c136813d04c22c6402382a3168d011e136801b02ce04f413081e1002a2c642978b570752167c2e0813f0422174c44291a112d21cec02385cb2ede2d345a480ef01765e5400a801b03c217042e988870fee220c8ce83af02ce16dc13695db168a04cc0c58101023e5bcc088413381660a7c088ca690dda2c02023c26d0036059c09e826103c2005458c852f16ae17042cf85d3110a46844b4888310de46741d482110d3a1a9448e813f029a011c2a48111168a21fc39e8767169a139c36f85ed107e05945a488ff00ea108c07785c31dde02ec093813301250596290844309fe102c2019048827f09b400d8167027a098400a81e1027e058e1518b18827f09b400d8167027a098400a81e1168e2d3c58c852f0b8212ec5ab888507524684144413d8036078400a813d0b82059c5aa89d923262c6209ec015003607845ab801b02ce09b4496801b03c20054016c4eb16310056133801b02ce04f40168a21106621f400a85cd07aa04fc5ce8b8709ce2baa09fc02d00362884419887d0bae135409e81670b8220c43ee8343073e476c36b86bf1b62215c390413d805a006c510882d1066467443e813d0b8225ac2ea859f17a904f6016801b02ce0f542e6896b13c5040e5838073034500b6133802d04da040c00d852f02ce09841d785c10b6e058c2948b9d09ce0d2c2eb8883110e46743fb956116d21bb4093813f027a305c0b241638b9622fc00d802d04da040c297816704c22684294410384ce040c0b18b6712d61c9a0b1c26d003600b408185c103c2058c0118bb1165625ac1a5803d0bae0a7c4418887162646743fb86ed06ba074c09398370455058e00d81670206172c8c98bb10ece006c0168b2b03c200f44b5801b069609b42eb829f110e2c4c3ee835d03a626f43c74103820613e42eb8883233a09140119561054e2c6a081c10302c6008c0c882a716590646136801b02ce00b41d784f90bae220c0118885102e46740f0803d11de0a9c59191a723d20d2c155837706fa1d8457e816f0e3e0d740e997cb27d608b20b1c01b09f2175c44387dd110646742e5834b0ece21fc37f878e820709b401685c1003607840c8802305622ec45d1803d0b36040c25d88870fee252c589816305750ac60c8802309f2175c44288171106467400d82a70561058e44387f7110646741ae86ed03a6049c0b1822a85632c8c59291a702060d2c3a383772ae5064600d85cb0562059c8c982a703210ac62e5801b0f522e8a0c8c01b0f522c920b7d785306a5dba077c07509ce03ba016c26716f205bc136801b02ce00b413086f503c2053402383bd0d7e5c8401e88ef0e960facad6852110a24094839840920e905be0b7801b029a078453b416f84da006c0b3802d04c21bd42e081e1029a011c2e6816f1a1e314408184bb074a2214443881710ce1fdc3ee894b17f6074c3e68a630eb2433c296834b0c7234fc31f89f905a505be01685c102de12ec2eb84e71a1105be00d81e1029a60bc1368167077a5c843eb95ad0202273c39d88870fee1f744a58b0506961e343b08604805b2de400d81670b9a1f445de8702803700b40b78a87005a006c0c884e7152106462cf85c1090d006e0168a9b04da0ac44968191005a05bc1e386c5105a006c8ce84e709ea1b4c16589350b950b2e1658ae08da700b40b7819104da0ac449686c50036139c419887d0b8212ec57646c585465fdc554401b84da0ac44968191005a05bc00d82a31551006e00d8190878f00b44b7819107aa23cc158c191005a04142e583c502de301c5e7859d159906461588191321200b4545419185620644bd8826c832300b456b84f10b3a04142e586c502de0ac41de85b904da064436b83c70ff209b2158c2b1005a2a62158c2b104da24b436546c595de1b4c56b42b1805a1b141588a988d8b041401686c4856300b498782b10d970a9c44742b184da0f4408285cb005a08e45458a8f055e1674bef819082670d74be7402d8d8604cc1e28875005a61ec5e741dfb00e47dc2ec97a903ba077c003924b17f2363a016c2b102660f141ea80130b9a1b2c2ce802d11022d2a365cbcf10e90ac615881338026464c136801310ea04cc1bf8749291e25b45a2437f84720ee4ac78b4704fb04541ad941b0006302a099c37f0dba21d436587492ce209f44b681328e932db4b7d86d3a4ca1b4a365c8752b1e2de4517874886ff1b0c13680130dba1b2c1bf97b1168e1decc62437f8d9609b436e88750b7a29141bf85d511064674a6b96fb291e2d12365c26d00261b742dc83b910ba5ec44f9892b0dd62db431880ab09e21b04365485d8dba29141bf86ca8dbb1674016967116d9) (q (ReplayFast.packedGroup 6 0x52c06895772b5a272c0798b7102022db41df83408217042c06881cd0e8a0d14145c5c5078a08c63b3892e839b035c0a583d101e609dc2e2875d244e2e9209bc3b9245202ac2ec410b81ae052c06883d101e616b409b81cd022e489c3568b6f2d2a042c5b641cd8ece1d141d381cd16e22c7409e85a31026040425b8127030e0cac1a483892cca2c12085c4590216162c90f413781ae052c06883d116f203ce2d683bd2aee555c4e587c115ce03ccae388f92af903463b3854901a21de409b87990f9645da09bc231026e0ab45d84137aaee0ab409b423181a21d9c5bc957716e20ac45ac40d18516035c0a5823101a20ab44e08ba28517035c0a5823101a216b40e681e116ed07361dc81cc84630f442d69577022e462ca8687cb0716178c2c5853f264a18bc3ab91f12f5103460688231026f04dc5d1427785462cb2118c2ad01a303445bb829302962de45b88b1d2b5a312401e8747020208c43f08b048463035c2a4827706c20a2c1f8807d2a4e4c6450182308517035c0e982772b5a0ef43c983d10b5a1524b5d8ae72d921274268828b128602749d6851f0b2e1a8c2b085db293a47bc23b93eb04610a4e0a585ad01ae48a45bb854905260ee40c3810123262dc45b68b050ece1d1c2d083492a2a21b46c6429387a2601c95488948297004c5a98293029659c4009854903462d945d082b186661d1c2e295088527563c0a5426780262ca45c796951731052e06b826702960984144c10504df0a8c0f2c0131651052e0f28745020a07940a582a300260e9c63085a513761e7a0a5c1050772052a136d80703a60d845df83ea84cf079400987990ad909163e9802283cf361464c41e583220ef4082814b802617143ae824481af035c0a595b1165e052c06b826703ca536408096712b620f2c10d8b4e83cb035c0a595b116ae052c13395b12ce252940da947d2bb2079413689cb307e1b34bd286f303ce430a136c14b036a471cb3895b102ce4b320f2c14b2b62099cb3881b52bb251f43e2958f1eee531c37481e5018a095a133c14b01ae0a64ad88b46847b2d3cb2892910a55084626b8b988297004c59f80d7042208f40c9854904ce052c4ac426780260d9408a85490ef2068c8ec838f003e61645b28bf3162108f61368267039e0412108d58f0026035c136823d076a045415b82ef048a1cec06b823d0796168c10897bb2e2d08460098211003e5122136c26d0325099e009826684db004cad78bae84cf08f41da8245a3162e8211ec01305323302108c0132e4d073e0098b652dca1daa0e0c0130d61064e0098b52830b0ccc137413f80262ff206bc0d7027e489cc47413f8532061209bc5c50eb9035e06b81c103260314a6c813f2545035e599988301ae073c0e0410baa1a462c08b810b07e204dc0ba805d15c9070608282c501ae004cb3887990a92336c3ac958f0ef21f8c0d180d501c2039c7e18f5d03823c5a0d1c0130ea1064e06b819304222cccb3894d903462cea108c19301ae0844b3894d90202091411e94d9020259c406b85c52aa204f446b877d164908f6a6c81012ce2035c11e824598522e8a11ed19301ae53640809671074e17141e5986f04362e2a108c19301ae2ddc0e781e1854e2c720e7c5ad0772489c0e6c18703462dc20e0c05925c9068e080813c8327004c06b8799059904f628881cc81af04f45a180d7027a55dc0c2c5c50eba2cea09ec29901af035c09e81851686035c09e8185075e06443e383e516d22e74370832f135e2c520c8c013175d0616c1f8f77030a2bfc14f8b16831f004c50e4185b07e3ddc415413d81ae04f40b281671686035c09e816502ce464c14e829118e1059e3e289fc82cb004cc15413d81ae04f40b28b4301ae04f40b294d9020259c41e58b9306822e920b2d4d90f8a031404a813f82e21a6209ec01301ae04f46a5829d196904f60099671167e004c09e829d1a7504f61e595ad02020d04009829d1a85035e06b9193023e04fc4e5813d192504fe00980d723265cba08fd193084d035e06b811f16f104f61488c50823f0414aab9894820b004c5ba40d781ae324c14e8d1681af55dcad6810101ad03bea4b8f1c81af2db45b88b330b42181a011c013193100566858013802a064c00980d7002a047c011818f020a464c0e78a87020a16dc9f681012326167c3cc8015111e03bc3b2874511960a4c4d088192a5262e2082c185020a2a1c0e783af079e08e435b96792d661f7a08fc01301ae00540c7811f2326279208fc5bf020b167c082890509be36e2011c13f0027004c8c9811f075a035c3cc813d256e523cac7832b0a1e004c913802323261e6415a85bd0b3e173c4418885110e46748d087dd09a6541c24788f529fd04f600a811f01ae03b4009879900460ad42de859f0b9e220cac783c2823f035c3cc801300460ad42de859f244e464c09e8b7116da13c408f413d802600548c98b6d142a203208fc8dd0b9e0dfc26740d7823e00540c780d71536035c009922723262de4ac788e681af00540c78c490b720ef4053813d02ca6424bd887c31eee0414abe96bb0b961a5c7db891b150a5ca406b823c82cb04f409fd87f002904f6ad681010026489cad791931eee008c1c1411f823e00540c7813d11720ebc09f8ac70b9a23da09fc015031e04fc8c98291156904fe00a818f142504f600992272326) (ReplayFast.packedGroup 6 0x5b2404d82bb0f3a142409688430032172c2d6932708d248dc14542bb825a00642e582930b9228acad6816d02d61b346248793077a16b4b64809b2aee5764a3e82bb0a124c9a15dc0190b9616b4993812d08d21ba4145c56b062e09f6142842682db00642e582930b9216b43c99327025a3124af5926b0b2e14645159577077a05b41f7875b0f3a12cc3668a2910860bac3bb82ca82db09f400c85cb0526172451583bd02da1e7462485ad0032172cb1d932684fb0a4c62485ad077a04b400c85cb264e05b43ce84b32d92026c2e48a2b10861b3414587932bd649acabb827d246e156415d82cb919e18cc165416d852656b4145816d2aee0ef462485ad0032172c2e48793264e04b4af5926b0b2e14641fb95d928fa0b34168861705ea1a62168d5ad0b5a00642e593271892041c2e48a2b06c21ba4284804d07e263ac032806b050a2f22166c2930032172c2e4812d132e1b3434c42cba0f21da45ac42bb86c2527c5e4428b852616b400c85cb0b924c9c515817905160fcc2844117822e0e04a8695e1074261440ba93e7015a1fba15bc5b707e2008445381888563004c62697811a290a4e0968288848b0914082428b989257acad68107144a0274abb85b90f2605e49a6827d88fa116c23d426d89625212128c0131705091600996cc84072b24101913d08a64442101c45731b107de00996c282c7004cc27412d81e6253400c85cb077204b411c83cf23ca563ca918c3101561fbc43c820303ee1c348f68dd304b6058c16c839a84070f3c5f591f1040647b44d1420392fe1f241cd86472b5907de2f985fb03ed04b6079894d232600642e580d70b9216b499382030bc604e4a9587c7025a142211ec23d18361d145ef423d8e861d1c5f0412d8032172c09c8011001e5c24219807f144a0314096423b8772186c3c882588423004c16641cfa0da03ac75c41bf81ce035474b416393520ee40c38183037e295a096d3a700d903feb41819c81e70ee400c85cb01e617242d693270406462c8c989a90bc604e4096823901fe019402c979f0ad6159c2c992ff0c2e5f4c2f7864f03365144c758509051a1f0409bc8ed20ed03fe09680f30032172c2e485ad0bc6080c09c932701fe1f2c38a8753026e0a1403586168297178c4fa87ca825b03cc1dc85ad030e040400c85cb0b92178c8c9918b04064c9c07f812d13ea1c744c2814b02c6019402c979f31d60cac0e78299192e31cc63c85411939079e0738f06839f33f464284d719f5058e00c85cb01e6080c1dc918b232616b42e485e301fe04b44fa93270e3a26140a580010e361d6409c801124520f4c6318251047618d42cb8519179610dc2b592d500da01f4c48414b82960d84c48414ba35a6242096c0f301fe16b400c85cb0b92569a085c7470e8a2e9207fc0190b9603cc10183b90b5a26a48c9918b24524c9c2e49557107629bc3c9800f0032172c284848b2e1210cc03f819b08f60fbc2ff40f3802600642e580d701e61f34122826102165f5407f838119b643ec1b6908901da039c8ac970d1e3103fe1dc87592cce2094af08a5501564c0c31797090e6203fa085c01301ae03cc122823907720f444a1826d2e0e0412079c01301ae24b41dc810517fa04b44f986eb034218c405586c12faa55dc39d85b914de1d6c2458ce70b76004c5a98abf16c9035e8c9802c81a316941f640478026079a016c013167e08445c7401980320ed406b82f3003700b400d80192b62035c0c893d3008e004c5ba81cf1741011e29b88ba805b004c00d80192b620ed406b8549047209f435894cf0156068c3bc87cd01aa039c7e3919f1e35006ead7801981ae052c06880190e4a006c8c9802c8037035c0a5801901e6034413b80d7029600641d783cf29b2041c08994a523ca59c439285490472563c8f381710ec627444a791f123de502c161841f08f62fd200cc0d10032464c0b1823c8033034400d810b047a00641e2804716321ef45a5401982960344abb95ad0f82040400c828a847b03445a3410b8296006c06885ad0772489caab8187020208f200dc14b0216006c14987cb2a210a4e06895772b5a0404145401b8526034400d8cc28527042c068814b0b5a0ee4913818702022d1c145cb4b169e2d241e283ff0b42234a085c10b01a2233c5a3427796ae2c645a696951695042e0a580d10b5a0ee491381870202042c11ecb47047a2d5a085c14b2452080c03f922701ae03442d682770bc6042cae3957d0b761cecaec9649246e0b6c0bc832b06da075411786632a7a2d1213bc54901ae052c1019227093a29bc14580d104ed0a2e03f84770a62485c032858084ef489c91480ab14de122c3c9820300fe004411c83b90b5a15242ed85970a3e1cdc8f8839b05b60efc1e8817906da075414280bb16aa2d344ff8b4a839b2db45b79695163904f63ac8a631f3e418489480e101ce14047a686891de1042e1e885ad077a55dcae3957d0c521d6c4a1823913fa2b9a068c0d12ce2035c0a580f329b204041d791e50e4a563c0858745027a073419995430ae22e8cbd08b0c839b2d9c1558be882172ec45d28b1516d217143a38667069254f2079d6710e4a1f148e381b52a462842068c0f301a20d1408587450515042e0a585c50eba0a8c0859577244e09da085cba52aae2c92079c10b01e61d142e28b590666542a079cb7901ae))) (q (ReplayFast.packedGroup 6 0x70421b839f0692171c25087690c091cc625d87310f860642398c1910e6212ea054c0a9099d1cc67bb83b129be0794393c2910a1d1c7e1ca92f489a30d74b32401b8b06161438f80830dd6006c08a84d102121c9c31dc63b0f211c9e2db82b08e3f16cc25b92c703820d1232bc65708791b0e11486828d7b628435e86c31ddd1c26a1291ef27d6070c116470782562d7a381c5f332b11c0661d934683df1d143a38d4681bf1c443e440c381be07bc06146a198764cba34fc7010d3e2f14608469f8d421a7c5dd470197222f0c3538c228de70f443a046ed8dae251c1a446eba99e020a36fc6df146d1ba632293a28dc3053c7ec46dd8eb240fc36e90e68dbf224c02195f08dbb063453146d59ff6424c0ac8ec281f720f407d95208da70cdc1a184f48d970f141e582d885e7126c14c82f28d8b56bc04145318cfa14c434146c388963c0235ec45712411ac6878815720211abe2c294428d5b0d4453046a594a221aa351c7b71db11a7685a90c50a9a3ff2344c335262e2b2a323c5ab0f69190e4cc8b728c7325943218eb302a23fca319c62f0f39186e2c393e28c23295c99346078a9609ecb644605878a237a2a9c34b0aa517e6289851b024917b62e485e48bd311a421e45d9807e4fca2ebc5e7260217822eac7671279174e2ae85f90b2d173e19f85ce8aa717143b385528b9f1da41e483798e863014a628379116917362d385e28b87450495491448b835bbc55693648b7f213c7ff45bd82e24dda2ddca4916421a845c943fb87f62e422d7c12b16cd0e0e3e394de831f0ebcc8487c3031e16bcb3888e2831f063c1c1829106fd063e14b818e8b5f0ebc2dc94a331c260bc2cfc0190bc617242e5459b84be51921dfc29d077d13e627c82910a3d0efe14883be868b1f343ac852f21110a4e082829306721332149c1050b360a4c1a284870b3b4b240e0429385260cac00c81152c62172a2cdc3510696116c2c0d2c7038115d638392eb0e021c248bc456d8e8a121a238c471007210722b0c21d28c908564b083bd281e3122009c0130429150600986ae8a6f004cbc6452f8026336a296c01317ed14a600996c48a43004c54b451f80262ac2288c0131865143e0098b3e89f3004c56144f5802632f2278c01319d913ae0098cde89cf004c67c44e580262e8226fc01315ed134e0098ba689a3004c68844cf80262e3a266c01316c912ee0098bac896f004c56d44a18026345224dc0131a0d12460098c3c891f004c66a448780262b3a22dc013198110de0098cdc8813004c56a440380262bea1f9c013188d0fb60098c64878f004c63043c3802631321dfc01318d90e860098aa28707004c5e8437f80262f021b3c01316210d260098d408683004c678432f8026304a179c01319450bbe0098ca885b3004c64742d380262bc2166c01317310b2e0098cd6857f004c66542b98032172a135c7ed23e906dec4991b083630164b604197832e601c0d883b9059506c60cb980707a2597c0d883eb05160afc52e41b18d7a60720cbc9bf01320ee40cb82cd03621b020cbc9bf032e268415c82b5036e601c36b81d307a224cc1698013042a063497d8b7904d62d1a169c01313420ae415a81b7042a601c36b82d305b20e7c1a1849a85b3601c36b878916ee09ae5b6826b2fe90b4e5a382ad16a90b463e594d90f910ae61e881d30fe226fc04c8a6912660ee40db980702625f843e582b905a2609cb3b42d180261fc44df809914d20ee411c8003257e019462292ff0ade17242b642b980260ee4bf083d103a61fc44df809914d224cc0db82150472601c15c8dd304b60e6c1138225057a133409295850ad90b3635e86c0859708e4c0b91dc858316b48dc8082857745c49549176857318849b6428b8f2a1e5c0ce417385823cba00fc12d00320d9c00f81150b960ae4a6789a901561e443f7807d02e506de096801f057206da0fcc5ad2cf5073603293fe82971ebc83c413d88165bc43d2853c826f07345bc4117802630f4637950718d1020e14985ad0032172c2e4811702960a2c22c80830a2632ec52a408381de0a4c00c85cb0b920a2c22c812d03f20a4c00c85cb0b920a2c07787590b5a4c9c2f187150e3a045c0968083026e05c4424818710e6627a041c2bb0526052c00c85cb0b920a2c22c890701de1d642d693270bc61c5438e811709aa04b409e817106da21240c3808325c621cc5dc8fb2827b1d64342816d051a530c09e42bb8526052c00c85cb0b920a2c22c890701de16b42f193270e3a045c26a812d02760aec0fc87590d0a0a346528137027b458406a813d088e445a15dc17106c22124bd29626826f1a141ec90f2822f03bc00c85cb0526052c08b87590b9216b42f18699264e04b414584590e3a1c54b5d8907018a0e1c1c58283246a63ac1468136851700642e5829301de17242d695a68217042c5a7874316ad07e60858276837f06fc308414b81de0a4c00c85cb0b9216b40a5416d859607e2077c2932b5a05b40b89577189216b400c85cb0b924c9c0968107145603bc25983f111922584bcf805d2bb21ba413e40ef852656b40b6816b077a31242d680190b9617243c99327025a57ac93585970a3228ac36696c901360a2c07782bb0a110b2e39d888d2562458a15dc469122d0a2e09680190b960a4c2e48a2b2b5a05b40b586cd18921e4c1de85ad264e) (q (ReplayFast.packedGroup 6 0x3f2238c62508e10e963c498e6869b1b24242433d851617fa19ac34d06860cdc5eb4333866a1a24550432d8b5a212401a91b686074f7cc838202860318944c942fb8da60cb217cd19300250ace3cd90e0846f08dc1598f6705f23e42159c2fb0a5108de63f8f88830b483c4f087ac82cf144c5b19335026a0462077c193099a059c1c281e5074a061407741678fa21f3437a833c81df13340c9833305662054462823702ce15dc620819101de0ef42dc9671030e139408097da846f171c1664167918a13340c98829046e059c29083010f3253a43e6967109c90c060b186f50fa20e140b7c2a703c9059e266876907920ccc15987bb11b2208c18081c5060622d440a814d0ae2059c29b81630e8e1bd449b84e50fa201340b784cf059a00b44ff83cf2fa106161e48769233a55540c245718ed21e643a283a70f9a059c2b8857d0f3e061446247afa01a15348b146c388e61b0a0a5c14b1fe51c9e11c83ad079e0e6a099c18d02651a4e34985968b7711ec2aa84fd2825168e5da8afe80eb01d402641998b42066225ac013096a464c1538a82896b004c8c98a9f1531086e10d852b0e86168c1bb88692a590fee2dd83fa852b079414a83652f321c9a14ac1152cf60a84137801a82bf5adc1b740518f721782022d23508c2197c14a989d008a01440af87af0f7a12d40358099016e18f498547bd8026007c97147b98cbe01ac2e4921a8f6f229456e47af8cbe0a5491a8461312d085e12a86ce82bf057c91a846100a2085c32f829521c203ac76d415f8f6e48d4230865f052a1ee43cd98970f5e002c0af8fe28f7348d4230865f052a625c07587af8f6e48d4230865f052a62cc3d747b7a46a118432f82953139155e2ab98be8f5f014410b865f052a05244d9800b1d410f1e24d82a3078d1e3e1518c2a8ef727b44b845bf82f60524009449389261e3c2df417582ea1dea3d4d01102aa3c12332c66500991d2e3a596908a6314c4101479b98123bd223fc65f0ca611e2101c20308fe01323c7c15302b23a72319d3c50c66106a3c4c5ab05411d06001924928f2129492646bd844e1a0a356c04d15e64152325d217273e0a02211c42300990dfe15382ab06fd15e62bc843a8b6f1c449ff85548af34ffcb53921a81cb3d0c07290e88aaf03ac06e8f3e869f4e44b9893e6867b1e640b141fd83fa0d4c1a7833d15a107f635681fc890f300c06c80e51e3d0cb6204832d090d155623e86bd009911e623c98fd00991016c75804c85431e642aa81630dea56bc0e08793259256b42ab83cf080a0b5c8df82a08aaf07049788799053a058a2aad5af038252b496443ff87fe01322a0c5570af215521f2c0a113b508c62e28230858b480c04142a1857e143c0f2944b05420d9a15fc29103c90a364d0825186ce0a7c0f241bd8ae2059e1e4883882230d2c3b385c50221040e1e4878881e7131c82f404d81e616dc16283af04a20134081801907ca567415a8891264d040e54682c504a203cc0818167170d040e02682c5075e0afc5bf955d27a62d240799193163e0a3404981bd02050afe162825101e6464c58f804d29b2040414683af2e6e232c3fb96f32aba2c1a026c0f304a20a3432585c9009903ce0798b6b057e2dec26b8b7c857f094415f83af07062cd215fcb8504a20b1415f854123522dec5c383cf29b200042d287412af61e6cbfa87430f1e33244f58c568f1f4f4c5a447418b4a529405383af118a233442c885f1af60aac2bd919d29a22d6cbf08bfe8a97152cc1945418a820afe15f87c505891506a7e8b86858b03cc5b542bf8dea5442079d57901e61ea45c340f3a3261e3c15f80f305522f6a079c25107aa03cc2a0882d233a1d045ad94d705891d061ea82bf000209ec5f84541857e09441ea80f3002600041468bc70a822fc215fc00103da0afc3a08b5b04f61eba3a0c1ed057e09441ea80f300260cdc1d1828d27a621143a042bf84a20f54079801307461e3c14682bf16b60cdcbc88cc6857f1e3c12382ad05320afa3c7c25107aa0b043d48b870f1e1ebe14c8b348f1f0a343c782ad170a0f14475882f23420984c1e8b7a8f1f0ab4571801304c21e3a3d4c2ad170a0944aab95788a8309ec5ad44998ece2402162c28d058a150414683c50f52473c2d683b500020f5448085c916fe048428984988f530d44546478f85322ae23c6c18d00251e2619f8769180a24bc45b85712dad1e0e8ba91650f0245da15fc2bf16aa31cc5ed8c392aae065a3bec58532391dee31c80128ed70cec65b47658b1a178a3aed47931f10de619f83788ea317143b383510c0903cead880f28e93106cc9b84188e835e4468e47318eb225f2325c77919ca41e22c0c08b0126017c23a4385929a04b400c94cf0b9602ac3f78958830b1da41e48333056646744108185070a1ee4180850f046e569225bc3ab11c907be3e0864a831f07bc5aa41638976058c0c8818f0026642425b82a32326147a0c7c4bb03221604ad7812d2b5e020c3e186ab031e02522c0c191097660fc362452985fe3d8a1a4c1c10105058e1a48731097614a427385810e7a0cc4082818d0546058cbc883ec8e7b116c15184908a5316e4495873b0a511cde26b80148a53041426692c70a5256b40e08101032627ec8e588ea8147028c1cd40bd802a02f416c44e789d60a8c1f943498e62139c2508337031a) (ReplayFast.packedGroup 6 0x155a0e1c333066a0ccc0e18be306622f620e1d3170ed5063e0498167870a010416041359f463e742258fac82373e547ce84471f5904662e282ad05522c4a083d24f2eca3e3a020c01f02ce0e14b3883af070656c409687c70f8a063c3a38759079e0f8400c81e6803f0e1400f94d9294a0ae40838113013222b200fc01f06d20104110817900ce4d0cb764041803e0e141b489af02ce03541d794d92b62044c09691e52b6608ac044816b04d608dc5b382a7053a309200fc01f008102fe7ab8f47088e3d2a020c369008208cc044898f070a02544d780bf079e512c8f2838b05061c2414040bf86d20104119808900fa263c08d8003070a02543e2816701da03540e18177017e031492787790aba5d942e481350232124205fc16d22863e3c3bc855d0bb617745cf80be83870da408d816701aa579c0628f8e8083046c1b48385043205e40bd806700820ebcad8812d23ca30b40e1411b86d24d0c1c28369012a1f14b6a973503d6624c61d91d90756046cb8241eb86d205b20b3c385047a1a140b3836903d61e2483c41eb86d202544d787790fda172424f81eb045a2354135864f011246240bc92d101ea157406280410042629c74085dd274108b61b48779093e07ac3f696d50466263c044822d083a4ee42c3422da44e258c0e14167870a1a141b480950f8a059c83c87790fda5d94396938f0b924c142d393290a264b54327811b315a14fc3a0822c82cf0e143428369012a1f144d7823d0ec21a24174868d071a0eac0b387588d1b0da424f85c9012a1f144d783e10726059c3ac98932e6a06b431895e70eaa462428c923d0ac9059e2e4883d2652059c90a823301121422174c369012a1f144d7849f05d220f4922932885d31d64c4981b7246202248c482e904551a1611e83850d0a41e43c586e90bda1e343cd868d2f3a1e223cdc3850bda0d9400c8759031e2722374c6850dd11e3611e878b244e1d1a3c5c78b07091a161c286850f171f1c1c14685847a0e143a387790fda34a42f69227103e1e2c342836507ba063c844478b8e8e0eb48ec83e1031e00644e44789a3ae41da346d07920821e14838423d870a0f3cacc91d92ce20ebc392875923ca41dc0c7c23d0556063a1c2c68d022a0e1414f850f2b260d9a1c2c38503c91a3608a8385057d129e16081148693027425342959de2111477e4115822a007c14a8082822b0d2416081150d190d26160834887770eec3d297868d1b1a3404191b92b5a006a3b2d163088e44623a5c7eb05460a6461740dd8e963acc06e8f328e97039c0708e8687cb169c289952107ca165a3a3c81d0e8e30d414f8bd28e8f0a4414b8bc2877f12ec1df82a70a211bae0c782ad14c51ba683c86d38ece172a251c4a305520aac14f8c4e8d1b0aa4160988c894f129c245459fa4c216fa2ccc5c92499123e3be8810822b045404143c18b3e58521bdc00508390ce627881c106720f041d1848f0e8a1a341ed837b105e166440b83b929c227ea346c12d0f191a263b382b48cd73ffc86e854d21e919a680a81551e1118eebb396fe8c1f183c899459f843a087c2aa41ef8a0607ba2c0c5810405139610d81bc80ef01dc03a83a086774f4c0f2866b099a0ea419d9758809b19a402643838b5a167a0dec66b164a16c45b884e5037a2e94aab863b174506f62d88b710cd62c9427285c3075a55745b087690f321a241c192a316760d8c5a7810b037a2012344c66b164a170c344801f15251a265d185b116e219ac59285c3075a55745b0833f0b622dc43358b2509ca170c3cc83ad2aba2d84a6c829d2326040459d8b8b289616945a7810b2a8519ae14885b116e22cec27282a70e4a2e8a2d8c5b1055a2e8a2d8c5b117160a8c14c8b2504c22cea2d8c66b0b86139424682a305322c9459d9557032e2e945b083a30b622e52335c3d509ca06341608a928b87170c5b882a91619170e2e18b25053e2c322e1cb0d0b860aac5d1463b89ca1f14a918a348b8713941d68b0d07060a5c59d444189fa49d215dc5c90576176c2e141998882178a026c3ff009a0664425437790ca21a48ce88cb2a6e0ddc3cf46118ad611a430845cd8bce1734237858b27f9183e5f6917286b711a4232944482e31f14a88401986b605c4a6c80188c0b295ca6445c5960a0aac5bb4587a0e24164223904a8a53161452b94c3102114162e485e70bc611a4b4544918b4e141222fc5c90d5e183c30843f38b0e1d921d9c6690cca2c4a1b6c68d21fd0d6e16080198032045e1af835b010504262e287670c09006600c829502120db200cc109003205c41b695af0766006c0c3410982120d9c195838506ca0a7c1bf849102c60e9c3a28117119620643ee9809040e1e2a08bc799070a59c408b410980320d9c2758385053e0fca00cc17107aa1bac2948019237224042c28583052a042431d4443888619aa203c443080d013622f804c88ab1154026407780ee0132276c4ed0099138e271804c89ef13dc026445388a60132228c4510099113e227804c889b1134026444b88960132224c4490099111e223804c888b11140264425884a013222bc457009919a6334804c8c971ebc89645ffa476192a2d8c3392f2115f63d490748aef08e4573440d89fe1032162d67d058903ee2e480fa868f05341a3452987aa020a277c5b10e95013e02786e8890b180427740fd8aba))))) (q (q (q (ReplayFast.packedGroup 6 0x53da1d6c5dd14750e7e44e912485e70bcc781437d8cea19dc1be839f074313b45c8439f873e19dc1be867509c61884312862701da413c1d08c670496407a1d0c6210c4a135405b84bc873f188431284d50cea0df433b84e3097a189c2f78453088a036407683a1073e0eb421e905c875b114c75b43a1a04210f417a8e8c873f092c05b8c6686fb19dc27b4379899213147b84343932614e416cc5ef05b2003c91e434186860d0422984511db90d0e8698ed908aa438a1a0ced708ae435a19cc44908a6449a19bcf03089a44ba19ac1bd160a2c3c4e08b14852b0a548948efd08924432199c7a529690cc68ae912f089e3c0a197cf03064f444c22a915c8147028c2cb42fb9e06444c179c449225d0bbe2299112830b17ec2f7884303090ba6760975500623b9214ac29522021134775429588a60a520e3c69f038d0b662f8841309150b3e8b28457228d0b3688d914708a63c2a165c44720f90abe2c1858525861592137c4230a8109362a9814f022102ce13781c10786128439e87cd0e8a4224841824d0d4e092c79c83c7205e02ccae14289aafa0abc16587c305110b2e15782c782de12ea159c2af2afa0efc28887c305460b62157c961077a1e6415786f502c63124055850f056327cc31886c0855f254428784bb047247fcabe8961016202ac15083bb025a24b40098193055e0d2c15842af8ec21d9c3b484d3099a0d741578a6906490ac639d82cd29ca47a214fd23703c903be1d783cf099a537c1e4876901de14842b8819327a606f43a183790206053c0e040efa3b203ba14dceff089244aa13fc4fd08161bc423a820300be021c1f8802124ea02842934259896a1482122c2f90a3e0ebc27c97e1053e0e8211ec72d303508262b984b5097507ae11c83d104f6132a0f2c3cf04720eb496d85fd2f52617c8ee8259041217da0efc4a50a7106861938a6b15b9063e9e9836e81ff0e1c9bd40d1802a141a05ed38726f902a639b849a803710bc07f40158036005428180a9295a268405e40a98a0613fc00d8219002a0e1401680a9048a26b4ae5838b047e15dcc2f80c125c616cc505818281530f441dc823903bd00b628782990209006e00a84ff0a060e1437a8163003602a4964802d079e099c8fb92212f4e1ada054c4ff0a06006c00a83850dea058c01692c90152099a00dc50300360a64287850300360f5437a816309fe034419c83c681a3140c0e081930a0607041c2801b05f6063c37a80d102c5063e281801b07aa07041c282fb0dea058c27f801309e2139c0c785a507720794b3b81a10e8a0e8c3cf88cb11a2206441a82cf06fa0f6a0f2c3d5031e1bd40b18697078a0b1a054c3cf053621e200dc1eb0a061bd40b184ff09aa08f400d84cf03ca120405487a28037140c00a801b04fe140c00a829b09fe00b214dc3af079e17f411c97a9015e47fc38d940084ff070405e423d8a060b320f5c1eb0a0607040c941eb8a061bd43a28162817b02f412883cf10f1006e28181c108b61bd40b18745070a13fc00984eb0662126c2d2879900360ac4aa183b929c1005627f8503002a00b205ec50f052e0d9a00ac0150e2a1aaa00ac7150e1e13fc28184d5017a1b5c1c2801303d60bcc3658015031a0a640e084ad05de0e7c13f41eb870a004c96381c12afa0a4c36b81eb086e12841cf86ec83d71e6408283a305460aa44a3832f032e0fb205ec6d709fe140c1c280130dea058c11e81eb074e02f41a084eb031a09fe1a18946817b140c27f86f502c608f41c2801303d609ac198879906de5c5200ac015017a53ca135c385259107ae37a816303d6063a11ec50304330e142ce41eb8dae116c165818d066e0e8c4a3418f89d613d40c681c082e71edc4528a2682930f4411c969881cb05cc07281490a0604620a4c4a7259207ac253852d2081039625380e50a5a052496481eb1eda059e06c903e8293059c253814913e208620b3c4a701ca16741b54149894e0394296985f2dd2155cc3081ea81cb129c0a48167031e5cfc072418f894e0dcc0c7423783f60364116c771228907ee7da8f650a9a3e720c7c14900b2059c48084a703fa08f20b3c149094e05cc2e48237023207bc0c793a903fa121cb9f805b1972017c2b581670c2e5d940fd9142831f04642e48149094e08b4b9f8547031e0e2cc89422d80b2016c3a9805f0c2d063e08c81730292129c04580392ba65bbc0c7985f0509063e25381492e7e08dc0fe818f04fe121a0c7c149094e18ea0a4c4a7045a0dccc4b818f05660524005989c845b08b42e484a700261164504422d894e0dcc0c78901094e07f4116421983fa063c10c903e847b1de43b38f9101b243a2116c7790ece43a2072c4a703fa0dcc48087790ece03920b3c4a703fa0dcc0b3818e83d70e140e0836a831f063c26a989c831f063c26a829b312d063e07580ed03fa3aba0b3c0d901da059c0c780ed09aa60020c7c9f11ed905ce0b3818f212a05cc009807503d608b411bc16706e508b610c8eae83d7059c1b98119045a42540b38173002601d40c78eaf01aa3a3c0f5818d311603145828b59257e08e443083b900c63a8c7b08ec90e3231f417f967927e23b82116c50702e705cc8c982448433039c0768ed883cf40fc0758eae82e7059c1b981e7094642540c780b702e607ae07380e11d05079ec45818f0a0242540b38373016e) (q (ReplayFast.packedGroup 6 0xef43cc86f502c631242dc86cd2d92026c0fb826505121ae41e8894305da0facbee40a9989216e41de9193015604fc49582b103920acc14c80a8827f16e43e88046822f4814a038837015a03d4976802102720ae205ac51b1021020e04180b5022e1f2c03e813b02f2184404494191181045e1af87ca816b1f24041c0230bce01f4011813b0106119c40885852991020e0638023018a01f409d85050c0a05e41758313016a095c57f407d870a0abc09f82c9027617242ee811705a63294a9088112b62146c14a8083058a373c28482f107e201f41d9810b22c10bc6341836100960ba2157c2af2b0a0e12157c13f07061434c2b81ee827f0abc2f382c9070204fc157985685d30b2c426867a855f0abc09d82e90ad60bc42aa87730592144ca9085830a7a18941758680855f04ec174856b05e21554165817906be0abc99381ee85e30bc41e682d31a490bc617886c50f990bc609d845e85d304ec08b8ca505a70d8400c41178276045c0bc42cb8d06012c8fa42c9870a129cace82c9070a56c43ac413f83de04fa124d74f14be0e443e5869504910b2699485c902760d7cc8f933502f2196c2f442538252094a160d0f921b2111c86f42a18f9a3aea14dc7cd2e2a418c11482ca852b1f14160412dab6204b2125c9b31db5085e13080d083df0864082808325920d1404195ad3066072414c828883930ef42dc86bf1b05070688d83d71e1506ae9c9804b27d506a633490788147028c349404d834a0ed4a5180a703f204049e995b1002606342e18b0516da01cc0d48b79009a06ac0f78118835706940fc8101076a528c05393d32b62004c2e1818d160a2db403981a916f201341a985ad10761e4c0d581c125f61f04aab857f2d7e4c745b7866d08fe137435141c196e60d4c1da86670c865d7c1e58b590c0e2cca0d5c015023106a60d295b1002606345b693d30b860ed4a5180a703f204040c68b0500e616842d68743009a06a45b983770a5506a64fa8118809b13b402641a5870a06940e093d305424b2400985c3032252b426687430b9e053c08141a5838250bc1b39193034a0dfc25d41a5a59252b49e986f502c6069496494ad0dea0cec0b141a58a3e137c20482d329aa5cda03bc09300ee3aba0cac0150a1504be25280430a72631a05dc62d042d0286389850880af1a0c025867a809f13dc1d0404b80960df431386250c42188c33a867701423b0405d804f044248d414a839f025e0b2493f80570df62d541d298e323361f2a02bc3391df5013e313837d01423b0402586250c42188c33a86770bde07b40ca90e52212454485c80310c3a1ff4377805705ea3e948f7804e80af012c1be80a10c420654872862322a2189c76081ed0c4a4424018861d0ffa1bbc85c8675224a015ca4c928f0351013e0279140832b189c1be80a11d82012c31286210c4619d433b85ef0c1a08ac21e91ef032a09940628268832b07b412581950ffa1bbc0d290a72932436a0d2c1ed0496065440088a30ffa1bbc85b949921fa44a489382c9009e1bec45893731f362d547a4848d17ce0bc20cac195034a648486941a984ca4bdc8a740bb86fa028431286770176088491a829b221d02ee050804b06fa19d433b81ed01750656018963f0f7e18741259150825f434c86d84491db102ee3138ec10c4a188c306910f217a43ac01881a90ffa1bbc31191590c42454c3138ec1032a17bc306927f22aa1914343804f0faa3eac39582f522b644acc9687ec81430284097869904423e1c06a9034814304bc33a86770a1a14242d4848d0096189c31286210c4617bc30681ed05ea028405d83d5078e0fb417984130392227c0738ec31dde3c140ca82c904961b8c34381ab0ffa1cfc24141c9a16a112476640bb825e189405d90b104420ba477640bb817618940e4904b01ce3b9a0e4c2210391104e759904b08924162050c0a1013213021f6cedb21aa112486e43d990aa2ee48e785b087af112489b43c7a22e44cc2248f06825f071433a86770096189c31286210bde04bc0e481c5045610f40f6927f078e3df47d08fbd1f023f047c9824b0df60f64c9343c78a1a14242d483c6839317bc33b804b0c4e08ac21e86750a1a14242ed83d71eea072403e805b07da23043f6861703f6172a1f6c67525f60f6e8c9834f855a07820e4c6750cee14341eb804b0c4e08ac284927f050a07241d786772aba007c1a741c98392109a1ebc04b0c4e08ac1eac6750cee143428485a90c4a18841e3c05907874afc91f84c08393191c3e5412f825e035405d804b0c4e19d433b86250c4607b43c490790fda1c0c93f82f707ae072449188070df61ffc82886e3205504be06a80bb0bde19dc0e2804b0c4e08ac21e86750c4a188409783c323de0a121e1c2a7124504be827905d328240a2025c12f009651a43fd404b8c4a012c1148ee70c4a012c174c0e72095012e33b82e90892087c11486270c4219d40f682f3216a426437187fd0dde012c93f913085d308a4777821f04520f0c1748ecc87871ff411486270c4207b41e186e31e050f0e1148ec285d307b402b86ef29324a3c13282290cea4bdc782412f8c4e0df4114862505d23b0410f86210cee17cc0f68ef5077e42dc89f812f0ffa1bbc025914129263e8c0e4817d05ee19248f69144877f441477a844922450e7e1cf910886730ce488543bb8ab2) (ReplayFast.packedGroup 6 0x8c0968145015d009e011812d001a00841b787e7125a555c0598111004e03ea088c023016604b41b787e72aae194407dc509068102ce01183b9093a599c319400d804602cc20a812d001a26fc43d982f004610543f889bf300e24b41dc95570f2608e41e88943017617fc95483250222130c0119557077216b402c966901f606240c3850904aa16ec4b04111844a193447040fb804611e423e8632801b02ccaf58023025a0034ad680b380460ee42d680b3030d03be23d840481cf0a0c0e6828081af05640df40d1a452008a059c197004602cc0589228817b27dc01140bb804617241f240b3804604b4006c02106ea0032057c1591db5003601183b90b5a0624055823907a2250c096828305020034192831f072e0af40f5869b00ca03ec9d6402180460ee411c94d9079e1c948f391932b3200844d080af300a47bc9b6867f04b502be011872507720f3cacc9193047200844d089c5294a02c405591e7025a12d4a6c856103ba0c2c5c082050153042c6e48de08043008c1e79599294a02c405591e729b204b41dc823906e2029c054856118b600841029241133e042c6b640a98046464ca6c8101079e566409684b5294a10042fe868f0152172c0578b6902222d12057c02329b2529420085fd23261a3c05487790b961b5c0968a75079e029c05584b504721d3c75381bd2d320342054c023025a16b42e481310b2e085c000401d8a8a083c00e4077981e500a01ec22f242a1552016c42b04e2226a011c0230a1e008c06b82be804700b40378047079e05c401e87d730be0e1405e92bf00b2019403b8023134202ec05480ed032606443a28efc815300b40378eb2804700b401186f5015101de0168023079e05c437a8077015303bc0b14077805a011c3ac85b327da14ec4d080bb040611dc350403d870a008c01686ab079e05c41d792b7007a0c1420080af06e100f6016804703220a34077402d804607bc1498115043209ac2d9803d00ee02a41b7821d01ce020402f8059005a052412080ff0f9a0a6c82a80b323820622073c077007a02a410e811504320dbc01181ef01ce202c95f81f7020b16cc07f94a912a6061a073c023022a00f40f780d9011a00542d98c49232249e491f819124ea099a06cc007000a00cc3e740d18f9e00cc40580b8815301dc01e80a90102008c00a826b052603447b692bf30010346149826b004602a400a816681530a4c13580a9207e00f408a826b05262a9406c8f6c81530a4c135802301a25c548c9813e80ef04141548366807b045413582190526008c01e837500ee00540f3403d822a09ac10c8521052600f403a8eaf06de0a8401180a9027d00f607381150432008c37a80150cf262740d29649039e1e6401e80a902c5073eb858022834b08d4117836f03a6076497240e781ce04541358521004601d400a98a681cf045410c829304d63abc1b78023314e039c09f81f701661c3cae540e784d6039cc534117875e59c408b4171a3360692011c02302e21f420dfc24b1d49068e10186210a61066e0958b6904362d820cac0c70da20fec0e88e6e80e705ac67a406f80de0ae4053852100e606541b34197a326065a0cac9a1014e01bc15c852100ea011c07581450a6e08443bc81a3002a402a0b8c0470f91039e8c980d081bf019491f406f81be029c03780e702e20912073c0df00e6029c4d0836681bf029c02380e7070a037a068c0d10a15037e037801300ea06540cd81bf018a548c8f381e5313a4afc21980df0aa9066e0098075032a01bcc4e97a5257e06fa073c06f280e066c157819b2326029c0e780e706c606920e7c0a702b234941e784f881cf066c1d78837280e4814053804701cd06fe037869881cf02b40738759040a06fc21980750a4106fec22856a81cf17e40378251037e1f5c09299190962039c0e742518a5e5dbc03a856d0805066e1c280a780de029c25a81710081028e3ac926b2d921b44284809b17d6165c1cb800301461594233843108c218d414540a784a21724053814d294a5364037829f03360564157ca750d310a7e03a806f0a26085c34c419b80ea09442d685c90bc60f744db89f5014e0534a5294d9007601bc1d7809705ae028c0cd934b0aee5ea41cd92af0b2615920cdc06f018a1a62051c7ed03360a2c3bb87330145025e97681250bf203dc2b4809701450a2608581be84a3029c023825084af1d9c0d44251856a1de43b380e720f1029e03a807329b20404a5280a70b5a011cac4835d06ae2c545858161056a27d44db8b1310a62c2210bc0990182002c50f416196022c54088c3a70e8a04420acc161208205647f9417185720d7c9b540bb86ce094415582970976085c2874047875e05943cc83e7079a011c01186f502c5011e0b28383075e0f9c1e780c5079a0254b5f80470b721ec4ad695e7189217942f385c92b56172c0a297a50ef2072421d816e808f0594abe85b9008e3ddc36486b5294a04b434580bb012a5664b5f83cd018a17940b885e70b92172c0a281c986e21de40b7846908ce0b720b7c14b01aa07ea0b2c16f02ca072411c87930e4e1f1413282890d920f3c3e195ad1892349407b87910a16079414f969900ca19342aa41c98f8a1f0c16340218fe20754010416f8f8a1f0c25d816504ca0a240b792db2c1210020b2c7c50f86059209fc13f0d7e0a2413281f6827f))) (q (ReplayFast.packedGroup 6 0x8a159c38300450ac6c8f8022855f123c011427f84fe008a154c81100450a862208022853f1244011429b8b32008a149c7b900450a364db802285170cb4011427987e6008a138c77d004509ae3a4802284cf2804011425f8dbe008a12dd1ab004509462f6802284974b6401142458d5e008a120c61b004507e60fc8022846b272c011423393ea008a112c90700450866aca8022842f1c9401142119362008a107c997004507de4c0802283eb22bc01141f3936a008a0f7c83d0045079e0f9802283cb224c01141d9a9b2008a0dac1b50045075eca18022839f645c01141cdab62008a0e5d327004507268e380228387555c01141bfa946008a0dcd4a5004506c6ac28022834b54440114197a61a008a0cac8490045064e994802283234c8401141898ebe008a0b8c5c90045056e2d3802282b31f04011413f8f8e008a088c501004503ee27e802281ef179c01140b38bc6008a058c5e1004502be2ef80228153176c01140a78b5a008a04bc5ab0045019e2d4802280a34e7c90b8284808b209c011402d8bde1072013d07302b63c0a001c0230b261e4c2c4858f0b2a178c4e383ad002a000cb5d819500460e4c2ca85930b1e16242f183ad002a1e5c1cc879505020a1c8f7860a8007008c02285890b1e16542c985e3075a00544e387930006009c6e9982703c9000e01185890b2a164c2c785e3075a00543c987cb004616242c785950b26178c1d68187031200ec0628015025a01144e3800307320e4c3c9825b05aa4e64016836313424bb404b81c90b9500b6062802d0b463682016c023025a029c0dc9465005901161c98d25004f008c3c9858f0b12178c2ca8593075a00543e54025af6624c2010c0230b5a0ee40c38023004e00940068021025a0dd4022938b03860452022c3b9047201141e8924100a2019a022c023004a04b40108375004e014497c83b92e8600341cb879307261fa40228323015602dc0589365040a004cae680a880cf1e440684051804604b40108025001a07740e1836b00d60454013c023077216b40c38023001a04b4013800500d6019c2fc8810804f008c013876e808b08e41cd80032495009e0118025001a008409683b900120044bcb851b01ee043c07a804526ca0f440f5800332620c4c013924a808b008c2e4865d0cbe15ba012c023001a07540e9812d004a014405792d5016648b428c81d7271e1fc440880fb04760494022889281f7008c00681d3004a014405792d50f2a18042e482610b5a1fca059c0230f2a18042e48261077216b4c8987f30f2102be0118051001a07540e987f1025a0ee42d6818700461724916815880a3008c006802503a604b40a2826100261fc401085ad00a20dbc06b40518046074c0ea8561011a140c0288110804f008c09680b701ae004a012c023001a07540e987f1004204b41dc82390fce0dbc012813f015e16442c9839b04f2249c28d8026815f008c00683b903a600840ea813f01661de42e4812d0b5a02bcbcd8566815f008c00681d30ef21724010813f025a0dbc3f387f10ac6175c011812d01e202ba059c023025a0dbc3f383b90b5a5e6c01189a3004d0096011812d001a07543f883b904720e3c1cb8aa701f50036011812d05f20094006802101c90096011812d001a00841b780b3004a08cc0b8867903220b446294191804605c4096800d00420dbc059823300961fc43f380250322119c057846d028a4bb42e485f90aca4c144494191804604b4006802106de02cc11981710cf200949864171804604b4006802106de02cc3f380fb21ee326c1428a75015d059ea9f802282c706c495f41598bf215a20a0c8ff01dd04fe011812d05f102ce01180b3077216b40c49775050a04c409f9193004a0034010812d028259dc11181108283008cc1389e70e1a179a09fc023077202cc0068021025a0dacba1805f022104c602f93fe82231f9c08a40b380460034059812d0b5a172407d80350bf2159c078932681f7008c1dc953e8167008c09683b90b5a2524b9d402580460034096802501665cec07a95ac8167008c49680b30262172412f812d01f60d54c92891681f7008c12f80810222647c232843101f5044601185c90f2604b42d681108263008c12f812d2e56022c02f8131102102ce011812d00420dbc3f3892d0026555c013c9010ef205143b3900114960ab42d7402580460094096800d00420dbc3f3892d00260ee43c985ad022a172401380b30f6a1fc4115813f02b220f4289864f0b2e1ddc9c781cb09de14743ce8141001e0d320acc0230b9204b41dc92ed322609544b097d314f504fe01185c9016a124ca908124822b24040a287790cd502ce0119557025a16b401387b51a520fe441e89ce804f008c2e48793025a16b4077849d107a647c2e9800f235d0096011812d001a00841b7892d0026555c12385ad004e02cc24e8f3b08221184119943d03ea4c9c1b787e7120205143bc86f9004a43b431f90ac8167008c013812d001a00841b787e7125a004c12380b30c6e17bc328865b086208cc4808145004b124c47d90ed0daa1d9c30a90011dc242b4095802481f7008c3c9812d0b5a172421980fb022329bc3f988408167008c013812d001a00841b787e7125a004c3c985ad0166172421980fb14de1fccc1740fb804617243c985ad0d8e144c27795e90b2e067424482048167) (q (ReplayFast.packedGroup 6 0xa1212fc5af1751059e0808166806f024c02f925524be00da106c0a703b20ebc50581b282ef5ee492c836502ed04be06392a90de5036e00480330515034e09f94bc819b00fc1574007819a0124003844d227d001e066800700924494074905c819b001c02483371df101260038331000e0bec02480cd01b641ca066d4731eb1012600382fb066251cc6b48195009202a47894049825e0c02003c00707fa0cbc0038049019a44fa024c0490ca21c7402b40cd87fa0bbc7814049b20e00b60b88218800f00b48ae8049000e00b4106990724860014c63829b094a064a024c02d223a1944003831b005a447432882f51f2e03340699108800f00b410680cd000e447402482ef22110126284871d2241001e51c8171009209ac0038005247a10b42f7841724ba097a106ce671c62189432040cd805a3ba478686250ca20334b20841a819b19443128d69320e490c17a80051d2a107414d84a509523be40668e88805b00b478140678abe019c32d94f7009248f4002826a80cf019c25283ba805b00b4192404986861f62016c457227e00b451c886309623ebc0648f58805b115c89f8e5d02e21d0484e820d005a056c2898597094a0b6420d8007000a10b2016ca33246a43041368f5902e2152472e8067094a165c2ac855b22d6403c17f805310121fd402480c91fce3ebc021802d05e90c9e21d84390bde0dea192c663064d0c7618e83238eca44d218ec25d029a00e4c928fb501aa41e218dc11100ad0c5e838844b20c90c2ebe799552f9e17ac19243058f965e8c1ba42f984924fcc2aa42eba28e3c2c22691368123017404842d185d60b4437f917e85d745ec168c7050df645f2164c097033d0abe02181948553194402b42719e16459422a911a84d30b4405941b182e206c428982d084c70f144cc420bab5a29cc36841ff94e6043c52c404f84ce0ae2015c02b0416013c0ff862123ea015c2848651181e091404782130b9608b4a4e95ac83ff082c015850903fd082e015871b0e2e07fe05a8267060500ae924862b238229f40ff802b041605941ef85d10da1082e53e802b0a12082a12ecf0922c6113c89a420b94fa00acc43815b032e0914199402b8e361c5c01541ffa96629f42df419d87ea4a0a017c02f21b902c68039005088e4032015c55504060674c43401b89c602d404780b101260714025890102e2083c015808d00b60abc2b3856b0b22146432791f504c607fc388801b00e6082c3a5402b848a00aa0ffc271120214642c8820f01260884025864f01fa47d413181ff00e648ca015c08f006602d404982270096011401580f704c6136412e8b20805701140478033016a024c025802b01ee098e38b91f48493090c51c80010a2605c40ad859705b2106c4c9800505d5090e9318417025210642f796410aa9082e1ff9104816307142e581710416023c05a8093009602c42c2804501ee04fc8fa420f82e2083a105c17104161554094820f82b632fa105d2630a2607d409f821283ff24040b88567060a164428c828504d2006c3c78c86838b108c891408f877e023c77384451ddd06760c98a39060505de8d99892811f0efc226845321fd02160b8820f00e101fe044807f010a563c1734085ab1e007c21083cf00465e3a03ec089003e10840b88473048a159c2b2813b1a5100661b4801880e3129c03e8040805f43b422390d4804701c4154401f8046022403e801f094d008e017802304cd01ce0ce83eb0aa100be00c805b00be01fc02e807d005e0be4896402fa1ba42d412481ff1605008e011803500660652011c08f08d211cc011912d061643fc00c830b02d6437409d808f00e63f7c04290b50c7e07fc017945b21321e1c89981cd28ad00be017861310061ffc41f8899080e110c2928785226644d489b934f25de44bc37b9130810b006486e831d0851008e047847308d200640bb8023290e4374191912c8047023c2349099011e090c2348019065a437423481c5216a0b242348023010a0aa42c9856b003205dc185807309c2506418d823f0646098c18b41c58416183416484690ad600541858073038a18fc19d82f7200e22ac8f783230dde44c49a78897225e1bdc221432d811e11a4239912c84c7098c3d3424388d211cc196912d059211a400a830b00e6006419c824321ba0cee15485190ad647b4105913104922fbc3c386f722664d3c8974249932a401a121c2c908d2008c04282a90a32164c2c885850ad600540b8830b00e600643b9833d04864374191934f272a1d6c12483d1018d0ce62348023010a0aa428c85930ad60c2c039801909c2506418d823f272a0c8c86e432d88d24262039c17102b6064c2898cb919764fec039808e861705c41858193197250e2185c30b00324374238830b007244b41968fdf02d60aa4122846f19fe0c8a196c171061611c4896803900320404b7e820f18aa0c8e3c39132861700e402f8465011d0c169c68711055d0be62b5864f05e705c430b42f19fbe3f6c2238fe485db2dbc2748b7685d7056c14f80071481084e0b880570596084a16ec05705962c9a16ac28502e21dea169caf516dd02d605a910521fe112c88840b5816a448c223913c816b1114228912c804702d40114295852a008a096c12d00450b461d680228333066401142c98a0a008a15dc2bb00450b1e1ad8022858b173401142bf8a52) (ReplayFast.packedGroup 6 0x1fe14283d105060e5411f91d113d101f623b808e80ef05440cd4071808a0ad440d8236809f0064253404187561d72012d3df062d007ea5794b1181e1dd40b6401d8c02604200cc2b9039a0064196801d05ba084c12281170a11007600c8251003a056c0e681930a26119c2368025008a1cb40f2401d80320cb403e801f003a0d7c1b2828d04a205c405381b9075e013c159812d07ba028a00fc11303b1007600c832d00fa05ec08980190082193c329832d04a20a3400f807700fa05dc096944d003901060968019003e0cb433e86270be601f40bc813b0b820944146807702ee1ddc00ec01d038d007e196828d04a2007c09686d0803f04b400c832d051a01f40bd801f0a321acc0dc832d007602e40bf846b23ca031a00fc26700320cb403e817b016605c40dc803b24d6060200cc07100820ebc09680a7010a5b240dc809b2f4a07640b596bb0032286c0e68251003e02cc0b8808900fe0b9c63183cf0cb2168c083407f84a20cb4041813b00fd007e00f842102e2056c0e6851327820ac40b58494808303041af804081830734060817902f602cc12881710eb206e4027812d022649ac0c080fd02d903060608179027205ec07a89a4818357840bc813b02f6504c0b6855d264a010c3f6841e8167162400181ca81430284196801304b22b6414c8abd04c20302050c0b3002a0cb405082fb075e0f9c1e681450ef217542e58707203102865b783c506a202cc00a80a704b62404118873b2b8e063405040d78e8a0e9c12640c185462aba059c32d152202cc0c680c08167035c0ac813f065a02ca06bc0d702b22e7206bc0c1078a0cb406b80c1002a064c2d840d7a39e0d4454840c1827e2dba059c5cb16de2a44050c35102120e8c5ce409f8602060a019c0150a11000e1c68002802b06cc10b81b3002a027c01992350142037c14240a1822200549da800f24d900ce04f80a1006603bc38e8278813f0284019809f01de1c7400a80a10066070404fc09f0366005405380b30b2e05c447f40b3802a000204fc0c1013e03e42c58585014200cc0d98015065a02cc0cc871d01de48d4142985f00ca4afc8db40c1813e028401981b3002a03042898535039e1c740a040c1818203740ad80d681bb003c0ad809f014200cc00a858b02e202a429e80dd320e070206ec0ef087204843d98c3a8183056c0508033002a030406b8171015210ec0e040d7802a09a2060c0150a2610ec19880ee813f06cc01980a101ae0374196811105b604a406087d72df2027c1e88283062216fa094c0d7036600cc05080dd05b6044400a8285147e167c07740dd802a1c4c3738a2d01dd035e019811102e9033691082872bca0e2c05c8182817f0a9498181ee814300cc0d98111002a0cb406682250eda106c01085f1014214cc05f81710362035c93581be81af0e341c38111014e15dc0cc859714ce0a1a05fc0331202037400a832d0222004c51c81b30eda008405080cd27e6029c2bb92e302fe5e9400192f901ae1e8412e40a1819a09ac0ca824f02e900ce019832d002a024c0d98111014209b2019c1b3065a005455286570222004c01980390252106c04689010c5e1c0c02d860f063a1e04325403383660cb400a8aa50cae044408d81c3120200cc04682410292610c05f42418ef207ce3b383228067005419681b3154a195c08d8033017d070e0d9832d002a2a9432b811b03865cc405fc0cb017d070e00a832d041e05c40498657137204440ea805b13ce0a1407f82bf0c2e15ac372871506161b6c3308a4f0eb2094a0d9c2490482627c0e18015065a044400981b3031a0a641a88b43074627740de8751041e172a0d9c015065a044412480a70482627c1dc81b300ba017c0f980c516de2ccc7ce90c308461c4c2e58129023509260f98015065a04440098075018a3a4a120c13f03e600541968111002601d4062824101263a62120c3af027e0f9c1c881b903b200ec04a81f3002a0cb4088801300ea03140888015065a3a64c21822901e201547dc8fa1088e3e620f9c0d503e604fc83d41f3802a0cb406a8111002601d4c4f8bb9066e070c42a83a3078a1d441ec8915131a599c0808513053d04a61078128826f080c124855481c70054196819501c6004c1209275141660cc060927881c7038c0c6834b168d038e62480d1002a038c1209275026d038e62481f3002a1d6408586dd01c63d020f9c2ff03e504de0c6813683e70054c4e832d06ea19e400a80a50e4206fc1c38389032a07cc1b792a5293a0ca499d93ac83e7029419683750cf20dbc00a83d103a65a2437381bf032a0e241c580ff129e0d0413a87d7065204949a381f3258215521a0c0871499029619683750cf20dbc00a81bf01a231241c4838707160d0438689ad068606241209275018a57e419c80a506661f3c040855486870cb41ba81bf07160dbc4d68195002a300493c4341802a03da19dc4e510a90ce6afc960d0ee90cde1a88bb886670a4c90d806906510cc638e81c084bb1de43b3825c862f0c5c82c4073937201ca157c2af12110cbe04785d90aa90cb6159813f094d0c963bc86550eea0f4499d431b8ef219543ba8735063d0bfe053823285f7029c09f825a85eb025c0e542ef85de13745cd84f305df2e442748b8885b313dc10442af8a2a1cb4991428b94e602e40ca411f8222047a136c221154a)))) (q (q (ReplayFast.packedGroup 6 0x19e421c808e804f05c41fa8145061a0c1c18a8027014601a405b80a900fa4fcc08381158cf2006a083c171120203fe17780cc8123024414240cd8ece451205bc17104ea009c0a2831500d2004c18885830b1603dc00a850908da14f43118091050a05c4480907b0266270a034c171028a0c341838315004e01a4051c1710ca20cca034c02702e205141888275017a00c62c68583006202a40348717148e12fc05b989e80d306ac05482850146109a018c0f7002a49fc142811e804f05c40138031081652840898554804f05c41fa8583004e02a42aa806910ee4be40664027806205c40a28315004e1e0a018c1710b06162c29f803101dd009e009853b01fe155400a95ad004d03fe0b883f50c5e106c23080f681cf039c83d40f3a26e041c8bb40f182e2093a013c58314e6082c1fd80271fd9039e80b81551e1503961fd86d122d9035e0b8858307ea527440d80cd802e0a2a05fc18d05d902e63b3806a815f11a40e5409f8dd6183a035c77900d641e408d814f0b9604ac023819b16d24f4c06b8b4480d700640a287792029006e094821700350156bcb881a807f1f6c1bc80f31ef1006e094832d014e050401f8093003601ac11c8055002a04dc04f924300f9006e0508141007e138c1968093002a0ef41da80af026e490c00d81c504860c0405f8900815f050401f832d0126029c04f812880d7050405398f100d5027e0028015026e0be403e8303246a01940b88a47015d01ae196803f012605040508015026e490c00d832f013d00fe0728129014e00fc03580b90466485c90e93ff0c0501ae05c803f02520cb4034843500d610cc02880e507a20c6c35240b9807e05040538129065a0dcc1e880b900d610cc2bb80e681730cb41b98375076a04a401f8141014e08cc1e880c9014e09d41fa814325f20c441408017031608e405c403f807e022e00a80f6807f0bfc1968141002604a400a808b022a01f42aa83d10e2203fc01f8a79019a077403698053092045a01fd85f007e49e2066c12902820bfc08a83d1002a022c2aa871101fe01f4196801314f2052406684930fae03c40a34149865a05040098129040a043c11f8763022d03fe196827507ea0b6c97c80cc81170cb4bb382ff025204541e8808b0e220a1cb30838b2e85022e17f8115065a5d9c0a080a7025200545db94650116003c07f81492d9104561968114828f5a5c1ba414182520984c45413f802a092a08ac37303fa045209dc15b0a2607a209ccb3309ae0a445b6812da3262c72094c01501ee04fcc484117802a0cb4b4b8375068e155a089c0a900b103f610482d925d503c601f872281c3144c0a680750cca083c1098f0081930f4490d921d0bfe0e544f440b5a93a076204ac4c520e9024606391f107a219ca033c27331fd012e90b82930ad10126a568778806700b423480f6805b013c01980f7009600b4024907d154a02d2024c015009100b602580f700a600cc80b814d01260244033821d005a053404981ed012a22cc02f9731019241f481e902f210e17d479c40c9829e038479340958d5a053c07e8fe0805b00d4078802d001102460a6804b01ee014c0199017012200d407882c102ae1ab2048c095202d012e0199017009602440a680930452025604a815302ae3f5204ac6e12089024609480f6809700cc027804b012608a407b8015012a15ca025c033009e024c114804b044e00d407b80f1324a024400a8053202e0254064815720aa418c81e8f7d205e650417482a7118d032682280d51f25014e02980f680cf013c111809280a70acc0198039324a02340498015034a12c40dc81bf070e0e2cb1e811e80931994104403380660bac1668113059e3c2a019c001202e045c1388f0b22ca113c89b806722ee00cc25284af096248d40248f5b218e080402988070ffe069c06490a11f6e075c14d886280cf3c2c22791370002019a08bc015022e10840e08129134e4f8402198c7056204e406e4129822e005409681290273041c1659176825b005416e41299202046e00c8258822f005415491368227490cc83800503ea631a088c5592439041e2a6901681eb016419393df04e1037e01d854b03d65af205ac0d51f7102c60588224806301a497c4029812600241148221005249fc01883cf2f9100c600480930442089c0ce92330b960024165836d114207ec34e876712460a9cca091348053024c00482270052004c0b981a1077202dc9254029833a024c004804b04520ba4480809300120884113822903da051405a9007200a3ffc7fd8ffd088a1094018861f2012037c40387ff09f600a4b1f900f1e52091c259984281bf024c0f6949902fa099447e40b5805e2402058c4b1037e06541da81df03c50166480805912022a44211913680b341ec89b842301e900262e580090b0d00be0958b59055a097a004c009016a005415c80de80130164077814d020e024c01782f1029e02c402d808d0012051c178814d029e02c4083802f06b20d7418c81f280b303bc027939100b2046c06a85868213145c9fd410782ba0bc207ecfdd088e3faa07ac18d16dd037e12c857281bb24040da82b48183108c05040b38ece204c10d81532989028e06280b712e9026e50583c30511020e0f688472832020a047c22d03f6131c3b39134811341c483a86fd20c902162e581d11385020e45082070c95) (q (ReplayFast.packedGroup 6 0x460b8843f0022005c0548303005201f200bc01101ee56ac0d24011802a056407b400d800a004400681592d7e307c3d9400d800a00340088015003619e4012801701a209542c18a732a0a040400d8bcd0cf200540b88901005e0a4c1178081026218f4142810b06763eca017c0d12d52262200bc005001a004400a801b0cf205c400b89890aaa2edcb54862b083e020429180a4802f0014008800d002a006c33c8025005e1c34019817112020a4c14280168067006c33c80a1002a05c401f829305aa0d6439889192616118a017c08b002100962c187d730be46dcb5497aa802300340028171004a00440cb95ad18925aa44c49607005e1b240198051084d00ce1498197189219440b1827c805f0014b548989032e05c448082ef005e00cc32d80cc806705c42c5921b1112282c4818484805f05c442197a52435004600680fb00220ef41dc86d08023160c00680fb041602a4012800502e224040df80112d7e571c4e795d928fa282c0cf921b01e5004601d800502e22404a8294af181e1dd4008835925da282c90d809e804b00340b8890106ea009405480fb2d7e0134a578c0f13a50096002800d06ea0ed40df96a903f204741b98171032e068c2c097670b360fbc9a8938101220212008c1711202051480b802f0ae500360068171028a0c440028011004a00cc1ac81f905c2015406183348067001400680250b0605c41fa931125da29cc0f380f0804b001400680110b0605c41fa9311028a0c5413a89010b1a162c0548197003619e41ac875925da1c2c53980f1081a01cc3988017851e02840c6813880235abc4e7400d800a05c4480858d0b06003407d840f097212fc0568011002e1f2cad683bd2d5e25841fb812514160dbc1ba823d2bb247c43eb921b23c6052c11680bf0341005e002817112020564147801b000a160c00b80810c7a1d64012810b20ed0096960801a802f006c0b889010c720404a828017004a066c0aa8359004f042c7834025a01203a4752401782e2240431c95051d663fcc83b807706b2042a008c1e7001b004c0b88901001a005405480e7006611cc079907b25520b4497d400d801a006c1ba82ef009a5abc3e5906e801b003400281711202162c01283590022065c05086790e42005c1c594a926764eb4572804b011d005e05081710b1e160c0c381bf1416037c2bc8056802305c4c17849d077a2584af5801700222624ae6921a804b0034009800502e224042c5877906de07e41da82e505ae5abc080810d05c206fcb6f819b004a05c43bc858b202e1f2c33c87210af201c42db402581025e94b3b83d32c961acc01e400d800a160c06287d730be46dc95f809925c6018c145800d07720b84b3b400582e224042c685830b16001465d8561004a009c021801b014219e4040822300a624ec2bc872101ae07fc9e9836f00b24cc407189ab20ca1374590405982e2041402bd33b275a023a029c025000a05c42c58053293a5e0c06b4053804a0014021801b0102163402986f107e20a82029c0050086009401380f70036020433c81711202160c0ac81ff00a60ce423a92c10295014e0b885830b160f8c163921b0a7a17ec17281f08087009c01280050b06162c65d85610b1a03dc0cb813d05de010c18297a3010208a41b780d7032e41940b892fb077a130c09785748087162c2c1858d004e03dc0128197027a0bbc00281711202163c9b387ab0a7a4c8c232949d045a1de4187830925fe15dc10a4027804a00142c1858b197605c44808015015211a407d846f058a14f4a4e83e90b7a0b940408027021e08eca5888430d9a4d1c0b74027821e08ecabe80e4804b00140b893df022600140b893df27de2a9409a80d50049001e27181c4800b009c00280a9005a00140548027008500160028007004e080c029840b002606a40b8849880a705c448082570aaa05c421c88631202014c00d89b90fca033a029c55502e24f1c101819701fa47046244005800e009c0b8858f0b1a160c2c587790e060c4c187830900a61554101811129ee196c407800f000a102c9a380132646015c00d83590036163c02c8a5d1c3d0166050801b0afa016407196bd15f21c8202cd06509923dd202bc1710aaa196c9a392a90aaa05c42c7819700a20852029c1710b06162c02994f70cb611849a3853c80a705c4054802700b2010e07d80e70025001e01381710b06162c003801500a6010c9f4864f263e14f2029c01508ce0aa2021c0a902e203cc4804007831e05c402189831202009c003822d00fa1894062805307820bbc05e805724fe01fa029c3d10b1e006c10f8ae506520e5417e400782e2010c4c1807d018a009c4808779055e193c17b831328e21dd439480690036028433c80c103da014c38b8711000e138c76091272166186403c406982e2193c3ba86010ef20c4c9f48625255247d4c02840b0d9e0bbc4b087cb228d010e331832b02e224042c1858b00d21de438193e9062614f402192a923ea0a1420582ef1f46098c5dc404382e201a4157858b0b064fa429e80430ef20c4c013801b0cf253dc180806d021e0ada034c02702e2240403480750026028c11680bd05b1028e2c1858b05523cec051853c80eb05c4480802700d2160c2c5807505523cec29e80ff014716340fb936703cd01d6116807d05de102c03a890e80d305c400d80a10cde) (ReplayFast.packedGroup 6 0x7c0528277069643ba002c00d002a06d4004814d0036056c00280dd00aa00441e6801d004600a408080350a8e5ba4007805f075e06e4692806700a6058405b966102de0c2423980032d9251dc04140298012006c00a89cd00cd008e02e94650a8e00e42a1401d8022007452f805d0245006e006801b03b100765ee8010803705340068015036a00244c888a9006a151cb74946500be297c008856b051a0bcc04880230036025404c86a901123ec200ac00d029a0054014801d005a001401588a9006a51940238a5f2ec900ae0a68029005a001400a801d001a00ac40f8631096e5d92016c01d001a00b409081d8805b00b40068015103e26843f6402d801a00741d5801502ca00bc2a7809922e10076006808b02ca00340148015003a0534002872d187626843bb4029802a00a4380802b808e0032014c00d002a1de4396939b016a297a00ed5d900510056006814d005600441e68015003a206c02a949d057a0d7419081db131612dcbf18758803b0054006802b002201ec0238758802b0034015801102b6005403d804703b206e400e8067000614d41a48070802b00240a6881b293a0054084402b801200ac0f7846900cd00ae0158009005a15ac52b80ae805b00340a6805b245a0762015c00d079a00ac8cc87588057002400681c902ca0bd43148469008a1cbc606875a80531d64a3e83b102ca0b2200bc4f709c600a2004c14d001a005c1078011029a005c107819d012600341ae803711820534049805d0442023401c8008803326840084017829a024c006804703720834019919b2896125c1b1838f0082005c2c3809900da1ac200bc0a90142638a00ac46f00cd003600c807307b600645b6800d002a00ac22e80170042285a015c01527a6240400c8073001a1e4c5a3891116b2005c031829d1665005e1a78072801b0064034805700322de4039801503ce00340168901024e154c00b4019802a4f4c04f8021011d005600c81bd00560634156801500ed00ae00c8069232600ac0a6818d03c201fa015c01900ae41ea00cc03f00e6078401f80bb0032010c599804d005602cc3c9806316b20f2411c82e300e62db48fe81ad232e02ac3d2860901021a644458b6e805700fc05d801900862ccc02683b7005663bcb3b4043942a2db201fc08f017600641db8793012e181c0c6804d037a02ec00c83b7012e053403c82ad00d60164baf87690b96027c01f82e323fa06b448980ab2cee1e9435a86090086075404083490456057c83c8671010901360de8019017655f4ae386970e7602f402680bf078a030403cc2ad00f103061a895c70e760ab43b4892f0b8e00a205fcb6d00e616842798b59067e1da41e48103180a24bc08088b70af625e2026d5c70e9a55f431483b70f26302c031804d0e7102f605d808f1431006605d8793012e053462495ad003260ccc7080f914de122c03840bb8176023c496809e817702ec5998291025902ee039892d03c102e603680990af9018603080ba800b001409d400d801a0382058c0050161007e006801e816f0034097404d801a0132059c00d0b8902b60028cf48153003435e40a5801a0fea051c0050ba5028600681b6813f00344674099801a074204ac00d181d02460028916811f0034536408b800a0862044c00d12450216002833c80ff003497d407d801a1b4203cc00d16cd01de0068bb080eb00345a04073801a2dda038c0050b2d01b600680c680d700345c8405994e20162003c00d16ce2d7c5ae800716d101a60068b6f16f22ddc0038b6c8067013c0199282800f1b642e38481000e136a025c00d000a029c2bb81d903720ebc1e783e12f5200ec920839b05be47c48f78691024a00843ab9867058614e4bd281e52e86012c18380c880cf00140c4406384f6008202cc3ff2095015e00687ca80a700140c84051843e019a026c0970309012e3bf80ee80870034108401b803634a201fc01b023100f600d83b280330064c17403381b2036a018c15b03fd00be04b8660805302845cd402580361a0a00cc2950565005e9e98b46802b0d444ee400d800a04fa003c0cb10a500160028171001a01ac1e689a1000e001400c83af07ce02a406a80ed31665d9c7d1400d8ece0032008c6d300d500360b885ca800f05c42e58171000a02e400380d30009001e00380a920f5001e002800d002205c4093876720f24aa43818007002a2e6c83a808903a24e0446184d0802b05c43b390792552419483a8095099241644078f74802300140b880b8801b001400c81711fe609d4c53800502e202d2003c17111d100160b882b902e224040068005002255b446c87f7031a0d443a8839d01d6059c0b44005801a001c00a8005002206341a8903e802300340038015002624945f2400d9516001c050801b002a05c4480800d09c6137408a8b6d124a08d458e8b7905220ea459980b304fe06f2006c171120200543b38005228a1de40068011018a2ee41698fa68023006c0b895cb135a09d438f400d8ece00548a286d70b6a028400d80150ece05c43bc93ad064a4cec396873503a60c7c093826f022a450a003c17112021d9c0038b6f16ee0bb436c82ba800f2aac0b889010ece41e43bc92a90232233cc038a6c800b05c4002800d1202004400b80150142001c1938302802f05c400281970f96142407a802d0d861a0c10f82750061))) (q (ReplayFast.packedGroup 3 0x1c002800925be00c4030869880070534003800d037200ec2fc80a701160594002828d0396000c038804b013a02e453480a325da540c0f740078116172c006801102ca040400381af02c20aac14b802100e90026006808b02ca00143ac8026800f00340458011079a172c0b28101000a01bc1d7801903760f840b098b10d7635940288698800b001c00e801b001e00240028087029a4bb42fc80a7015a072a003c00d003a002400d8005010200540da83630372043414689a10f22029403e8007067e43ba00ec1d90019006e00280190019003e033800908e60054002800d08de0794008835d02da03ec0da81af0092) (q (ReplayFast.packedGroup 2 0x22c0dc8165000a0534005804b017100060008121001a52b4008806f000a05341468523002e000c0628065289600f401280ef01623bda001c0050d310006006808b02ca00140a68007014e0ebc0dc803b0bf2000c0008071013a002493596c9032612ac2548759013500260018001001a06e401d83af00de) (ReplayFast.packedGroup 1 0x2000c002804f1515001600082a3009e004c8c98a828007046c000c00d03b20034002806f1aca001434c8001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39195 : (runProg 6 (evenMask 217) (s39195,get4 s39195 0) p39195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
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
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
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
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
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
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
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
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h24 h44 h60 h63 h64 h78 h79 h80 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s39195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7351,(R u1 Z3 1)⟩,⟨Z999,Z4506,Z999,Z999⟩,⟨Z1725,Z5375,Z1725,Z1725⟩,⟨(R u113 Z2515 113),Z6416,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z177,Z3756,(R Z7480 u80 80),Z177⟩,⟨(R Z1195 u88 88),(R (R Z4921 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z1873 45),Z5528,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2678 u124 124),(R Z6716 u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z459,Z4099,Z7738,Z459⟩,⟨Z1382,(R (R Z5195 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2070,(R Z5717 u103 103),Z2070,Z2070⟩,⟨(R u24 Z2850 24),(R (R Z6863 u44 44) u108 108),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u78 Z715 78),Z4306,(R Z7847 u64 64),(R u78 Z715 78)⟩,⟨(R u29 Z1477 29),(R (R Z5271 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6072,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u60 Z3054 60),(R Z7094 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R Z7402 u80 80),(R u65 Z34 65)⟩,⟨Z1025,Z4539,Z1025,Z1025⟩,⟨Z1765,Z5410,Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6524,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,(R (R (R Z7551 u44 44) u64 64) u108 108),(R u65 Z233 65)⟩,⟨(R u24 Z1214 24),Z4941,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1949,Z5552,Z1949,Z1949⟩,⟨Z2749,(R Z6764 u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4203 u15 15) u79 79),(R Z7762 u64 64),(R u78 Z504 78)⟩,⟨Z1408,(R (R Z5213 u15 15) u79 79),Z1408,Z1408⟩,⟨Z2136,(R Z5766 u103 103),Z2136,Z2136⟩,⟨(R Z2889 u88 88),Z6893,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z883,(R Z4340 u103 103),Z883,Z883⟩,⟨(R u29 Z1502 29),(R (R Z5293 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),(R (R Z6144 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7144 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R (R (R Z7437 u44 44) u80 80) u108 108),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),Z4595,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),Z5444,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),Z6580,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3866,(R (R Z7613 u44 44) u108 108),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1299 93),Z4973,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1975,Z5603,Z1975,Z1975⟩,⟨Z2775,Z6798,Z2775,Z2775⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4226 u15 15) u79 79),(R (R Z7799 u44 44) u108 108),(R Z559 u79 79)⟩,⟨Z1424,(R (R Z5231 u15 15) u79 79),Z1424,Z1424⟩,⟨(R Z2185 u108 108),(R Z5830 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2956,Z6989,Z2956,Z2956⟩⟩,⟨⟨Z933,Z4386,Z933,Z933⟩,⟨(R u29 Z1554 29),Z5322,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6260,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3304,(R Z7169 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,(R Z7458 u80 80),(R u65 Z125 65)⟩,⟨Z1146,(R Z4643 u103 103),Z1146,Z1146⟩,⟨Z1845,Z5476,Z1845,Z1845⟩,⟨Z2626,(R (R Z6644 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u24 (R u8 Z367 8) 24),(R (R Z4054 u15 15) u79 79),(R (R Z7705 u44 44) u108 108),(R u24 (R u8 Z367 8) 24)⟩,⟨Z1347,(R Z5013 u103 103),Z1347,Z1347⟩,⟨Z2036,Z5659,Z2036,Z2036⟩,⟨(R u63 Z2807 63),Z6837,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z582,Z4258,(R (R Z7820 u44 44) u108 108),Z582⟩,⟨Z1447,(R (R Z5251 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2233,Z6000,Z2233,Z2233⟩,⟨Z2999,Z7055,Z2999,Z2999⟩⟩,⟨⟨Z981,Z4434,Z981,Z981⟩,⟨(R (R Z1653 u80 80) u88 88),Z5350,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6340 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3339,(R Z7264 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R (R Z7370 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z1003,Z4518,Z1003,Z1003⟩,⟨Z1737,(R Z5382 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2519 113),Z6432,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z187,Z3761,(R (R Z7487 u64 64) u80 80),Z187⟩,⟨(R Z1199 u88 88),(R (R Z4925 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5534 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),Z6726,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z488,Z4116,Z7743,Z488⟩,⟨Z1390,(R (R Z5199 u15 15) u79 79),Z1390,Z1390⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5725 u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u24 Z2859 24),(R (R Z6867 u44 44) u108 108),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4318,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1485 93),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z6088,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7105,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R Z7406 u80 80),(R u1 Z41 1)⟩,⟨Z1035,Z4554,Z1035,Z1035⟩,⟨Z1787,Z5421,Z1787,Z1787⟩,⟨(R u113 Z2553 113),Z6540,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3821,(R (R Z7581 u44 44) u108 108),(R u8 Z263 8)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4953,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1957,(R Z5561 u103 103),Z1957,Z1957⟩,⟨Z2755,(R Z6778 u64 64),Z2755,Z2755⟩⟩,⟨⟨Z515,(R (R Z4210 u15 15) u79 79),Z7773,Z515⟩,⟨Z1412,(R (R Z5217 u15 15) u79 79),Z1412,Z1412⟩,⟨(R Z2158 u44 44),(R Z5791 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2893,(R (R Z6925 u44 44) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z907,Z4355,Z907,Z907⟩,⟨(R u29 Z1509 29),(R (R Z5299 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),Z6160,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3198,Z7149,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R Z7445 u80 80),(R u1 Z90 1)⟩,⟨(R u24 Z1107 24),Z4606,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1822,Z5454,Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z6596,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3875,(R Z7622 u64 64),(R u8 Z354 8)⟩,⟨Z1322,Z4979,Z1322,Z1322⟩,⟨Z1987,Z5610,Z1987,Z1987⟩,⟨Z2780,Z6807,Z2780,Z2780⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4232 u15 15) u79 79),Z7803,(R Z563 u79 79)⟩,⟨(R u60 Z1428 60),(R (R Z5237 u15 15) u79 79),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2189,Z5853,Z2189,Z2189⟩,⟨Z2965,Z7001,Z2965,Z2965⟩⟩,⟨⟨Z957,Z4403,Z957,Z957⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5329,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2409 109),Z6284,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7177,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R Z7463 u80 80),(R u65 Z129 65)⟩,⟨(R u24 Z1154 24),Z4659,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1851,Z5489,Z1851,Z1851⟩,⟨(R u60 Z2648 60),Z6660,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u8 Z371 8),Z4071,Z7710,(R u8 Z371 8)⟩,⟨Z1353,Z5025,Z1353,Z1353⟩,⟨(R u8 Z2040 8),(R Z5672 u103 103),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6843,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4266,(R (R Z7824 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1456,(R (R Z5256 u15 15) u79 79),Z1456,Z1456⟩,⟨(R Z2238 u108 108),Z6012,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7068 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z986,Z4442,Z986,Z986⟩,⟨(R (R Z1657 u80 80) u88 88),Z5356,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6360,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3357,(R (R (R Z7277 u44 44) u64 64) u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R (R Z7379 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u24 Z1007 24),(R Z4523 u103 103),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1752,Z5388,Z1752,Z1752⟩,⟨(R u49 Z2524 49),(R Z6448 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z191,Z3765,(R Z7500 u64 64),Z191⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R (R Z4929 u15 15) u79 79) u103 103),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1936,Z5538,Z1936,Z1936⟩,⟨(R u113 Z2720 113),Z6740,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z495,(R (R Z4194 u15 15) u79 79),(R (R Z7748 u44 44) u108 108),Z495⟩,⟨Z1394,(R (R Z5203 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u45 Z2084 45),Z5738,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2871,(R Z6873 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z796,Z4326,Z796,Z796⟩,⟨(R u93 Z1490 93),(R (R Z5281 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6108,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7126,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R Z7412 u80 80),(R u1 Z45 1)⟩,⟨Z1039,(R Z4560 u103 103),Z1039,Z1039⟩,⟨Z1799,Z5425,Z1799,Z1799⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3830,(R Z7596 u64 64),(R u78 Z290 78)⟩,⟨Z1254,Z4961,Z1254,Z1254⟩,⟨Z1963,Z5573,Z1963,Z1963⟩,⟨Z2764,(R Z6785 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R Z538 u15 15),(R (R Z4215 u15 15) u79 79),(R (R Z7778 u44 44) u108 108),(R Z538 u15 15)⟩,⟨Z1416,(R (R Z5223 u15 15) u79 79),Z1416,Z1416⟩,⟨Z2170,Z5797,Z2170,Z2170⟩,⟨(R u113 Z2928 113),(R Z6938 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z922,Z4364,Z922,Z922⟩,⟨(R u93 Z1530 93),(R (R Z5308 u15 15) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2361 109),Z6184,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3207,(R (R Z7154 u44 44) u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3658,(R Z7449 u80 80),(R u1 Z101 1)⟩,⟨Z1127,Z4615,Z1127,Z1127⟩,⟨Z1830,Z5462,Z1830,Z1830⟩,⟨(R u113 Z2604 113),Z6612,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3879,(R Z7632 u64 64),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1330,Z4991,Z1330,Z1330⟩,⟨Z1999,(R Z5617 u103 103),Z1999,Z1999⟩,⟨Z2784,Z6815,Z2784,Z2784⟩⟩,⟨⟨Z567,(R (R Z4238 u15 15) u79 79),Z7809,Z567⟩,⟨(R u60 Z1432 60),(R (R Z5241 u15 15) u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2211 u44 44),Z5960,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2990,Z7011,Z2990,Z2990⟩⟩,⟨⟨Z962,Z4415,Z962,Z962⟩,⟨(R u93 Z1590 93),Z5335,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2457 u44 44),(R Z6312 u80 80),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R Z7195 u44 44) u80 80) u108 108),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3718,(R (R (R Z7468 u44 44) u80 80) u108 108),(R u8 Z146 8)⟩,⟨Z1167,Z4679,Z1167,Z1167⟩,⟨Z1860,Z5504,Z1860,Z1860⟩,⟨Z2664,Z6680,Z2664,Z2664⟩⟩,⟨⟨Z406,Z4079,(R (R Z7714 u44 44) u108 108),Z406⟩,⟨Z1357,(R Z5031 u103 103),Z1357,Z1357⟩,⟨(R u8 Z2045 8),(R Z5682 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6853,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z605,Z4276,(R (R (R Z7829 u44 44) u64 64) u108 108),Z605⟩,⟨(R Z1463 u124 124),(R (R Z5261 u15 15) u79 79),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2297 45),(R Z6028 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3041,(R Z7073 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z991,Z4451,Z991,Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5363,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6380,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3422,(R Z7299 u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3566,(R Z7397 u64 64),(R u65 Z29 65)⟩,⟨Z1018,Z4534,Z1018,Z1018⟩,⟨Z1760,Z5399,Z1760,Z1760⟩,⟨(R u49 Z2529 49),(R (R Z6508 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R (R Z7532 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z4933 u15 15) u79 79),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1945,Z5546,Z1945,Z1945⟩,⟨Z2736,(R Z6747 u64 64),Z2736,Z2736⟩⟩,⟨⟨Z500,(R (R Z4199 u15 15) u79 79),(R (R Z7752 u44 44) u108 108),Z500⟩,⟨Z1402,(R (R Z5209 u15 15) u79 79),Z1402,Z1402⟩,⟨(R u109 Z2121 109),(R Z5753 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2878,(R Z6882 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4332,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1497 93),(R (R (R Z5287 u15 15) u79 79) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z6128,Z2329,Z2329⟩,⟨Z3158,(R Z7136 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R Z7419 u80 80),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),Z4576,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),Z5433,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),(R Z6568 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3860,Z7607,(R Z296 u72 72)⟩,⟨(R u93 Z1286 93),Z4969,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,Z5589,Z1971,Z1971⟩,⟨Z2771,(R Z6790 u80 80),Z2771,Z2771⟩⟩,⟨⟨Z547,(R (R Z4220 u15 15) u79 79),(R Z7786 u64 64),Z547⟩,⟨(R u60 Z1420 60),(R (R (R Z5227 u15 15) u79 79) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2180,Z5805,Z2180,Z2180⟩,⟨Z2942,(R (R Z6945 u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z927,Z4376,Z927,Z927⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5317,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6216,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7162 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R (R (R Z7454 u44 44) u80 80) u108 108),(R u65 Z115 65)⟩,⟨(R Z1142 u88 88),(R Z4627 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1839 u44 44),Z5469,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2614 113),(R Z6628 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3883,(R Z7696 u64 64),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1341,(R Z5004 u103 103),Z1341,Z1341⟩,⟨Z2032,Z5632,Z2032,Z2032⟩,⟨(R u63 Z2795 63),Z6831,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z573,(R (R Z4247 u15 15) u79 79),(R Z7816 u64 64),Z573⟩,⟨Z1441,(R (R Z5247 u15 15) u79 79),Z1441,Z1441⟩,⟨Z2229,Z5980,Z2229,Z2229⟩,⟨(R Z2995 u124 124),(R (R Z7017 u44 44) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z970,Z4426,Z970,Z970⟩,⟨(R u24 Z1623 24),Z5341,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R (R Z6324 u44 44) u80 80) u108 108),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3320,(R Z7247 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z161,Z3733,(R (R (R Z7472 u44 44) u80 80) u108 108),Z161⟩,⟨Z1191,Z4703,Z1191,Z1191⟩,⟨Z1867,Z5522,Z1867,Z1867⟩,⟨Z2673,(R Z6700 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z441 65),Z4088,(R Z7722 u64 64),(R u65 Z441 65)⟩,⟨Z1368,Z5047,Z1368,Z1368⟩,⟨(R u8 Z2050 8),Z5700,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2843,Z6858,Z2843,Z2843⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4286,Z7833,(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1469 29),(R (R Z5266 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2302 45),Z6052,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7078 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z995 24),Z4464,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5369,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z6396,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3437,(R (R Z7306 u64 64) u80 80),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R Z7352 u64 64),(R u1 Z18 1)⟩,⟨(R u24 Z1000 24),Z4508,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1733,Z5376,Z1733,Z1733⟩,⟨(R u113 Z2516 113),Z6420,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z181,Z3758,(R (R Z7482 u64 64) u80 80),Z181⟩,⟨(R Z1196 u88 88),(R (R Z4922 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z1879 45),Z5530,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2679 u124 124),Z6720,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z475,Z4103,(R Z7740 u64 64),Z475⟩,⟨Z1383,(R (R Z5196 u15 15) u79 79),Z1383,Z1383⟩,⟨Z2073,Z5718,Z2073,Z2073⟩,⟨Z2852,(R (R Z6864 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4308,Z7849,(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1478 29),(R (R Z5272 u15 15) u79 79),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2313 109),(R (R Z6076 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3056 60),Z7096,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R Z7403 u80 80),(R u1 Z37 1)⟩,⟨Z1029,Z4540,Z1029,Z1029⟩,⟨Z1770,Z5413,Z1770,Z1770⟩,⟨(R u113 Z2550 113),Z6528,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,Z7552,(R u65 Z239 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4947,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1950,Z5554,Z1950,Z1950⟩,⟨Z2750,Z6768,Z2750,Z2750⟩⟩,⟨⟨Z505,(R (R Z4206 u15 15) u79 79),(R (R Z7769 u44 44) u108 108),Z505⟩,⟨Z1409,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1409,Z1409⟩,⟨Z2144,Z5772,Z2144,Z2144⟩,⟨(R Z2890 u88 88),(R (R Z6894 u44 44) u108 108),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z894,Z4350,Z894,Z894⟩,⟨(R u29 Z1504 29),(R (R Z5294 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),Z6148,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3183 u61 61),(R (R Z7145 u44 44) u108 108),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R Z7441 u80 80),(R u65 Z70 65)⟩,⟨(R u93 Z1088 93),Z4596,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1818,Z5445,Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z6584,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3868,(R (R Z7614 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1304,Z4974,Z1304,Z1304⟩,⟨Z1976,Z5604,Z1976,Z1976⟩,⟨Z2776,(R (R Z6799 u44 44) u108 108),Z2776,Z2776⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4227 u15 15) u79 79),(R (R Z7800 u44 44) u108 108),(R Z560 u79 79)⟩,⟨Z1425,(R (R Z5233 u15 15) u79 79),Z1425,Z1425⟩,⟨(R Z2186 u108 108),Z5843,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z2958 60),Z6990,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z934,Z4388,Z934,Z934⟩,⟨(R u29 Z1555 29),Z5323,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2393 45),(R (R Z6268 u44 44) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3305,Z7170,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R (R Z7460 u64 64) u80 80),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),(R Z4644 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1847,Z5477,Z1847,Z1847⟩,⟨Z2628,(R (R Z6648 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z368 8),(R (R Z4055 u15 15) u79 79),Z7706,(R u8 Z368 8)⟩,⟨Z1348,Z5017,Z1348,Z1348⟩,⟨(R u8 Z2037 8),Z5663,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2810,(R Z6838 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R Z587 u44 44),Z4260,(R (R Z7821 u44 44) u108 108),(R Z587 u44 44)⟩,⟨Z1450,(R (R Z5252 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2235,(R (R Z6001 u44 44) u108 108),Z2235,Z2235⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7057,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z983,Z4435,Z983,Z983⟩,⟨(R Z1654 u88 88),Z5352,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6344 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3341,(R (R Z7265 u44 44) u108 108),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7375,(R u65 Z22 65)⟩,⟨Z1004,Z4519,Z1004,Z1004⟩,⟨Z1749,Z5383,Z1749,Z1749⟩,⟨(R u113 Z2521 113),Z6436,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3762,Z7490,(R Z188 u72 72)⟩,⟨Z1200,(R (R Z4926 u15 15) u79 79),Z1200,Z1200⟩,⟨(R Z1920 u103 103),Z5535,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),(R Z6733 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z489,(R (R Z4190 u15 15) u79 79),Z7744,Z489⟩,⟨Z1391,(R (R (R Z5200 u15 15) u79 79) u103 103),Z1391,Z1391⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5727 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2867,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4320,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1486 93),(R (R Z5278 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6092,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7106 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R Z7407 u80 80),(R u1 Z42 1)⟩,⟨(R Z1036 u88 88),Z4556,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1788,Z5422,Z1788,Z1788⟩,⟨(R u113 Z2554 113),(R (R Z6541 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3823,Z7582,(R u78 Z281 78)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4955,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1960,(R Z5562 u103 103),Z1960,Z1960⟩,⟨Z2757,(R Z6779 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z522,(R (R Z4211 u15 15) u79 79),(R Z7775 u64 64),Z522⟩,⟨Z1413,(R (R Z5218 u15 15) u79 79),Z1413,Z1413⟩,⟨(R Z2159 u44 44),(R Z5792 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u49 Z2895 49),(R Z6932 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z908,Z4356,Z908,Z908⟩,⟨(R u93 Z1527 93),(R (R Z5301 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),Z6164,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3199,(R Z7151 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3653,(R (R (R Z7446 u44 44) u80 80) u108 108),(R u1 Z91 1)⟩,⟨(R u24 Z1108 24),Z4607,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1824,Z5457,Z1824,Z1824⟩,⟨(R u49 Z2591 49),(R Z6600 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3876,(R Z7629 u64 64),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1323,Z4980,Z1323,Z1323⟩,⟨Z1989,Z5612,Z1989,Z1989⟩,⟨Z2781,Z6810,Z2781,Z2781⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4234 u15 15) u79 79),Z7804,(R Z564 u79 79)⟩,⟨(R u60 Z1429 60),(R (R Z5238 u15 15) u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2203,Z5864,Z2203,Z2203⟩,⟨Z2978,(R (R Z7002 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z958,Z4406,Z958,Z958⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5330,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),(R Z6296 u80 80),(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7181 u44 44) u108 108),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R Z7464 u80 80),(R u65 Z130 65)⟩,⟨(R u24 Z1155 24),Z4660,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1854,Z5495,Z1854,Z1854⟩,⟨Z2651,Z6664,Z2651,Z2651⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4072,(R Z7711 u64 64),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1354,Z5027,Z1354,Z1354⟩,⟨Z2041,Z5674,Z2041,Z2041⟩,⟨(R Z2835 u127 127),Z6845,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z593,Z4268,(R (R Z7825 u44 44) u108 108),Z593⟩,⟨Z1460,(R (R Z5258 u15 15) u79 79),Z1460,Z1460⟩,⟨(R Z2239 u108 108),Z6016,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3009 60),(R Z7069 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z988,Z4443,Z988,Z988⟩,⟨(R (R Z1658 u80 80) u88 88),Z5357,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),Z6364,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3368,(R Z7282 u64 64),Z3368,Z3368⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R (R Z7380 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u24 Z1008 24),(R Z4524 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1755,(R Z5392 u103 103),Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z6496,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3773,(R (R Z7515 u44 44) u108 108),(R Z192 u72 72)⟩,⟨(R u24 Z1205 24),(R (R Z4930 u15 15) u79 79),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1937,Z5540,Z1937,Z1937⟩,⟨(R u113 Z2726 113),(R (R Z6741 u44 44) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4195 u15 15) u79 79),(R (R Z7749 u44 44) u108 108),(R u78 Z496 78)⟩,⟨Z1395,(R (R Z5204 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u109 Z2110 109),Z5743,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2872,(R Z6877 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u8 Z797 8),Z4327,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u93 Z1492 93),(R (R Z5283 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R Z6112 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7127 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R Z7415 u80 80),(R u65 Z62 65)⟩,⟨(R Z1040 u88 88),Z4564,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1800,Z5426,Z1800,Z1800⟩,⟨(R u113 Z2558 113),Z6556,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3854,Z7597,(R u78 Z291 78)⟩,⟨(R u29 Z1255 29),Z4962,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1966,Z5577,Z1966,Z1966⟩,⟨Z2768,(R (R (R Z6786 u44 44) u80 80) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z541,(R (R Z4216 u15 15) u79 79),(R (R Z7779 u44 44) u108 108),Z541⟩,⟨(R u60 Z1417 60),(R (R Z5224 u15 15) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2171,Z5800,Z2171,Z2171⟩,⟨(R u113 Z2933 113),(R (R (R Z6939 u44 44) u80 80) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z923,Z4370,Z923,Z923⟩,⟨(R u93 Z1531 93),Z5313,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6192,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3208,(R (R Z7155 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3671,(R Z7451 u80 80),(R u1 Z102 1)⟩,⟨Z1131,Z4616,Z1131,Z1131⟩,⟨Z1831,Z5464,Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z6616,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3880,Z7689,(R u8 Z360 8)⟩,⟨Z1333,Z4996,Z1333,Z1333⟩,⟨Z2001,Z5619,Z2001,Z2001⟩,⟨Z2785,Z6816,Z2785,Z2785⟩⟩,⟨⟨Z568,(R (R Z4239 u15 15) u79 79),(R Z7811 u64 64),Z568⟩,⟨(R u60 Z1433 60),(R (R Z5242 u15 15) u79 79),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2212 u44 44),Z5964,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2991,Z7013,Z2991,Z2991⟩⟩,⟨⟨Z967,Z4416,Z967,Z967⟩,⟨(R (R Z1604 u79 79) u127 127),Z5336,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6316 u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨(R Z3316 u124 124),(R Z7199 u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3719,(R (R (R Z7469 u44 44) u80 80) u108 108),(R u8 Z158 8)⟩,⟨Z1186,Z4680,Z1186,Z1186⟩,⟨Z1863,Z5511,Z1863,Z1863⟩,⟨Z2666,(R Z6688 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z408 1),Z4080,(R (R Z7715 u44 44) u108 108),(R u1 Z408 1)⟩,⟨Z1358,(R Z5032 u103 103),Z1358,Z1358⟩,⟨(R u8 Z2046 8),(R Z5683 u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6855 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4277,(R (R Z7830 u44 44) u108 108),(R Z612 u80 80)⟩,⟨(R Z1464 u124 124),(R (R Z5262 u15 15) u79 79),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2298 45),Z6036,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3045,(R Z7074 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z992,Z4454,Z992,Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5364,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6384,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3424,(R (R (R Z7300 u44 44) u80 80) u108 108),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3568,(R Z7398 u80 80),(R u65 Z30 65)⟩,⟨Z1019,Z4535,Z1019,Z1019⟩,⟨Z1761,Z5401,Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z6512,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3795,(R (R Z7546 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u24 Z1210 24),(R (R Z4935 u15 15) u79 79),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1946,Z5547,Z1946,Z1946⟩,⟨Z2742,Z6753,Z2742,Z2742⟩⟩,⟨⟨Z501,(R (R Z4200 u15 15) u79 79),(R (R (R Z7753 u44 44) u64 64) u108 108),Z501⟩,⟨Z1404,(R (R Z5210 u15 15) u79 79),Z1404,Z1404⟩,⟨(R u109 Z2122 109),Z5757,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2880,(R Z6883 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4334,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z5288 u15 15) u79 79) u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2330 45),Z6132,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7137,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R Z7420 u80 80),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z4584,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),Z5434,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2577 49),Z6572,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z3861,Z7608,Z300⟩,⟨(R u93 Z1287 93),Z4970,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,Z5592,Z1972,Z1972⟩,⟨Z2772,(R (R Z6792 u64 64) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z548,(R (R (R Z4222 u15 15) u79 79) u103 103),Z7787,Z548⟩,⟨Z1421,(R (R Z5228 u15 15) u79 79),Z1421,Z1421⟩,⟨Z2182,Z5807,Z2182,Z2182⟩,⟨Z2946,Z6951,Z2946,Z2946⟩⟩,⟨⟨Z930,Z4378,Z930,Z930⟩,⟨(R u93 Z1535 93),Z5318,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2382,Z6224,Z2382,Z2382⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7163,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R Z7455 u80 80),(R u65 Z116 65)⟩,⟨(R Z1143 u88 88),(R Z4628 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1840 u44 44),Z5471,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2615 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z364 8),Z3884,Z7697,(R u8 Z364 8)⟩,⟨Z1343,Z5007,Z1343,Z1343⟩,⟨Z2033,Z5633,Z2033,Z2033⟩,⟨(R u63 Z2796 63),(R (R Z6832 u44 44) u108 108),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z576,(R (R Z4248 u15 15) u79 79),(R Z7817 u64 64),Z576⟩,⟨Z1442,(R (R Z5248 u15 15) u79 79),Z1442,Z1442⟩,⟨Z2230,Z5988,Z2230,Z2230⟩,⟨(R Z2996 u124 124),(R (R (R Z7021 u44 44) u64 64) u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z971,Z4427,Z971,Z971⟩,⟨(R Z1629 u64 64),Z5342,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2469,(R Z6328 u80 80),Z2469,Z2469⟩,⟨Z3331,(R (R Z7250 u44 44) u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z165,Z3735,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z165⟩,⟨Z1192,Z4714,Z1192,Z1192⟩,⟨(R Z1868 u108 108),(R Z5524 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2675 u124 124),(R Z6708 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4091 u103 103),(R Z7731 u64 64),(R u65 Z446 65)⟩,⟨Z1369,Z5049,Z1369,Z1369⟩,⟨Z2051,Z5708,Z2051,Z2051⟩,⟨(R u24 Z2844 24),Z6859,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4288,(R Z7836 u64 64),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1471 29),(R (R Z5268 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),Z6060,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3049 u124 124),(R Z7079 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u24 Z996 24),Z4476,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5371,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6400 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3439,(R (R Z7313 u44 44) u108 108),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R (R Z7355 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u24 Z1001 24),Z4514,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1735,Z5378,Z1735,Z1735⟩,⟨(R u113 Z2517 113),(R (R Z6424 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z182,Z3759,(R Z7484 u80 80),Z182⟩,⟨(R Z1197 u88 88),(R (R Z4923 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z1905 109),Z5532,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2680 u124 124),Z6723,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z480 u14 14),Z4107,(R (R Z7741 u44 44) u108 108),(R Z480 u14 14)⟩,⟨Z1388,(R (R Z5197 u15 15) u79 79),Z1388,Z1388⟩,⟨(R Z2077 u103 103),Z5719,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u24 Z2853 24),(R (R Z6865 u44 44) u108 108),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4314,(R Z7850 u64 64),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5273 u15 15) u79 79),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2314 109),Z6080,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3061 60),Z7099,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,(R (R (R Z7404 u44 44) u80 80) u108 108),(R u1 Z38 1)⟩,⟨Z1030,Z4546,Z1030,Z1030⟩,⟨Z1773,Z5419,Z1773,Z1773⟩,⟨(R u113 Z2551 113),(R Z6532 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3816,(R Z7565 u64 64),(R Z244 u77 77)⟩,⟨(R u24 Z1216 24),Z4948,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1951,Z5555,Z1951,Z1951⟩,⟨Z2752,(R (R Z6772 u44 44) u108 108),Z2752,Z2752⟩⟩,⟨⟨Z509,(R (R Z4207 u15 15) u79 79),Z7771,Z509⟩,⟨Z1410,(R (R Z5215 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2156,Z5784,Z2156,Z2156⟩,⟨(R Z2891 u88 88),(R Z6900 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z905,Z4351,Z905,Z905⟩,⟨(R u29 Z1505 29),(R (R Z5296 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),Z6152,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3195,Z7147,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R (R Z7443 u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z1091,Z4599,Z1091,Z1091⟩,⟨Z1819,Z5448,Z1819,Z1819⟩,⟨(R u49 Z2588 49),Z6588,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3873,(R (R Z7616 u44 44) u108 108),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1307,Z4975,Z1307,Z1307⟩,⟨Z1983,Z5606,Z1983,Z1983⟩,⟨Z2777,Z6800,Z2777,Z2777⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4228 u15 15) u79 79),(R (R Z7801 u44 44) u108 108),(R Z561 u79 79)⟩,⟨(R u60 Z1426 60),(R (R Z5235 u15 15) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2187,Z5845,Z2187,Z2187⟩,⟨(R u60 Z2959 60),Z6993,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z936,(R Z4392 u103 103),Z936,Z936⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5325,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6272,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3306,(R Z7171 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R (R (R Z7461 u44 44) u80 80) u108 108),(R u65 Z127 65)⟩,⟨Z1148,Z4651,Z1148,Z1148⟩,⟨Z1848,(R Z5483 u103 103),Z1848,Z1848⟩,⟨(R u60 Z2645 60),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4056 u15 15) u79 79),Z7707,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1349,(R Z5021 u103 103),Z1349,Z1349⟩,⟨Z2038,Z5666,Z2038,Z2038⟩,⟨Z2817,Z6840,Z2817,Z2817⟩⟩,⟨⟨(R Z588 u44 44),Z4262,(R (R (R Z7822 u44 44) u64 64) u108 108),(R Z588 u44 44)⟩,⟨Z1451,(R (R Z5253 u15 15) u79 79),Z1451,Z1451⟩,⟨(R Z2236 u108 108),(R (R Z6004 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7061 u44 44) u108 108),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z984,(R Z4439 u103 103),Z984,Z984⟩,⟨(R Z1655 u80 80),Z5354,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2485 u80 80),(R (R Z6348 u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3351,(R (R Z7272 u44 44) u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R (R Z7377 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z1005,Z4520,Z1005,Z1005⟩,⟨Z1750,Z5384,Z1750,Z1750⟩,⟨Z2522,Z6440,Z2522,Z2522⟩⟩,⟨⟨(R Z189 u72 72),Z3763,(R (R Z7494 u44 44) u108 108),(R Z189 u72 72)⟩,⟨(R u24 Z1202 24),(R (R Z4927 u15 15) u79 79),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1924,Z5536,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z6734,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4191 u15 15) u79 79),Z7745,(R u78 Z491 78)⟩,⟨Z1392,(R (R Z5201 u15 15) u79 79),Z1392,Z1392⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5728 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2868,Z6869,Z2868,Z2868⟩⟩,⟨⟨(R u8 Z794 8),Z4322,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u93 Z1488 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6096,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7120,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R Z7408 u80 80),(R u1 Z43 1)⟩,⟨(R Z1037 u88 88),(R Z4558 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1789,(R Z5423 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3824,Z7586,(R u78 Z282 78)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4957,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1961,Z5567,Z1961,Z1961⟩,⟨Z2762,(R Z6780 u80 80),Z2762,Z2762⟩⟩,⟨⟨(R Z534 u15 15),(R (R Z4212 u15 15) u79 79),(R (R Z7776 u44 44) u108 108),(R Z534 u15 15)⟩,⟨Z1414,(R (R Z5220 u15 15) u79 79),Z1414,Z1414⟩,⟨(R Z2160 u44 44),(R Z5794 u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2921 113),(R Z6933 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z920,Z4362,Z920,Z920⟩,⟨(R u93 Z1528 93),(R (R Z5303 u15 15) u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6168 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3205,(R (R Z7152 u44 44) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3654,(R Z7447 u80 80),(R u1 Z92 1)⟩,⟨(R u24 Z1111 24),Z4608,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1825,Z5459,Z1825,Z1825⟩,⟨(R u113 Z2602 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3877,Z7630,(R u8 Z357 8)⟩,⟨Z1327,Z4982,Z1327,Z1327⟩,⟨Z1996,Z5613,Z1996,Z1996⟩,⟨Z2782,(R (R Z6811 u44 44) u108 108),Z2782,Z2782⟩⟩,⟨⟨Z565,(R (R Z4235 u15 15) u79 79),(R Z7807 u64 64),Z565⟩,⟨Z1430,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1430,Z1430⟩,⟨Z2209,Z5910,Z2209,Z2209⟩,⟨Z2979,Z7006,Z2979,Z2979⟩⟩,⟨⟨Z959,Z4408,Z959,Z959⟩,⟨(R u93 Z1580 93),(R Z5332 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,(R Z6300 u80 80),Z2435,Z2435⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7187 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z139,Z3713,(R Z7465 u80 80),Z139⟩,⟨(R u24 Z1158 24),Z4666,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1856,Z5499,Z1856,Z1856⟩,⟨Z2660,Z6668,Z2660,Z2660⟩⟩,⟨⟨(R u24 (R u8 Z373 8) 24),Z4076,(R (R Z7712 u44 44) u108 108),(R u24 (R u8 Z373 8) 24)⟩,⟨Z1355,(R Z5029 u103 103),Z1355,Z1355⟩,⟨(R u8 Z2043 8),Z5675,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2836 u103 103),(R Z6847 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z594,Z4270,(R (R (R Z7826 u44 44) u64 64) u108 108),Z594⟩,⟨(R Z1461 u124 124),(R (R Z5259 u15 15) u79 79),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2240 u108 108),Z6020,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3012 63),(R Z7071 u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z989,Z4444,Z989,Z989⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5358,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),Z6368,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,(R Z7286 u64 64),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R (R Z7381 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z1009,Z4527,Z1009,Z1009⟩,⟨Z1756,(R Z5393 u103 103),Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z6500,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3774,Z7516,(R Z193 u72 72)⟩,⟨(R u24 Z1206 24),(R (R Z4931 u15 15) u79 79),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1940,(R Z5543 u103 103),Z1940,Z1940⟩,⟨Z2731,Z6743,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z497 78),(R (R Z4196 u15 15) u79 79),(R (R Z7750 u44 44) u108 108),(R u78 Z497 78)⟩,⟨Z1396,(R (R Z5206 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u109 Z2115 109),Z5745,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2874,(R Z6880 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4328,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),(R (R (R Z5285 u15 15) u79 79) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z6116,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7130 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R (R (R Z7416 u44 44) u80 80) u108 108),(R u65 Z63 65)⟩,⟨(R Z1041 u88 88),Z4567,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1801,Z5427,Z1801,Z1801⟩,⟨Z2574,Z6560,Z2574,Z2574⟩⟩,⟨⟨Z292,Z3858,(R (R Z7598 u44 44) u108 108),Z292⟩,⟨(R u29 Z1261 29),Z4964,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1968,Z5579,Z1968,Z1968⟩,⟨Z2769,(R Z6787 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z542,(R (R Z4218 u15 15) u79 79),(R (R Z7780 u44 44) u108 108),Z542⟩,⟨Z1418,(R (R Z5225 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2172,Z5802,Z2172,Z2172⟩,⟨(R u113 Z2934 113),(R Z6941 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z924,Z4372,Z924,Z924⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5314,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2363 109),Z6204,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3209,(R (R Z7156 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3672,(R (R Z7452 u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z1140,(R Z4623 u103 103),Z1140,Z1140⟩,⟨Z1834,(R Z5465 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6620,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u24 (R u8 Z361 8) 24),Z3881,(R (R Z7690 u44 44) u108 108),(R u24 (R u8 Z361 8) 24)⟩,⟨Z1335,Z4997,Z1335,Z1335⟩,⟨Z2030,Z5620,Z2030,Z2030⟩,⟨Z2786,(R Z6817 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z570,(R (R Z4240 u15 15) u79 79),(R Z7814 u64 64),Z570⟩,⟨Z1434,(R (R Z5243 u15 15) u79 79),Z1434,Z1434⟩,⟨(R Z2213 u44 44),(R Z5972 u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z2993 u124 124),(R Z7015 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z968,Z4422,Z968,Z968⟩,⟨Z1606,Z5338,Z1606,Z1606⟩,⟨(R Z2459 u64 64),(R Z6320 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3318,(R (R Z7201 u64 64) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3721,(R (R (R Z7470 u44 44) u80 80) u108 108),(R u8 Z159 8)⟩,⟨Z1187,Z4687,Z1187,Z1187⟩,⟨(R Z1865 u108 108),(R Z5513 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2667,Z6692,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z434 65),Z4084,(R (R Z7716 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1359,(R Z5034 u103 103),Z1359,Z1359⟩,⟨(R u8 Z2048 8),Z5693,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2840,(R (R Z6856 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4280,(R (R (R Z7831 u44 44) u64 64) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1465 u124 124),(R (R Z5263 u15 15) u79 79),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2299 45),(R Z6044 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7075 u44 44) u80 80) u108 108),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z993,Z4455,Z993,Z993⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5367,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6388,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3427,(R Z7304 u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3569,(R Z7400 u80 80),(R u65 Z31 65)⟩,⟨Z1023,Z4536,Z1023,Z1023⟩,⟨Z1762,Z5404,Z1762,Z1762⟩,⟨(R u49 Z2531 49),Z6516,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3799,(R (R Z7547 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4939,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1947,Z5549,Z1947,Z1947⟩,⟨Z2743,(R (R Z6757 u44 44) u108 108),Z2743,Z2743⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4201 u15 15) u79 79),Z7754,(R u78 Z502 78)⟩,⟨Z1406,(R (R Z5211 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u109 Z2128 109),(R Z5761 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2883,(R Z6886 u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4336,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z6136,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7138 u44 44) u108 108),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R (R Z7422 u64 64) u80 80),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),(R Z4591 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),Z5438,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z6573 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3863,(R Z7611 u64 64),(R u8 Z310 8)⟩,⟨(R u93 Z1292 93),(R Z4971 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,Z5593,Z1973,Z1973⟩,⟨Z2773,Z6793,Z2773,Z2773⟩⟩,⟨⟨Z554,(R (R (R Z4223 u15 15) u79 79) u103 103),(R (R Z7797 u44 44) u108 108),Z554⟩,⟨(R u60 Z1422 60),(R (R Z5229 u15 15) u79 79),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2183 u108 108),(R Z5824 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z2947 60),(R (R Z6952 u44 44) u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z931,Z4382,Z931,Z931⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5319 u103 103),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2383 45),Z6244,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7166 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R Z7456 u80 80),(R u65 Z117 65)⟩,⟨(R Z1144 u88 88),(R Z4631 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1842 u44 44),(R Z5473 u103 103),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2616 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3885,(R (R Z7698 u44 44) u108 108),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1344,Z5008,Z1344,Z1344⟩,⟨(R u8 Z2034 8),Z5645,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u63 Z2801 63),Z6833,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z577,Z4254,(R (R Z7818 u44 44) u108 108),Z577⟩,⟨Z1444,(R (R Z5249 u15 15) u79 79),Z1444,Z1444⟩,⟨Z2231,Z5992,Z2231,Z2231⟩,⟨Z2997,Z7034,Z2997,Z2997⟩⟩,⟨⟨Z979,Z4428,Z979,Z979⟩,⟨Z1639,Z5343,Z1639,Z1639⟩,⟨Z2475,(R Z6332 u80 80),Z2475,Z2475⟩,⟨Z3333,(R Z7256 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z175,Z3739,(R (R Z7478 u64 64) u80 80),Z175⟩,⟨Z1193,Z4715,Z1193,Z1193⟩,⟨(R Z1869 u108 108),Z5526,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2676 u124 124),(R Z6712 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4092 u103 103),Z7733,(R u65 Z447 65)⟩,⟨Z1370,(R (R Z5193 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2067,(R Z5709 u103 103),Z2067,Z2067⟩,⟨Z2846,Z6860,Z2846,Z2846⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4291,(R Z7839 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1473 29),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2305 45),Z6064,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7081 u64 64) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z997,Z4491,Z997,Z997⟩,⟨Z1712,Z5373,Z1712,Z1712⟩,⟨(R u113 Z2513 113),Z6408,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,(R (R Z7325 u44 44) u108 108),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R (R Z7363 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u24 Z1002 24),Z4516,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1736,Z5380,Z1736,Z1736⟩,⟨(R u113 Z2518 113),Z6428,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z183,Z3760,(R (R Z7485 u64 64) u80 80),Z183⟩,⟨(R Z1198 u88 88),(R (R Z4924 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z1906 109),Z5533,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R (R Z6724 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z486 78),Z4115,Z7742,(R u78 Z486 78)⟩,⟨Z1389,(R (R Z5198 u15 15) u79 79),Z1389,Z1389⟩,⟨(R (R Z2078 u72 72) u103 103),Z5720,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u24 Z2856 24),(R (R Z6866 u44 44) u108 108),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4316,(R Z7851 u64 64),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5275 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6084,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3067 60),(R (R Z7100 u44 44) u108 108),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R Z7405 u80 80),(R u1 Z39 1)⟩,⟨Z1031,Z4548,Z1031,Z1031⟩,⟨Z1786,Z5420,Z1786,Z1786⟩,⟨(R u113 Z2552 113),Z6536,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3820,Z7580,Z247⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4952,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1954,(R Z5560 u103 103),Z1954,Z1954⟩,⟨Z2754,Z6777,Z2754,Z2754⟩⟩,⟨⟨Z512,(R (R Z4208 u15 15) u79 79),Z7772,Z512⟩,⟨Z1411,(R (R Z5216 u15 15) u79 79),Z1411,Z1411⟩,⟨(R Z2157 u44 44),(R Z5790 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2892 u88 88),(R Z6916 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z906,Z4354,Z906,Z906⟩,⟨(R u29 Z1507 29),(R (R Z5298 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),Z6156,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3197,Z7148,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R Z7444 u80 80),Z88⟩,⟨Z1095,Z4603,Z1095,Z1095⟩,⟨Z1821,Z5449,Z1821,Z1821⟩,⟨(R u49 Z2589 49),Z6592,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3874,(R (R (R Z7617 u44 44) u64 64) u108 108),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1321,Z4977,Z1321,Z1321⟩,⟨Z1984,(R Z5609 u103 103),Z1984,Z1984⟩,⟨Z2778,(R Z6805 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z562,(R (R Z4231 u15 15) u79 79),(R (R (R Z7802 u44 44) u64 64) u108 108),Z562⟩,⟨Z1427,(R (R Z5236 u15 15) u79 79),Z1427,Z1427⟩,⟨(R Z2188 u108 108),Z5848,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u60 Z2962 60),(R (R Z6994 u44 44) u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z941,Z4395,Z941,Z941⟩,⟨(R u29 Z1564 29),Z5328,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6280,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3310,(R Z7172 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R Z7462 u80 80),(R u65 Z128 65)⟩,⟨(R u24 Z1149 24),Z4655,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1850,(R Z5484 u103 103),Z1850,Z1850⟩,⟨(R u60 Z2646 60),Z6656,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z4064,Z7709,(R u24 (R u8 Z370 8) 24)⟩,⟨Z1352,Z5024,Z1352,Z1352⟩,⟨(R u8 Z2039 8),Z5668,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2820,(R (R Z6841 u44 44) u108 108),Z2820,Z2820⟩⟩,⟨⟨(R Z590 u44 44),Z4264,(R (R Z7823 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1453,(R (R Z5254 u15 15) u79 79),Z1453,Z1453⟩,⟨(R Z2237 u108 108),Z6008,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7066,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z985,(R Z4440 u103 103),Z985,Z985⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5355 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6352,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3352,(R (R Z7273 u44 44) u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R (R Z7378 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u24 Z1006 24),(R Z4522 u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1751,Z5386,Z1751,Z1751⟩,⟨(R u49 Z2523 49),Z6444,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3764,Z7495,(R Z190 u72 72)⟩,⟨(R u24 Z1203 24),(R (R Z4928 u15 15) u79 79),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1930,Z5537,Z1930,Z1930⟩,⟨(R u113 Z2719 113),Z6737,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4192 u15 15) u79 79),(R Z7747 u64 64),(R u78 Z492 78)⟩,⟨Z1393,(R (R Z5202 u15 15) u79 79),Z1393,Z1393⟩,⟨(R Z2082 u72 72),Z5736,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2869,Z6872,Z2869,Z2869⟩⟩,⟨⟨(R u8 Z795 8),Z4324,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u93 Z1489 93),(R (R Z5280 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R Z6100 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7121 u44 44) u108 108),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R (R Z7410 u64 64) u80 80),(R u1 Z44 1)⟩,⟨(R Z1038 u88 88),(R Z4559 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1791,Z5424,Z1791,Z1791⟩,⟨(R u113 Z2556 113),Z6548,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z283,Z3825,(R (R Z7590 u44 44) u108 108),Z283⟩,⟨(R u24 Z1223 24),(R Z4958 u103 103),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1962,Z5570,Z1962,Z1962⟩,⟨Z2763,(R Z6782 u80 80),Z2763,Z2763⟩⟩,⟨⟨Z536,(R (R Z4214 u15 15) u79 79),(R (R Z7777 u44 44) u108 108),Z536⟩,⟨Z1415,(R (R Z5222 u15 15) u79 79),Z1415,Z1415⟩,⟨(R Z2162 u44 44),Z5796,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2927 113),(R Z6935 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z921,Z4363,Z921,Z921⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5305 u15 15) u79 79),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2360 109),Z6180,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3206,(R (R Z7153 u44 44) u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,(R Z7448 u80 80),(R u1 Z100 1)⟩,⟨Z1114,Z4614,Z1114,Z1114⟩,⟨Z1828,Z5460,Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z6608,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z358 8),Z3878,(R Z7631 u64 64),(R u8 Z358 8)⟩,⟨Z1329,Z4986,Z1329,Z1329⟩,⟨Z1998,Z5615,Z1998,Z1998⟩,⟨Z2783,Z6812,Z2783,Z2783⟩⟩,⟨⟨Z566,(R (R Z4236 u15 15) u79 79),Z7808,Z566⟩,⟨(R u60 Z1431 60),(R (R Z5240 u15 15) u79 79),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2210 u44 44),Z5956,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2989,(R (R Z7009 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z960,Z4414,Z960,Z960⟩,⟨(R u93 Z1581 93),Z5334,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6308 u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3314 u127 127),(R Z7191 u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R (R Z7467 u64 64) u80 80),Z141⟩,⟨Z1161,Z4668,Z1161,Z1161⟩,⟨Z1857,Z5501,Z1857,Z1857⟩,⟨Z2661,Z6676,Z2661,Z2661⟩⟩,⟨⟨(R u8 Z375 8),Z4078,(R (R Z7713 u44 44) u108 108),(R u8 Z375 8)⟩,⟨Z1356,(R Z5030 u103 103),Z1356,Z1356⟩,⟨Z2044,(R Z5681 u103 103),Z2044,Z2044⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6849 u44 44) u108 108),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z599,Z4272,(R (R Z7828 u44 44) u108 108),Z599⟩,⟨(R Z1462 u124 124),(R (R (R Z5260 u15 15) u79 79) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2241,Z6024,Z2241,Z2241⟩,⟨(R u63 Z3018 63),(R Z7072 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u24 Z990 24),Z4447,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5359,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z6376 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3413,(R Z7296 u80 80),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R (R (R Z7382 u44 44) u64 64) u108 108),(R u65 Z28 65)⟩,⟨Z1017,Z4531,Z1017,Z1017⟩,⟨Z1759,Z5398,Z1759,Z1759⟩,⟨(R u49 Z2528 49),Z6504,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z218,Z3793,(R (R Z7524 u44 44) u108 108),Z218⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z4932 u15 15) u79 79),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1943,Z5544,Z1943,Z1943⟩,⟨Z2734,Z6745,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4198 u15 15) u79 79),(R (R Z7751 u44 44) u108 108),(R u78 Z498 78)⟩,⟨Z1401,(R (R Z5208 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u109 Z2116 109),Z5748,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2877,Z6881,Z2877,Z2877⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4330,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6120,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7132,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R Z7417 u80 80),(R u65 Z64 65)⟩,⟨Z1042,Z4574,Z1042,Z1042⟩,⟨Z1811,Z5432,Z1811,Z1811⟩,⟨Z2575,Z6564,Z2575,Z2575⟩⟩,⟨⟨(R u78 Z293 78),Z3859,(R (R Z7605 u44 44) u108 108),(R u78 Z293 78)⟩,⟨(R u93 Z1281 93),Z4968,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z5587,Z1969,Z1969⟩,⟨Z2770,(R Z6788 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z546,(R (R Z4219 u15 15) u79 79),(R (R (R Z7781 u44 44) u64 64) u108 108),Z546⟩,⟨Z1419,(R (R Z5226 u15 15) u79 79),Z1419,Z1419⟩,⟨Z2179,Z5803,Z2179,Z2179⟩,⟨(R u113 Z2939 113),(R Z6943 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z926,Z4374,Z926,Z926⟩,⟨(R u93 Z1533 93),Z5316,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6208 u44 44) u108 108),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7157 u44 44) u64 64) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3674,(R Z7453 u80 80),(R u1 Z104 1)⟩,⟨Z1141,(R Z4624 u103 103),Z1141,Z1141⟩,⟨Z1837,Z5466,Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z6624,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z362 8),Z3882,Z7691,(R u8 Z362 8)⟩,⟨Z1336,Z5003,Z1336,Z1336⟩,⟨Z2031,(R Z5627 u103 103),Z2031,Z2031⟩,⟨Z2787,Z6829,Z2787,Z2787⟩⟩,⟨⟨Z571,(R (R Z4246 u15 15) u79 79),Z7815,Z571⟩,⟨Z1440,(R (R Z5245 u15 15) u79 79),Z1440,Z1440⟩,⟨(R Z2214 u44 44),Z5976,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2994 u124 124),(R (R Z7016 u44 44) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z969,Z4424,Z969,Z969⟩,⟨(R u24 Z1620 24),Z5340,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R (R Z6321 u44 44) u80 80) u108 108),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3319,(R (R Z7241 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3722,(R (R (R Z7471 u44 44) u80 80) u108 108),(R u8 Z160 8)⟩,⟨Z1190,Z4695,Z1190,Z1190⟩,⟨(R Z1866 u108 108),Z5516,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2670,Z6696,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z440 65),Z4087,(R (R (R Z7717 u44 44) u64 64) u108 108),(R u65 Z440 65)⟩,⟨Z1360,Z5037,Z1360,Z1360⟩,⟨(R u8 Z2049 8),Z5694,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2841,Z6857,Z2841,Z2841⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4284 u103 103),(R (R (R Z7832 u44 44) u64 64) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),(R (R Z5264 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2301 45),Z6048,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7076 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z994 24),Z4462,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5368,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),Z6392,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3434,(R Z7305 u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3570,(R Z7401 u80 80),(R u65 Z32 65)⟩,⟨Z1024,Z4538,Z1024,Z1024⟩,⟨Z1763,Z5408,Z1763,Z1763⟩,⟨(R u49 Z2532 49),Z6520,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R (R Z7550 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4940,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1948,(R Z5551 u103 103),Z1948,Z1948⟩,⟨Z2748,(R Z6763 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4202 u15 15) u79 79),(R Z7758 u64 64),(R u78 Z503 78)⟩,⟨Z1407,(R (R Z5212 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2133,(R Z5764 u103 103),Z2133,Z2133⟩,⟨Z2887,Z6890,Z2887,Z2887⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4339 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5292 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z6140,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7142,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R Z7436 u80 80),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),(R Z4592 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,Z5441,Z1815,Z1815⟩,⟨(R u49 Z2579 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3864,(R (R Z7612 u44 44) u108 108),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1293 93),Z4972,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1974,Z5601,Z1974,Z1974⟩,⟨Z2774,Z6795,Z2774,Z2774⟩⟩,⟨⟨Z558,(R (R (R Z4224 u15 15) u79 79) u103 103),(R (R Z7798 u44 44) u108 108),Z558⟩,⟨(R u60 Z1423 60),(R (R Z5230 u15 15) u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2184 u108 108),(R Z5828 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z2949 60),Z6984,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z932,Z4384,Z932,Z932⟩,⟨Z1553,Z5321,Z1553,Z1553⟩,⟨(R u45 Z2384 45),Z6252,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7168,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3682,(R Z7457 u80 80),(R u65 Z118 65)⟩,⟨(R Z1145 u88 88),(R Z4636 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1844 u44 44),Z5474,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2617 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3886,(R Z7704 u64 64),(R u8 Z366 8)⟩,⟨Z1345,Z5010,Z1345,Z1345⟩,⟨Z2035,Z5658,Z2035,Z2035⟩,⟨(R u63 Z2804 63),Z6836,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z579,Z4256,(R (R Z7819 u44 44) u108 108),Z579⟩,⟨Z1445,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1445,Z1445⟩,⟨Z2232,Z5996,Z2232,Z2232⟩,⟨(R Z2998 u124 124),(R Z7035 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z980,Z4431,Z980,Z980⟩,⟨Z1645,Z5345,Z1645,Z1645⟩,⟨(R Z2482 u108 108),(R Z6336 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3335,(R (R Z7258 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z176,Z3741,(R Z7479 u80 80),Z176⟩,⟨Z1194,Z4716,Z1194,Z1194⟩,⟨(R Z1870 u108 108),Z5527,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2677,Z6713,Z2677,Z2677⟩⟩,⟨⟨(R Z455 u77 77),Z4095,(R (R Z7734 u44 44) u108 108),(R Z455 u77 77)⟩,⟨Z1380,(R (R Z5194 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2068,Z5713,Z2068,Z2068⟩,⟨(R u24 Z2847 24),(R Z6862 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u78 Z714 78),Z4292,(R Z7845 u64 64),(R u78 Z714 78)⟩,⟨(R u29 Z1475 29),(R (R Z5270 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2306 45),Z6068,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3051 u127 127),Z7087,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z998,Z4500,Z998,Z998⟩,⟨Z1723,(R Z5374 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2514 113),Z6412,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,(R (R Z7346 u44 44) u108 108),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39195 ok39195)
