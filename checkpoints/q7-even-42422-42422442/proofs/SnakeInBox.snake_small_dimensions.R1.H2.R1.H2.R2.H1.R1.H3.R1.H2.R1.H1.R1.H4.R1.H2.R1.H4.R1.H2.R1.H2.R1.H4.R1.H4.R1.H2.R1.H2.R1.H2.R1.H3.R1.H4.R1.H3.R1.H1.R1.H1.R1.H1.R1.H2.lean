import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s39183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 720952) (lf 57349)) (node (lf 10268885128) (lf 5756068777307456864272) (lf 10268885128) (lf 10268885128)) (node (lf 12684992669) (lf 100067235512366) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 78074452492296) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 40133315338247) (lf 3277173) (lf 91265371144230) (lf 40133315338247)) (node (lf 88859811120685952352403462) (lf 8265096187314162008080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118210990497927) (lf 123159664394326) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 78074720927756) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956875) (lf 1008913529116033048) (lf 140751447654456) (lf 9731956875)) (node (lf 25841409253391) (lf 7895918118056491204636) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770662473870) (lf 1130531059885998102) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16309182643) (lf 82473304375316) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190661) (lf 11677491246) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 7379508364282998194206) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603545) (lf 16845766712) (lf 48934106603545) (lf 48934106603545)) (node (lf 3482023) (lf 96767090032662) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 3260743) (lf 114362497499206) (lf 1335435)) (node (lf 990878240020267148) (lf 7084252365015470014480) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 8265096203806836424750) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 107761266884616) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3359103) (lf 135251742343224) (lf 110511187370117)) (node (lf 15637717129) (lf 7822131139562495524888) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874309) (lf 1130533257969762312) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908937) (lf 134149814779916) (lf 1908937) (lf 1908937))) (node (node (lf 9346855575561) (lf 954848888547205148) (lf 8707800059272789360708) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 7822203199355556839452) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 13154607172) (lf 14295916691) (lf 14295916691)) (node (lf 7986896983) (lf 17181081620) (lf 7986896983) (lf 7986896983))) (node (node (lf 47832447000599) (lf 1008905283517022260) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986125593821334) (lf 7896107270340352737310) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827037) (lf 138004547862584) (lf 1827037) (lf 1827037)) (node (lf 3178773) (lf 1153029266813255702) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 15972810840) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 6715389541134645952528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922736) (lf 8265096207105371308084) (lf 140750441922736) (lf 140750441922736)) (node (lf 7047258181) (lf 96766150770696) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 864780748316999696) (lf 140750777352262) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 8264925054926368129048) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 16845488142) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693613) (lf 1153003977508569102) (lf 7315693613) (lf 7315693613))) (node (node (lf 114910844559497) (lf 954852741804097566) (lf 1153049061244076102) (lf 114910844559497)) (node (lf 12282405043) (lf 7379562406379015110684) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 16846323828) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753999134952) (lf 882786896731209748) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 118209782161559) (lf 12885426211) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 7379508371979579588652) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1130538759554515012) (lf 6510321749) (lf 6510321749)) (node (lf 3522847) (lf 114360215797796) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 9002758795676143108132) (lf 4764852231)) (node (lf 11611185285) (lf 98965710602256) (lf 11611185285) (lf 11611185285)) (node (lf 117111478853765) (lf 7896107289032050409536) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 891787498916200456) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049477) (lf 810731500307120152) (lf 1071986465498316908) (lf 95118293049477)) (node (lf 103915728511141) (lf 109961363914776) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730827) (lf 1130512368053829652) (lf 16040730827) (lf 16040730827)) (node (lf 7449976913) (lf 747675609374965774) (lf 7449976913) (lf 7449976913))) (node (node (lf 29139004497941) (lf 11543273516) (lf 140753863868504) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 6641602572536254922782) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103366625961301253300994070) (lf 1130533259848810532) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 210014640521278) (lf 108861718052886) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 31337759301653) (lf 954873085252239432) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548349) (lf 7822320301741961707564) (lf 1548349) (lf 1548349)) (node (lf 778271) (lf 138004682096728) (lf 778271) (lf 778271)) (node (lf 3391789) (lf 135251071254566) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 16375513144) (lf 286739)) (node (lf 1286299) (lf 6641512492847125954576) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 105564793733166) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668560) (lf 82472499068936) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 9740205138888510980100) (lf 3277175) (lf 936839987864404006) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 6715317487938654404632) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 1130485978969063432) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 82472767504396) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938927759) (lf 878296495806578716) (lf 1062977062656868408) (lf 96217938927759)) (node (lf 11142328850567594852390) (lf 6715389547731715719196) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5436416017) (lf 1130538756467507222) (lf 5436416017) (lf 5436416017)) (node (lf 7852679221) (lf 91269397528596) (lf 7852679221) (lf 7852679221))) (node (node (lf 117108525670533) (lf 1008901984982138926) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633258007) (lf 8264952079822667284510) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332425) (lf 16845766744) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 1062946279149895702) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 134153707094086) (lf 7158066364012550996100)) (node (lf 1302559) (lf 8264843985735028801552) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 8264961099116549947444) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 127552476479496) (lf 1990887) (lf 1990887))) (node (node (lf 13490069641) (lf 3473791) (lf 107763951403076) (lf 13490069641)) (node (lf 1044931881714614408) (lf 6715389545532692463640) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259970569) (lf 140754333794312) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 1153012773467504652) (lf 7449960491) (lf 7449960491))) (node (node (lf 1224988445433233416) (lf 774708756708950046) (lf 140750642413636) (lf 1224988445433233416)) (node (lf 97318524526737) (lf 7084360458003596869660) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 16845946950) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 747678907909849108) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836371463) (lf 864791188510081078) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772813337) (lf 123155906297886) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 135250333057080) (lf 1810587) (lf 1810587)) (node (lf 3424537) (lf 8560226081394077073430) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 130857453863016) (lf 11074117765)) (node (lf 417827) (lf 7822194185559232315408) (lf 417827) (lf 417827)) (node (lf 581699) (lf 7896071254737473241142) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 891787497708126216) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559941) (lf 9664225296) (lf 1071971072335528016) (lf 15944059559941)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747652) (lf 1130531059349127182) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906717868) (lf 9529917454) (lf 15906717868) (lf 15906717868))) (node (node (lf 936845489248256136) (lf 783720896249823267) (lf 1098992666073038928) (lf 936845489248256136)) (node (lf 16308953267) (lf 8265006121918684200988) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 2097179) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17181884648) (lf 8560181044298291658772) (lf 17181884648) (lf 17181884648))) (node (node (lf 100615985488007) (lf 954868679756480547) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 7084369473998944649260) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 1130531063107223622) (lf 6241820701) (lf 6241820701)) (node (lf 3260709) (lf 130852890460196) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 140749300858916) (lf 9597689991)) (node (lf 99517413499013) (lf 100065222246416) (lf 99517413499013) (lf 99517413499013)) (node (lf 954873085387358340) (lf 123158187999296) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449944167) (lf 936823495189987336) (lf 7449944167) (lf 7449944167))) (node (node (lf 774704907479523466) (lf 864774695835664408) (lf 140753864360052) (lf 774704907479523466)) (node (lf 130304812916909) (lf 117657945423896) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027382927) (lf 1130537656821645332) (lf 14027382927) (lf 14027382927)) (node (lf 202317522370640) (lf 78071231610894) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 46731190509573) (lf 963864889196724268) (lf 1153052362329145452) (lf 46731190509573)) (node (lf 103915996881045) (lf 94568603549726) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 140754334023716) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248813248) (lf 129752439291926) (lf 17248813248) (lf 17248813248))) (node (node (lf 48932092846103) (lf 14228414548) (lf 48932092846103) (lf 48932092846103)) (node (lf 532541) (lf 117659287601196) (lf 532541) (lf 532541)) (node (lf 1827031) (lf 1130533264412213352) (lf 1827031) (lf 1827031)) (node (lf 3457327) (lf 13288996934) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 114362363281476) (lf 1204357)) (node (lf 1286173) (lf 83572547584016) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 109962840309806) (lf 516151) (lf 516151)) (node (lf 827459) (lf 7674521149379438624776) (lf 827459) (lf 827459))) (node (node (lf 84122371432583) (lf 3219847) (lf 8707908129171172032550) (lf 84122371432583)) (node (lf 11879637157) (lf 7822122132363240767512) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 1130494775062216712) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 91268860657676) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480971) (lf 819744752848519196) (lf 140753461166136) (lf 10671480971)) (node (lf 97318524477583) (lf 7822194192156302082076) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206673) (lf 11141341222) (lf 15101206673) (lf 15101206673)) (node (lf 13724904574675183108148) (lf 108861583835156) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230220957885309074) (lf 900818892459933748) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407855638) (lf 8264961087021922041886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438565912) (lf 138005085290612) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3244301) (lf 891795194289520662) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3195219) (lf 127557308317776) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 6715326490739862650896) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028280) (lf 109963242962996) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925315) (lf 17180983304) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 1597475) (lf 1098986073030033476) (lf 1006739467)) (node (lf 1400875) (lf 7822194189957278826520) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 1130494775330652172) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 1062926485121859596) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724190736521) (lf 819744752982736926) (lf 936857580050448454) (lf 79724190736521)) (node (lf 12953460909) (lf 7896017197248293535772) (lf 12953460909) (lf 12953460909)) (node (lf 64327403610133) (lf 1269848) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 96766955814932) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421443301523) (lf 12215148598) (lf 87421443301523) (lf 87421443301523)) (node (lf 1405158271937331224) (lf 6641611587432091074604) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1826971) (lf 1130517868833275972) (lf 1826971) (lf 1826971)) (node (lf 3473693) (lf 140747555405846) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 134156257230956) (lf 13221798021)) (node (lf 1466531) (lf 7084333429808762830864) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 116560447045686) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 140746615619592) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887652990688889487364) (lf 963859940119330832) (lf 129754184122456) (lf 9887652990688889487364)) (node (lf 59927477723173) (lf 100065759117336) (lf 59927477723173) (lf 59927477723173)) (node (lf 1044949476249747592) (lf 10403086356) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 909419) (lf 9530179598) (lf 909419) (lf 909419))) (node (node (lf 12013707411) (lf 819749701120606252) (lf 1153051260938453072) (lf 12013707411)) (node (lf 31339638579221) (lf 8265042150715703230492) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 1130494776941264932) (lf 1761367) (lf 1761367)) (node (lf 7852630077) (lf 1044916484390453268) (lf 7852630077) (lf 7852630077))) (node (node (lf 6715326495144419672198) (lf 963875884313002048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056383) (lf 7896026213243641315372) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 1130538759688732742) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 11812519974) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 8707908128071660404772) (lf 10134610055)) (node (lf 1368103) (lf 105562780467216) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 116561655005256) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 1044909887320686600) (lf 7986864231) (lf 7986864231))) (node (node (lf 17043571204107) (lf 900827138058944536) (lf 1044942872669356088) (lf 17043571204107)) (node (lf 130303739076749) (lf 6346391615862070296604) (lf 130303739076749) (lf 130303739076749)) (node (lf 13624729743) (lf 738675561106538518) (lf 13624729743) (lf 13624729743)) (node (lf 7852679219) (lf 936826793724870670) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190675) (lf 810743601377476654) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675319574692) (lf 6641611579735509680158) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553951430) (lf 1130512369261789222) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227907) (lf 6125057705276382412822) (lf 3227907) (lf 3227907))) (node (node (lf 48932092846089) (lf 14362001475) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094009373) (lf 8265105209906579554348) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018385) (lf 1071986461069115419) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 15839133804) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 130855037943876) (lf 1204359)) (node (lf 85837127663780156267462668) (lf 6346382602065745772560) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575607) (lf 116559910174766) (lf 12953575607) (lf 12953575607)) (node (lf 942147) (lf 90169080578056) (lf 942147) (lf 942147))) (node (node (lf 13490004103) (lf 3441021) (lf 114361021104184) (lf 13490004103)) (node (lf 15637815463) (lf 6715326495137909162008) (lf 15637815463) (lf 15637815463)) (node (lf 57730333745223) (lf 1130512367248523272) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257865) (lf 108861046964236) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745222791) (lf 10940022812) (lf 8707755023276515573828) (lf 11745222791)) (node (lf 7010555477762724118670) (lf 6715398554930970476572) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 458779) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 129752305074196) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 954862087988478004) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 7896071241543333707806) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 138002668585016) (lf 761883) (lf 761883)) (node (lf 3408145) (lf 140747555143702) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 135253889826896) (lf 2483200005)) (node (lf 855771350710796430) (lf 7822131135164449013776) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304816) (lf 116560312827956) (lf 106115624304816) (lf 106115624304816)) (node (lf 8929278100447367282850) (lf 8707610875103090622472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 774708755769425936) (lf 108863463030854) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 7084333434206809341976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 1130537656284774412) (lf 110514274869385) (lf 110514274869385)) (node (lf 893035) (lf 1153055654421626892) (lf 893035) (lf 893035))) (node (node (lf 114908697059465) (lf 878307491057238046) (lf 1044943972181147718) (lf 114908697059465)) (node (lf 864788446912544912) (lf 100066027552796) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400632852) (lf 15838961772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249001717) (lf 96766956077076) (lf 17249001717) (lf 17249001717))) (node (node (lf 100615985504407) (lf 963870386754863158) (lf 100615985504407) (lf 100615985504407)) (node (lf 516147) (lf 7822203208151649861676) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 1130531062973005892) (lf 2056395) (lf 2056395)) (node (lf 3408159) (lf 11812503588) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 17181818990) (lf 2617319431)) (node (lf 10773348923200854310916) (lf 8264925050528321617936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042054213) (lf 8265096208204882935862) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443613413) (lf 8560172030501967134728) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049483) (lf 702645109250031640) (lf 17181311064) (lf 95118293049483)) (node (lf 11068532865973856059404) (lf 105563317338136) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1925323) (lf 1130494775867523092) (lf 1925323) (lf 1925323)) (node (lf 16040943791) (lf 135249460641806) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 900814494413422636) (lf 140753058463832) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 7896161312436369653788) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 1130511269615927332) (lf 65426915254295) (lf 65426915254295)) (node (lf 208914457788476) (lf 90170020102166) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 7896026205551489900678) (lf 1008913531800387648) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1400987) (lf 7822284272944942678060) (lf 1400987) (lf 1400987)) (node (lf 794719) (lf 1130533262801600592) (lf 794719) (lf 794719)) (node (lf 3162411) (lf 114360350015526) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 96768164036646) (lf 13355901063)) (node (lf 10846928735012479320070) (lf 7822320286348798918672) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821732469624815622) (lf 8265096218100487585864) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 1153049057083326472) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750407) (lf 13087473688) (lf 114355115524152) (lf 25840603750407)) (node (lf 8707709976289488486540) (lf 7084261378811794538524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 999913480043151502) (lf 137998776074262) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443662547) (lf 1098956382189322254) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 900815593925050414) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675319459988) (lf 7822203200455068467230) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1108007568553853078) (lf 1130533259983028262) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326211) (lf 792724803948953622) (lf 3326211) (lf 3326211))) (node (node (lf 84122707067016) (lf 15033172035) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559213) (lf 7896017207143898185774) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 1130538762373087342) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277113) (lf 2097328) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 15570108472) (lf 155653)) (node (lf 10268868744) (lf 5829855753602429288464) (lf 10268868744) (lf 10268868744)) (node (lf 1564735) (lf 7822239238048180518958) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 81372987424776) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 40133852274697) (lf 3162487) (lf 140748628885542) (lf 40133852274697)) (node (lf 12282355879) (lf 6346382606463792283672) (lf 12282355879) (lf 12282355879)) (node (lf 15503909063) (lf 8265105231896812109908) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 81373255860236) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 734173611149213724) (lf 129749620555832) (lf 87420906365063)) (node (lf 61026049810471) (lf 8264852999531353325596) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 1130533258909286422) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 792716007721582612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235077) (lf 13087653934) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508519) (lf 98966650126366) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 138001864065092) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 882802294054748182) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3293511) (lf 13288276038) (lf 1597579)) (node (lf 990895282651873428) (lf 7379400270195359711248) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819226783) (lf 8265105211006091182126) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 108860778528776) (lf 1876163) (lf 1876163))) (node (node (lf 13490004101) (lf 3383707) (lf 17181311032) (lf 13490004101)) (node (lf 15637815433) (lf 8264852997332330070040) (lf 15637815433) (lf 15637815433)) (node (lf 44535120437257) (lf 1130534357481406472) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 135249326424076) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898509) (lf 963859940924637212) (lf 1153035866970128452) (lf 44531361898509)) (node (lf 8781505959233624260750) (lf 7895990175650529263644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 16845930564) (lf 16309215443) (lf 16309215443)) (node (lf 7986896951) (lf 6125057704176870785044) (lf 7986896951) (lf 7986896951))) (node (node (lf 30238650327059) (lf 1008913530995081268) (lf 30238650327059) (lf 30238650327059)) (node (lf 1107989974220062870) (lf 8265042151815214858270) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810643) (lf 138004682096696) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 891795195497594902) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3211609) (lf 16375513176) (lf 11074084997)) (node (lf 303139) (lf 7084324422609508073488) (lf 303139) (lf 303139)) (node (lf 140750441906352) (lf 8265105214304626065460) (lf 140750441906352) (lf 140750441906352)) (node (lf 7047258149) (lf 1044931879700856840) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 864770297789153296) (lf 114361021169744) (lf 1155085)) (node (lf 15772016811) (lf 6715425574329711493144) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 1130493675953225742) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906717924) (lf 90169483231246) (lf 15906717924) (lf 15906717924))) (node (node (lf 792713258540826760) (lf 954849988058832926) (lf 1153051260267364422) (lf 792713258540826760)) (node (lf 12148170899) (lf 105563585773596) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 16509747227) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753999134952) (lf 8560172037099036901396) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 100615985488019) (lf 12886237248) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 98967589650476) (lf 1548467) (lf 1548467)) (node (lf 794717) (lf 140754334285892) (lf 794717) (lf 794717)) (node (lf 3178789) (lf 11006574628) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617434119) (lf 3228003) (lf 9076545771971115532324) (lf 2617434119)) (node (lf 15369347237) (lf 7822230214356251344912) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 8265042170506912530496) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 8560181037701221892104) (lf 15369543845) (lf 15369543845))) (node (node (lf 6346382602072256233604) (lf 819744752580083736) (lf 140753327489132) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 7822320290746845429784) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027415695) (lf 1130517865612050452) (lf 14027415695) (lf 14027415695)) (node (lf 7449944145) (lf 1153012773601722382) (lf 7449944145) (lf 7449944145))) (node (node (lf 46731190542357) (lf 13087637548) (lf 8781713156148537688168) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 6715389548831227346974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 1130534359360454692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014103650366) (lf 114359276273686) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 48929945346069) (lf 963880282359513160) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575925) (lf 7896107278036934131756) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 138005084799064) (lf 15101321431) (lf 15101321431)) (node (lf 3457325) (lf 17181229094) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 16509747256) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 6715299469142098378768) (lf 1302683) (lf 1302683)) (node (lf 532543) (lf 7822284274044454305838) (lf 532543) (lf 532543)) (node (lf 140752589652176) (lf 6124994647185017716744) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9740205143286557491204) (lf 3342711) (lf 1153035864956862502) (lf 9740205143286557491204)) (node (lf 100617059360903) (lf 7084252369413516525592) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 9127026696) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 8707538819708075819020) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671497359) (lf 783715955829489692) (lf 1071984262045827128) (lf 10671497359)) (node (lf 11142328842320922066958) (lf 7084324429206577840156) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510223377) (lf 140747891458070) (lf 6510223377) (lf 6510223377)) (node (lf 7852564565) (lf 11812372500) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136348821) (lf 819754099167117364) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 7084369466302363254814) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332377) (lf 138004279984232) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293449) (lf 1071953478404653078) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3244363) (lf 135253218738246) (lf 1089541)) (node (lf 10551816850382935736334) (lf 6346391609265000529936) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 105565196386356) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 129751499767816) (lf 1892547) (lf 1892547))) (node (node (lf 13490135177) (lf 3506559) (lf 1044942877501489220) (lf 13490135177)) (node (lf 127554490237064) (lf 7084324427007554584600) (lf 127554490237064) (lf 127554490237064)) (node (lf 57730333810761) (lf 1130484879725854732) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 96766419206156) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023080250851340) (lf 783715955963707422) (lf 8707908145663846449220) (lf 1225023080250851340)) (node (lf 12953460911) (lf 7379508363183486566428) (lf 12953460911) (lf 12953460911)) (node (lf 64327135158293) (lf 13959913552) (lf 64327135158293) (lf 64327135158293)) (node (lf 13798700558169410289718) (lf 9002758786880050085908) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447049751) (lf 900819991971561526) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558553) (lf 7896161313535881281566) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 138005219033144) (lf 1827027) (lf 1827027)) (node (lf 3375389) (lf 1153035863883120662) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 135255500439656) (lf 13221601413)) (node (lf 1351843) (lf 8264916043329066860560) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 8265006136212335362102) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 936823494652919816) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740152582149) (lf 13087408144) (lf 1098992670099800144) (lf 24740152582149)) (node (lf 24741897609229) (lf 7822230218754297856024) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 1130533258372415502) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307833233580) (lf 107761669537806) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936845489248239752) (lf 783720904101576748) (lf 1107999865461997648) (lf 936845489248239752)) (node (lf 8929043885775664726162) (lf 109961632350236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364884) (lf 2097307) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17181868264) (lf 936830092259754004) (lf 17181868264) (lf 17181868264))) (node (node (lf 118208171532423) (lf 954868685058244672) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 7379517379178834346028) (lf 1564851) (lf 1564851)) (node (lf 761885) (lf 1130533262130511942) (lf 761885) (lf 761885)) (node (lf 3309861) (lf 134151425392676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 140748494667812) (lf 10134560903)) (node (lf 125906229502117) (lf 7822239221555506102288) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 7896161332227578953792) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 8560226073697495678984) (lf 7986815079) (lf 7986815079))) (node (node (lf 774704907278172292) (lf 878307490654584856) (lf 140753998577782) (lf 774704907278172292)) (node (lf 130304007577741) (lf 123155503644696) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966988943) (lf 1130538756333289492) (lf 14966988943) (lf 14966988943)) (node (lf 202317522337872) (lf 140747018272782) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 46732801187861) (lf 1008900880973791267) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460757) (lf 7822194193255813709854) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164759) (lf 91269867438118) (lf 135804116164759) (lf 135804116164759)) (node (lf 3162371) (lf 134150485868566) (lf 3162371) (lf 3162371))) (node (node (lf 31337759285257) (lf 14227767363) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 123156845821996) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 1130534363923857512) (lf 14967038111) (lf 14967038111)) (node (lf 3506479) (lf 13960085584) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 13154058308) (lf 1335429)) (node (lf 10478164980977407000588) (lf 7822104113566684741648) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228243487) (lf 7822320302841473335342) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 675614716802023432) (lf 827427) (lf 827427))) (node (node (lf 9731907719) (lf 3375485) (lf 1153055656166457382) (lf 9731907719)) (node (lf 11208532105) (lf 8264843990133075312664) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852103) (lf 138000521560072) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 11812306956) (lf 1908841) (lf 1908841))) (node (node (lf 11745222795) (lf 864780749122306076) (lf 7674737355146901635140) (lf 11745222795)) (node (lf 131403519221927) (lf 7895981168451274506268) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085524113) (lf 16845684774) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662549) (lf 114359142055956) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822230218758660702340) (lf 900818886352986164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730988573316399126) (lf 7379562407478526738462) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691760790363645214744) (lf 138005219508342) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162383) (lf 936831191234314262) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 129756331606096) (lf 4630585349)) (node (lf 86441664369572064459407374) (lf 7084261372214724771856) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223011896) (lf 7822320306140008218676) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925283) (lf 8707601867903835865096) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 734170311808974864) (lf 1107993272284790852) (lf 2885787659)) (node (lf 3154485291) (lf 7895981166252251250712) (lf 3154485291) (lf 3154485291)) (node (lf 99135164195684672269221896) (lf 137998104985612) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943787) (lf 140746884317196) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015053) (lf 819741998096760862) (lf 8560226107782356140102) (lf 97316511015053)) (node (lf 11879686289) (lf 8264952078723155656732) (lf 11879686289) (lf 11879686289)) (node (lf 64327135043605) (lf 2056280) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 882802293920530452) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834835) (lf 12214362166) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405158271937314840) (lf 6715398563727063498796) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728715) (lf 107762542116932) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 8707908120375079010326) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3375457) (lf 135255768875116) (lf 1105927)) (node (lf 1351717) (lf 7379481334988652527632) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 117659958689846) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 7305793433487435923464) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652997285959254020) (lf 1008895936393117712) (lf 130853695766616) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 7896026202248525037592) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249731208) (lf 16845537300) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 909415) (lf 127552879132686) (lf 909415) (lf 909415))) (node (node (lf 14161191059) (lf 864785690750451747) (lf 9003083079038570184784) (lf 14161191059)) (node (lf 64325255864371) (lf 116558702215196) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254355) (lf 138000521789476) (lf 65426915254355) (lf 65426915254355)) (node (lf 208914994790492) (lf 1062930883168370708) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 7895918115861830975622) (lf 963875879145463872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466539) (lf 8264961094718503436332) (lf 1466539) (lf 1466539)) (node (lf 123160135106716) (lf 140754334302278) (lf 123160135106716) (lf 123160135106716)) (node (lf 3260711) (lf 11140530214) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 96768163774502) (lf 11208351879)) (node (lf 30239724199943) (lf 7822284257551779889168) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736550504451858498) (lf 117661166649416) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449927751) (lf 1062924286098604040) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204103) (lf 10200834072) (lf 1062957271447273528) (lf 17043571204103)) (node (lf 6936768500368374268044) (lf 6420178592157042720796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966907023) (lf 1130493676490096662) (lf 14966907023) (lf 14966907023)) (node (lf 7986896979) (lf 9002947934765865107470) (lf 7986896979) (lf 7986896979))) (node (node (lf 117108257235091) (lf 819750800632234030) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098981675319574676) (lf 6715398556030482104350) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 999917328870719638) (lf 1130517866820010022) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260675) (lf 738672808166719510) (lf 3260675) (lf 3260675))) (node (node (lf 10330428896601853558792) (lf 14362894422) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499757) (lf 6715425586424339398702) (lf 499757) (lf 499757)) (node (lf 12986944728738600517712) (lf 1130534364192292972) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424567) (lf 15973351534) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 134153572876356) (lf 1335431)) (node (lf 103914386137229) (lf 6420169578360718196752) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 117659421818926) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 91268592222216) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432581) (lf 3473789) (lf 11811881016) (lf 84122371432581)) (node (lf 15637733513) (lf 7084261376612771282968) (lf 15637733513) (lf 15637733513)) (node (lf 48933166964745) (lf 1130517864806744072) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908967) (lf 9395961868) (lf 1908967) (lf 1908967))) (node (node (lf 11745353871) (lf 10469531676) (lf 1153030369411907652) (lf 11745353871)) (node (lf 8781505959783715651750) (lf 7084333436405832597532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102158438002440724053245970) (lf 1269816) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443416757) (lf 130851816718356) (lf 16443416757) (lf 16443416757))) (node (node (lf 17044108140563) (lf 954862082686738484) (lf 17044108140563) (lf 17044108140563)) (node (lf 855784546461073558) (lf 8265006123018195828766) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778323) (lf 16845045816) (lf 778323) (lf 778323)) (node (lf 3457297) (lf 7674728322658879438870) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 17181573200) (lf 4630683653)) (node (lf 999886538786652302) (lf 8264852992934283558928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151792) (lf 117659824472116) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 1153012773199069192) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 783715955024183312) (lf 1044943977013116998) (lf 13624254603)) (node (lf 11745468587) (lf 7379481339386699038744) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 1130538755796418572) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742765) (lf 81373390077966) (lf 7315742765) (lf 7315742765))) (node (node (lf 114910844559503) (lf 900806791725080606) (lf 1062958370959065158) (lf 114910844559503)) (node (lf 1466419) (lf 7822239228152575868956) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 16846258284) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896681) (lf 882786895388934164) (lf 16577896681) (lf 16577896681))) (node (node (lf 118208171548823) (lf 1008906383028650038) (lf 118208171548823) (lf 118208171548823)) (node (lf 516139) (lf 7895990184446622285868) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 1130533261996294212) (lf 1663131) (lf 1663131)) (node (lf 3440927) (lf 11006312484) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 135256305746036) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 6715425569931664982032) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940559313576148996) (lf 8265105215404137693238) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 8707745983091911983112) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720901) (lf 774708756306296856) (lf 1062977067220303976) (lf 86321394720901)) (node (lf 11068532865973856010252) (lf 7822284261949826400280) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663115) (lf 138000521658388) (lf 1663115) (lf 1663115)) (node (lf 16040911023) (lf 17181032462) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 900827139401121836) (lf 1071986461069115480) (lf 1220629)) (node (lf 64325255864357) (lf 8265096193911231774748) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 891802896575283236) (lf 65426781003799) (lf 65426781003799)) (node (lf 1711431637323710524) (lf 11812388886) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7896026205551422750854) (lf 13422362691) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056363) (lf 7896071249239915102252) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 1130538760359821392) (lf 6510338079) (lf 6510338079)) (node (lf 3244331) (lf 11140792358) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 1044931881714122790) (lf 13356032135)) (node (lf 10847144912193109418018) (lf 116557896908816) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736550504384708614) (lf 8265105225299742343240) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 9003074032256896827400) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448974183116652550) (lf 954852741401444376) (lf 1044949469739221048) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 7379409283991684235292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074081079438) (lf 1130511268676403222) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443662515) (lf 1107963581578280974) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321931657349) (lf 900827139535339566) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 7895990176750040891422) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1130534359494672422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 7305658333195195957270) (lf 3350935) (lf 3350935))) (node (node (lf 84122707067016) (lf 15033983072) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559197) (lf 8264952088618760306734) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401323098192) (lf 1130538762775740532) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359035) (lf 13153894456) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286727) (lf 3350935) (lf 15838576696) (lf 286727)) (node (lf 237595) (lf 6346364587667236257808) (lf 237595) (lf 237595)) (node (lf 4362592311) (lf 7896026214343152943150) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 8707529810309797806088) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9739988966106397196292) (lf 3211639) (lf 1153029267886997542) (lf 9739988966106397196292)) (node (lf 11745419399) (lf 6420169582758764707864) (lf 11745419399) (lf 11745419399)) (node (lf 14430036103) (lf 16845045787) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 8707529812508821061644) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387271) (lf 878288799225069596) (lf 135247849783352) (lf 96216999387271)) (node (lf 61026049777679) (lf 6420241642551826022428) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 1130534358420930582) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 1153003977911222292) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 954858789453594670) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508503) (lf 7822230222052832739358) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348761) (lf 138001998282822) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 891809493309505558) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3342663) (lf 127556637229126) (lf 1335443)) (node (lf 990895282651873420) (lf 85771570872336) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864796144030826654) (lf 7379517383576880857140) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876131) (lf 114358336749576) (lf 1876131) (lf 1876131))) (node (node (lf 10268844169) (lf 3408255) (lf 891820490170613828) (lf 10268844169)) (node (lf 96768164659336) (lf 6420241640352802766872) (lf 96768164659336) (lf 96768164659336)) (node (lf 57730333745221) (lf 1130537656016338952) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 17181016076) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898505) (lf 1008895937198424092) (lf 1044942872669519940) (lf 44531361898505)) (node (lf 11879702701) (lf 8264925057125391384604) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 13288128539) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 7231862348601457147924) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830836371475) (lf 864791188308672547) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653868811560468630) (lf 116558836432926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 134150821412920) (lf 1810635) (lf 1810635)) (node (lf 3277079) (lf 1153030366324899862) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 16509747288) (lf 13221568645)) (node (lf 319523) (lf 7379472327789397770256) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 105565330604086) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 1062946278210371592) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559947) (lf 9663963152) (lf 1044949474571255888) (lf 15944059559947)) (node (lf 15771984011) (lf 7084360455804573614104) (lf 15771984011) (lf 15771984011)) (node (lf 128106595131529) (lf 1130494775464869902) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307833233580) (lf 91268994875406) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936828446616682632) (lf 963859941058854942) (lf 1044949469739286608) (lf 936828446616682632)) (node (lf 16308936883) (lf 7822284264148849655836) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 16510050422) (lf 134704470204565) (lf 134704470204565)) (node (lf 17181884660) (lf 9076680871163843870740) (lf 17181884660) (lf 17181884660))) (node (node (lf 118208171532435) (lf 12885450816) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 7822230229749414133804) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 1130517868967493702) (lf 6510321693) (lf 6510321693)) (node (lf 3195173) (lf 127554355527716) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3260771) (lf 1153012775078117412) (lf 4764917767)) (node (lf 12148056197) (lf 8264952072126085890064) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182341) (lf 116561118134336) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 8707754990291166740488) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 702640716170477700) (lf 819738699561877528) (lf 1099009162774216814) (lf 702640716170477700)) (node (lf 130304007577765) (lf 7896107267041817853976) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966988999) (lf 137998642118676) (lf 14966988999) (lf 14966988999)) (node (lf 7315726417) (lf 1044931880103510030) (lf 7315726417) (lf 7315726417))) (node (node (lf 46732801155093) (lf 954857684640038947) (lf 9003074085033454960744) (lf 46732801155093)) (node (lf 99517816152213) (lf 7084324430306089467934) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038389123694614) (lf 1130537657895387172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1720439936224313406) (lf 10067050518) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 31337759301641) (lf 963880284506996808) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575917) (lf 8265042159511796252716) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 138005219033176) (lf 1843423) (lf 1843423)) (node (lf 3359023) (lf 1441848) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 2097208) (lf 1106053)) (node (lf 1269907) (lf 7084234350616960499728) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 7896071250339426730030) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 7231799291609604079624) (lf 843877) (lf 843877))) (node (node (lf 9740205143287027277830) (lf 3449251) (lf 1062940778773020710) (lf 9740205143287027277830)) (node (lf 127005875364007) (lf 7379400274593406222360) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 10402988040) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 1153003977374351372) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745239183) (lf 878297595318222876) (lf 140753058463800) (lf 11745239183)) (node (lf 11142328850567594852366) (lf 7379472334386467536924) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101206729) (lf 140754333909014) (lf 15101206729) (lf 15101206729)) (node (lf 7852564533) (lf 9932570644) (lf 7852564533) (lf 7852564533))) (node (node (lf 6641530511650192507012) (lf 864790095440904244) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 100066161770526) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972287513) (lf 138004548419692) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326217) (lf 1107982275423682582) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3293515) (lf 17181491270) (lf 872488965)) (node (lf 10551960965571011592206) (lf 6420178585559972954128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 7822284277342989189172) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 134149546344456) (lf 1892515) (lf 1892515))) (node (node (lf 7379382255801213173892) (lf 3539327) (lf 1062957276011003972) (lf 7379382255801213173892)) (node (lf 127555161342088) (lf 7379472332187444281368) (lf 127555161342088) (lf 127555161342088)) (node (lf 48933703852041) (lf 10403020812) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 140749300662284) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080250851336) (lf 810737553727979550) (lf 1153049061109858372) (lf 1225023080250851336)) (node (lf 11879702673) (lf 98966515908636) (lf 11879702673) (lf 11879702673)) (node (lf 64327403610181) (lf 16846028880) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880279) (lf 9076545763175022510100) (lf 16577880279) (lf 16577880279))) (node (node (lf 84023517438318590189256710) (lf 900819985864613942) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953542169) (lf 8265096195010743402526) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 17181139000) (lf 1827019) (lf 1827019)) (node (lf 3391773) (lf 1062931982679998486) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 17181769832) (lf 11074183301)) (node (lf 1368227) (lf 6641611572038928285712) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 109963377180726) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 74772696727560) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957921293) (lf 954842291477176336) (lf 140751448440912) (lf 24740957921293)) (node (lf 59926403964965) (lf 8264952076524132401176) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 698140415546802196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906668716) (lf 108861181181966) (lf 15906668716) (lf 15906668716))) (node (node (lf 1543675923) (lf 810742494416699427) (lf 140751447720016) (lf 1543675923)) (node (lf 1482805) (lf 7822320292945868685340) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 2097403) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056435) (lf 8560226080294565445652) (lf 2056435) (lf 2056435))) (node (node (lf 118209782210711) (lf 954868679756505152) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 100067101294636) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 1130534361642156102) (lf 15101305045) (lf 15101305045)) (node (lf 3326245) (lf 135250937036836) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 1062939679261392932) (lf 11208302727)) (node (lf 125906229436549) (lf 8264961079325340647440) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 8265096213702441074752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 8707800026287440527368) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907479523460) (lf 900803493189935128) (lf 936856480001851448) (lf 774704907479523460)) (node (lf 103915460010125) (lf 8265096191712208519192) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730767) (lf 10403102742) (lf 16040730767) (lf 16040730767)) (node (lf 202317388120144) (lf 882783598196326414) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 83418980840614172431630340) (lf 1008900885470511148) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 7895981169550786134046) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 137999849816102) (lf 135804653068487) (lf 135804653068487)) (node (lf 3187075) (lf 135249997512726) (lf 3187075) (lf 3187075))) (node (node (lf 48929945329673) (lf 14228676692) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 7896161321232462676012) (lf 4094074909) (lf 4094074909)) (node (lf 1826975) (lf 1130537662458789992) (lf 1826975) (lf 1826975)) (node (lf 3277107) (lf 1441880) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 127556503011396) (lf 1597573)) (node (lf 10478164998020038606868) (lf 7895891089861657165840) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516143) (lf 7896107279136445759534) (lf 516143) (lf 516143)) (node (lf 942183) (lf 8707538817509052563464) (lf 942183) (lf 942183))) (node (node (lf 10268778631) (lf 3391869) (lf 107763951239224) (lf 10268778631)) (node (lf 15637733541) (lf 6420178589958019465240) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874311) (lf 137997836550152) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274569) (lf 9395699724) (lf 7047274569) (lf 7047274569))) (node (node (lf 96217938911367) (lf 878307490923020316) (lf 891820484265033796) (lf 96217938911367)) (node (lf 131404458762415) (lf 8264916049926136627228) (lf 131404458762415) (lf 131404458762415)) (node (lf 123159329702032) (lf 1441947) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443662517) (lf 9932832788) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230220957683957892) (lf 12080930868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 105563719991326) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210304249880) (lf 138001863180344) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244303) (lf 82469278122006) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 130855843250256) (lf 1409392645)) (node (lf 105014031999119) (lf 7379409277394614468624) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197744817) (lf 7896107282434980642868) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990851) (lf 1153011673687425032) (lf 1990851) (lf 1990851))) (node (node (lf 5033287691) (lf 734172510832263184) (lf 140750643134532) (lf 5033287691)) (node (lf 3154468875) (lf 8264916047727113371672) (lf 3154468875) (lf 3154468875)) (node (lf 114912455614661) (lf 1130531059214909452) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 8707908114877520871436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059469) (lf 864780749256523806) (lf 8707800060372300988486) (lf 114908697059469)) (node (lf 106114751766673) (lf 7084369465202851627036) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632900) (lf 15570526312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577650871) (lf 891809493175287828) (lf 16577650871) (lf 16577650871))) (node (node (lf 118207768879251) (lf 954863187500105782) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 7379481350381815316524) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 138001863344196) (lf 2056403) (lf 2056403)) (node (lf 3522845) (lf 1153049058022850582) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 17181802604) (lf 1006706695)) (node (lf 10773132750418740527108) (lf 95667175669776) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 7674728314962298044424) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321394720907) (lf 1008913528579162128) (lf 134152230699096) (lf 86321394720907)) (node (lf 11068532865973856059428) (lf 8264961083723387158552) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663051) (lf 1130493676355878932) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 129751902421006) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 864785697394393132) (lf 1153055658985029712) (lf 12013723795)) (node (lf 64324987412517) (lf 117658213859356) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 90170355810340) (lf 65426915254343) (lf 65426915254343)) (node (lf 208914994790460) (lf 140747421188116) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7896026205551489900690) (lf 963877535526600768) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466523) (lf 7379562415175108132908) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 138002668650576) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 107763280150566) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 882802295128490022) (lf 13355835527)) (node (lf 56628540203047) (lf 8265006115321614434320) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664485213765386246) (lf 123158724870216) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927719) (lf 140746615881736) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603766799) (lf 10939990040) (lf 108857557303352) (lf 25840603766799)) (node (lf 8707709976289488486564) (lf 6641539521041959993372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040648847) (lf 1130494776001740822) (lf 16040648847) (lf 16040648847)) (node (lf 7718199347) (lf 9076734911060837531662) (lf 7718199347) (lf 7718199347))) (node (node (lf 99516339626131) (lf 864786790262095907) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 7379481342685233922078) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553951382) (lf 137999850078246) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3285391) (lf 9002749780780306956310) (lf 3285391) (lf 3285391))) (node (node (lf 10330573028832560988168) (lf 15033172003) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499741) (lf 7084360467899201519662) (lf 499741) (lf 499741)) (node (lf 1585320401457348696) (lf 1130537662727225452) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178809) (lf 16376004724) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 135253084520516) (lf 1597575)) (node (lf 121506572181645) (lf 6641530507245635469328) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 123156980039726) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 11812274184) (lf 1892581) (lf 1892581))) (node (node (lf 9731907717) (lf 3506557) (lf 127555160834104) (lf 9731907717)) (node (lf 11879620745) (lf 7379409281792660979736) (lf 11879620745) (lf 11879620745)) (node (lf 57729259986953) (lf 137997836812296) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 127552744914956) (lf 15638241481) (lf 15638241481))) (node (node (lf 6420178585566483398790) (lf 13087506460) (lf 936856480538820676) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 7379481341585722294300) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430150867) (lf 2056248) (lf 14430150867) (lf 14430150867)) (node (lf 1103514964915290292) (lf 134150351650836) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650343447) (lf 963869287243235380) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974220161190) (lf 109961766567966) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778267) (lf 138004279394360) (lf 778267) (lf 778267)) (node (lf 3490065) (lf 882787996242837526) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 15570108504) (lf 4630814725)) (node (lf 999903581552459926) (lf 6420241635954756255760) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922748) (lf 123157382692916) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315726437) (lf 882802293115224072) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 810737552788455440) (lf 1062958375522631750) (lf 11476787339)) (node (lf 11611234443) (lf 95667712540696) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 1130484879860072462) (lf 114912455614601) (lf 114912455614601)) (node (lf 893029) (lf 82472901722126) (lf 893029) (lf 893029))) (node (node (lf 114908697043081) (lf 10603749406) (lf 140750776631366) (lf 114908697043081)) (node (lf 3691421747) (lf 7896026204447548293148) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 16846274670) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001705) (lf 7305793440084505690132) (lf 17249001705) (lf 17249001705))) (node (node (lf 100615582834823) (lf 900825489529700416) (lf 100615582834823) (lf 100615582834823)) (node (lf 417835) (lf 8264925065921484406828) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 1130534361507938372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473695) (lf 107763145932836) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543626759) (lf 3539297) (lf 17181868148) (lf 1543626759)) (node (lf 88255274414894044026257412) (lf 7084360451406527102992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 109964048269376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1153029265873731592) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 783715955561054232) (lf 1071984266475061352) (lf 95117487743109)) (node (lf 97318390292645) (lf 7896071238244798824472) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772246155) (lf 85222083723284) (lf 15772246155) (lf 15772246155)) (node (lf 131407344877742) (lf 738668410120208398) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004465171) (lf 11543085091) (lf 1099008059235991640) (lf 29139004465171)) (node (lf 64325255864341) (lf 8265105201110486532124) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 1130512369127571492) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640652382) (lf 10066788374) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1253401) (lf 13423370312) (lf 1253401) (lf 1253401)) (node (lf 2056347) (lf 8265006130714777223212) (lf 2056347) (lf 2056347)) (node (lf 778327) (lf 138004279394392) (lf 778327) (lf 778327)) (node (lf 3309867) (lf 129753513033766) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3178869) (lf 1107982276497424422) (lf 1122313)) (node (lf 10847144907794593103878) (lf 117657408552976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430052551) (lf 117661971955796) (lf 14430052551) (lf 14430052551)) (node (lf 16040927463) (lf 1153051256106614792) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 954846689523949592) (lf 1062963868517138488) (lf 87420906365067)) (node (lf 8707709976289488437388) (lf 86871887822876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978771065159822) (lf 1130512368188047382) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577880275) (lf 8707908115977032499214) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339658901) (lf 11677319203) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796967) (lf 8264925058224903012382) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348821) (lf 1130537658029604902) (lf 53332287348821) (lf 53332287348821)) (node (lf 3416479) (lf 747680007421476886) (lf 3416479) (lf 3416479))) (node (node (lf 10268885140) (lf 963886874261880899) (lf 10268885140) (lf 10268885140)) (node (lf 12685058221) (lf 7084369475098456277038) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 140754334679156) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 13288128568) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548871) (lf 3375425) (lf 15972810808) (lf 548871)) (node (lf 253979) (lf 6420151563962208682000) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 8264961095818015064110) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 1153002877594271752) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 1153030367398641702) (lf 79791760533807327459983364)) (node (lf 12282290311) (lf 6641530511643681980440) (lf 12282290311) (lf 12282290311)) (node (lf 8486466154191170060422) (lf 1130481580922486792) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 1153002877862707212) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956871) (lf 774708756574732316) (lf 17180590136) (lf 9731956871)) (node (lf 11142112669538808283150) (lf 6641602571436743295004) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750363153) (lf 1130537656955863062) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679253) (lf 90169885884436) (lf 7852679253) (lf 7852679253))) (node (node (lf 99516339626117) (lf 963865988708352046) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633258023) (lf 7896017198347805163550) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106505241) (lf 138002669371472) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 96767090294806) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3375433) (lf 129755660517446) (lf 1597587)) (node (lf 8117414155484147122316) (lf 7822122127965194256400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 100067638165556) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 9127526408) (lf 1925351) (lf 1925351))) (node (node (lf 110511187435657) (lf 3441023) (lf 936856486444400708) (lf 110511187435657)) (node (lf 127555161342116) (lf 6641602569237720039448) (lf 127555161342116) (lf 127555161342116)) (node (lf 48933166948361) (lf 1130538755527983112) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742763) (lf 1153011673955860492) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 1008913529384468508) (lf 1062957271447437380) (lf 44531361882121)) (node (lf 106114751783085) (lf 6715425576528734748700) (lf 106114751783085) (lf 106114751783085)) (node (lf 8929188018558074372242) (lf 13288824902) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986798647) (lf 7231871355800711905300) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650327047) (lf 864791194952532022) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953558581) (lf 117658348077086) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 138005084799032) (lf 2056413) (lf 2056413)) (node (lf 3326231) (lf 936831191771381782) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000375941) (lf 3293529) (lf 2097240) (lf 10000375941)) (node (lf 352291) (lf 94567664025616) (lf 352291) (lf 352291)) (node (lf 565315) (lf 7822284278442500816950) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 882780298319167496) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957888523) (lf 10939924496) (lf 1062963873080770640) (lf 24740957888523)) (node (lf 8633859947400709554314) (lf 7379508360984463310872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 137998239465486) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307833233580) (lf 11812323342) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7674638247921714299016) (lf 1008895937332641822) (lf 1062963868517204048) (lf 7674638247921714299016)) (node (lf 12282388627) (lf 7896071240443822080028) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 16846340214) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16510779624) (lf 891794095985967124) (lf 16510779624) (lf 16510779624))) (node (node (lf 118209782145171) (lf 13087801408) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 8264952087519248678956) (lf 1548443) (lf 1548443)) (node (lf 761941) (lf 138001997561926) (lf 761941) (lf 761941)) (node (lf 3227941) (lf 129753378816036) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 96768029818916) (lf 4765048839)) (node (lf 15369412773) (lf 7084369458605781860368) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276696404162) (lf 117660629778496) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892455) (lf 1153030365385375752) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 864780748853870616) (lf 140753461706862) (lf 774698310208405636)) (node (lf 103915728511117) (lf 116558433779736) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730823) (lf 1130534358286712852) (lf 16040730823) (lf 16040730823)) (node (lf 202317522370664) (lf 936826793187803150) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 29139004465157) (lf 963864884028997667) (lf 9003083094431732973676) (lf 29139004465157)) (node (lf 134702322573461) (lf 7379472335485979164702) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 1130538757407031332) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248821441) (lf 127553416003606) (lf 17248821441) (lf 17248821441))) (node (node (lf 48929945346057) (lf 1008916274136809507) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575901) (lf 116559775957036) (lf 4362575901) (lf 4362575901)) (node (lf 15101321375) (lf 17181925464) (lf 15101321375) (lf 15101321375)) (node (lf 3408175) (lf 13154779204) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 108864805060676) (lf 1138821)) (node (lf 1269899) (lf 7379382255796850196496) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 8265006131814288850990) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 7305586267904576503816) (lf 942181) (lf 942181))) (node (node (lf 9740205143287027277828) (lf 3187075) (lf 140748629147686) (lf 9740205143287027277828)) (node (lf 8486322024707295297670) (lf 85772107743256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1130493675550572552) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 90169349013516) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911371) (lf 810737553593761820) (lf 1071986461069115448) (lf 96217938911371)) (node (lf 11142328850567594819598) (lf 94568469331996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027399313) (lf 16845668388) (lf 14027399313) (lf 14027399313)) (node (lf 7852433461) (lf 107762072190996) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822122132367603810436) (lf 878307492533633076) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855654) (lf 7822239229252087496734) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287234073) (lf 138004682637422) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 140749300744214) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 13959364688) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 6641539514444890226704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028284) (lf 8265006135112823734324) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990891) (lf 135249057988616) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 95668450910254) (lf 1071964475265761348) (lf 1138699)) (node (lf 127555161325704) (lf 94568200896536) (lf 127555161325704) (lf 127555161325704)) (node (lf 57729796874249) (lf 16845471756) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 1062926485121597452) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080250834952) (lf 810734798842003486) (lf 1153051260133146692) (lf 1225023080250834952)) (node (lf 106114751783057) (lf 7822230220953321111580) (lf 106114751783057) (lf 106114751783057)) (node (lf 48933972254741) (lf 720923) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880247) (lf 1153012774004375572) (lf 16577880247) (lf 16577880247))) (node (node (lf 84023517546404981246148614) (lf 900827140072210486) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405154423445291032) (lf 8265105202209998159902) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 2056415) (lf 1130512371275055172) (lf 2056415) (lf 2056415)) (node (lf 3440925) (lf 1098960780235833366) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 130857722298476) (lf 13221666949)) (node (lf 1400995) (lf 6715398548333900709904) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 7822320307239519846454) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1062924286098341896) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957888517) (lf 954852740864573456) (lf 127555160834136) (lf 24740957888517)) (node (lf 59926403964941) (lf 7084369463003828371480) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044945627757707400) (lf 1130485979774369812) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 114358739402766) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 810742501865848876) (lf 8707908152260916215888) (lf 10134659219)) (node (lf 31339638579237) (lf 7896107269240841109532) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653250196) (lf 747687708499165220) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056427) (lf 1153035863748902932) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145159) (lf 954870336271843392) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 7822239236948668891180) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 1130537660177088582) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 17181212708) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3260777) (lf 140748494929956) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 7379562399781945344016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 8265105220901695832128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 1153035862943596552) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 900803493190197272) (lf 107758045659192) (lf 1171471)) (node (lf 130304812884133) (lf 8265105198911463276568) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040681671) (lf 16845553686) (lf 16040681671) (lf 16040681671)) (node (lf 7986913395) (lf 891790797451083790) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657363) (lf 1008900880973979692) (lf 86321931657363) (lf 86321931657363)) (node (lf 846776247694688404) (lf 8264916051025648255006) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116066455) (lf 1130511269750145062) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 17181098006) (lf 3219847) (lf 3219847))) (node (node (lf 48932092846101) (lf 14362001443) (lf 48932092846101) (lf 48932092846101)) (node (lf 499765) (lf 8265096202707324796972) (lf 499765) (lf 499765)) (node (lf 1843297) (lf 1130538761970434152) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 15570698344) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 129755526299716) (lf 1138823)) (node (lf 10478164998020038606860) (lf 5829873768000938803216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516127) (lf 8265042160611307880494) (lf 516127) (lf 516127)) (node (lf 843843) (lf 1153003977105915912) (lf 843843) (lf 843843))) (node (node (lf 110511187370119) (lf 3416479) (lf 108863462883384) (lf 110511187370119)) (node (lf 11879637129) (lf 6641539518842936737816) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 1130511267736879112) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353597059760200) (lf 107761535320076) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671480967) (lf 900827138327379996) (lf 8560181070686570725444) (lf 10671480967)) (node (lf 131403384938639) (lf 6641611578635998052380) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 2056368) (lf 1728595) (lf 1728595)) (node (lf 16443547861) (lf 127553281785876) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957885309060) (lf 12080144436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968418967) (lf 7822284265248361283614) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 138001997414456) (lf 778333) (lf 778333)) (node (lf 3375377) (lf 1062931982679736342) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 134154378182736) (lf 2483134469)) (node (lf 122608365592727) (lf 86871082516496) (lf 122608365592727) (lf 122608365592727)) (node (lf 141300197728433) (lf 8265042163909842763828) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990819) (lf 7305658325498614562824) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 774698303698001936) (lf 936857585956028486) (lf 9597722763)) (node (lf 7181033515) (lf 6641611576436974796824) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147973) (lf 1130533258238197772) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 1153051256375050252) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015049) (lf 864777994370547742) (lf 1153035867104346182) (lf 97316511015049)) (node (lf 12953460881) (lf 7379517370382741323804) (lf 12953460881) (lf 12953460881)) (node (lf 102762089264516544363790356) (lf 16846225512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1112522164304265398) (lf 936845489449074708) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 87421443301511) (lf 954863182198366262) (lf 87421443301511) (lf 87421443301511)) (node (lf 499755) (lf 95669054717996) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 1044942876092203076) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 91270471270436) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 135255903092846) (lf 1543577607)) (node (lf 10773348927599370608674) (lf 7822203192758487072784) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1613893) (lf 7896161326730020814902) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 882780299661443080) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 734172511369134104) (lf 135251742343256) (lf 95117487743115)) (node (lf 11068532857727317475340) (lf 7379562404179991855128) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1486246156182241290) (lf 747682760227078164) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 909359) (lf 130851414065166) (lf 909359) (lf 909359))) (node (node (lf 14161207443) (lf 864785690951942188) (lf 1062977062656868440) (lf 14161207443)) (node (lf 64324987412501) (lf 123155772080156) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 137999715598372) (lf 48934106488855) (lf 48934106488855)) (node (lf 208914994659388) (lf 8707908119275567382548) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 7896026202252887867526) (lf 1008911880586788928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056371) (lf 105564659515436) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 1130531063778312272) (lf 6510338135) (lf 6510338135)) (node (lf 3326247) (lf 108862791794726) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 891809494383247398) (lf 11208417415)) (node (lf 56628003266567) (lf 109960827043856) (lf 56628003266567) (lf 56628003266567)) (node (lf 12027736542807803314182) (lf 7896161336625625464904) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798663) (lf 8707908112678497615880) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750411) (lf 10201096216) (lf 140750776483896) (lf 25840603750411)) (node (lf 8707655931444491223180) (lf 6715326497336932417564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978771065159878) (lf 85222217941014) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577896691) (lf 1062927584633487374) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670547) (lf 864786796906020910) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 95668115193886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 1130531060959739942) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293443) (lf 9076536757075279380502) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 15033720928) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 98967723868206) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 1130537662861443182) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211577) (lf 16510222454) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 17181474884) (lf 1204363)) (node (lf 846763051944411276) (lf 6715317483540607893520) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 7896161322331974303790) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 9127264264) (lf 1925349) (lf 1925349))) (node (node (lf 10268778629) (lf 3539325) (lf 129754184122424) (lf 10268778629)) (node (lf 15637815461) (lf 86871619387416) (lf 15637815461) (lf 15637815461)) (node (lf 48933703852101) (lf 1130531058946473992) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908965) (lf 129751768203276) (lf 1908965) (lf 1908965))) (node (node (lf 1187857) (lf 954852741669879836) (lf 8560226106682844512324) (lf 1187857)) (node (lf 8781505959783715651726) (lf 95667980976156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309199059) (lf 13153894427) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 135249863294996) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 1008905279020367907) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974220161174) (lf 7822320294045380313118) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12765570287955020955674) (lf 129749620293659) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3522833) (lf 8560172038198548529174) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 15838576728) (lf 9463472261)) (node (lf 999903581552459918) (lf 6641602564839673528336) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151792) (lf 7896161325630509187124) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852597349) (lf 891809492369981448) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 819744752043212816) (lf 1107994371796418630) (lf 13624270987)) (node (lf 15772000427) (lf 7822203197156533583896) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 10403037198) (lf 128106595147913) (lf 128106595147913)) (node (lf 892973) (lf 792716007318929422) (lf 892973) (lf 892973))) (node (node (lf 114910844559501) (lf 13087522846) (lf 8707908146763358076998) (lf 114910844559501)) (node (lf 92487031301390908245950482) (lf 8264961085922410414108) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319253) (lf 16375832692) (lf 134704470319253) (lf 134704470319253)) (node (lf 17248985321) (lf 7674728321559367811092) (lf 17248985321) (lf 17248985321))) (node (node (lf 118207768879239) (lf 900825483422752832) (lf 118207768879239) (lf 118207768879239)) (node (lf 11584834534455200006170) (lf 7084360466799689891884) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810525) (lf 1130537660042870852) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 108862657576996) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 17181884534) (lf 2617368583)) (node (lf 12148121765) (lf 7379508356586416799760) (lf 12148121765) (lf 12148121765)) (node (lf 125908377215173) (lf 7822320312737077985344) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 7674737322161552801800) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293082253) (lf 810737553325326360) (lf 1108013063494090856) (lf 95118293082253)) (node (lf 97318390292621) (lf 8265006119719660945432) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027415751) (lf 137998641856532) (lf 14027415751) (lf 14027415751)) (node (lf 7449976937) (lf 7674593210272011567118) (lf 7449976937) (lf 7449976937))) (node (node (lf 46731190509587) (lf 11544059948) (lf 140753326932056) (lf 46731190509587)) (node (lf 64324987297813) (lf 6420241643651337650206) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 137999715860516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640652350) (lf 107762206408726) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 13745439023113) (lf 954873077803057219) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150015983770) (lf 109962706092076) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 138004547862616) (lf 6376054815) (lf 6376054815)) (node (lf 3375405) (lf 130853024677926) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13745036271623) (lf 3195253) (lf 140749300875302) (lf 13745036271623)) (node (lf 10847144912192639614982) (lf 123154966773776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512007) (lf 123159530176596) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 1153055654153191432) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387275) (lf 963853888912908312) (lf 1071971067906097208) (lf 96216999387275)) (node (lf 1433647) (lf 7822131141761518780444) (lf 1433647) (lf 1433647)) (node (lf 1071978771065127054) (lf 137998776336406) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577880243) (lf 1153052356020912142) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525703317) (lf 11678277678) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772796951) (lf 7084360459103108497438) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106603593) (lf 1130538757541249062) (lf 48934106603593) (lf 48934106603593)) (node (lf 3449251) (lf 1153012774138593302) (lf 3449251) (lf 3449251))) (node (node (lf 84122707067016) (lf 1008922877850550356) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058205) (lf 7379517380278345973806) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474257) (lf 76974940848136) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473723) (lf 13959299128) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p39183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a1628f870290ff224443f5283849e0af4014526b80b649aa940c38304fd49fe3c3876d8eda207423b527d803618e293dc67b08ef112423b4315862a1b7293cc44900ce11e293bc7c9110321cc440527586820f7a939d1a50f0d49c603492448f8b1f14937c8910f1149b68d2886aa4d7112423b808924d320744478786a4cf0aec18c4ce99b4e0d646745265913220de4468836a4c718e43a686fd0b7949861df880711461fea92fc40708551df644a877d10aa17d292ec3e70859496e1f4875488b7111c22d5259889211ca92bc88f103949561218258a4a701ac0564a15942a282c0d58a02a4a30fbc3aa46f98e9a1be2927c4470c82128422d524d8bca180a37cc6f90b79492e1ac86430072096a924c641094a1a5a923c3af0f9e223c3fa5245857602f408e5233829e063a076c1bb0bd60902074c0e9001e03b28d5c421235540d681a85f4a42f081c207819d045d4816203923aa3d717dc81ac42f204f216442d880e847b082c11e4f6385760c9c18f44438b8216242f94197840a17d429882148323064400881968883110c1e084409daf013c2344ecf8a4a21be2748572908b02ec07347f98bee1ea63b1876fa306214a188c32723ad020644687a880ff1954233400580ae016402d8055023e020403f90270ff23b347b08fe91fae0c443b7866700091dd63218258800b0a64812800500020a447df87751ff91dbe0298299204a09340028001051e3ff414883991f7e40ac321866b0edd1fe6093805700aa1fe47b184e91d791fe6093805b00aa1fe44228ecf240a40d2422c7f900aa13a42738ed68ff3409c093807f0102047c02c8055000a00044228feb1d9e3f64188829920620a443348fff1f821dd6321876f8d2e21b4437876f0eea1f143fc825907620b242138338908b016402a9233108a485c14c84e91da52116813807f0102016402a9245242e19a4349845100a61a3c8fd839909d2330465f8ec91db247ac24384df09ca15442b488450b794916919902700fe020402c8055242e0c4465f8cc10d1e19a4349845100a63b248f5848709be13942a8856f0ad216f476c8845908a0ec421387490bfe1da28f5c4b523d63b2a921c39f0aea0d0428e81948a8314ec2a085bc908b1fd43fc876d0eea220c437872b0c1e1a5a003c00700022112920c34907bd48fe1a0839ca47b013c0c9523b87d210ba91cd2230fed48de447886aa46b053c0eb51ff90e61fe2813d1ff06f6020402c805b00aa014c00280011d9a3fa47eb8311049a0a3c30e86270cce1a0c14890251f7e190c34b886d0ede1f1412c82c905a61b1c81351ff824e016402a91ff1fb2485e2748ec4a3ff0dec093805500a647ec8ff8feb06223b3a8ffc05306f647ec093805900b6015491a921723fe13a42738299064a3b5c76986df1daa196c366523586f6014c8fd808100aa48cc189831105323b5c8f58ed2a467049c02d805523fd48c6227846ea45f18ac30e846ea45b196c233522b8cb611ba913d2270d2d48a626f84e50ad216f2913d22310d94896331805108d5488e44887c4a44305441ef47cd809a0db40c9477b8ef61f32060c20f01812116320869723d21172420c87310891ede42087b6a43f0984014521d89d2139c18f47858f8217dc3c2885ca41b48343db521b8d9e0c7a90cc8530bed485e7658fe706223f5290ac24d051d484e0aa81d0a423053c0e851738b9e45ca907c401044548364518852a41706240bb8028a41305cc0c1802884471744111520782f600a2902c4ed09ea4082901d1f30bed48061fc8331087147fe7f58ec709d23fa28fec5ed0416046c11f51fb849a1a3c1474791910e1e428f5c66923d547c610491f08f4721cc3d151f99122205a41dc8a3107547de3d68854a3eb225c3f051f3a31a2152420c8a3112520fe42d88408eff1dfc41f51f187f6089240cc81910a21f2a8f7c3f9239d47b635084d2a3d7001c000864108b61a5c8f4c817112221b28f3c6ab0d8947961958438a3c721e437451e18fde223444c51df85760c6a8eed1711139476e06186b7239d228644a86bf0efa21dc37648799142228c43a47818f0221e28e0c3f1238147668c18892a3af0fe421c51d5874a474e1e98322a3a3093c12883dea39f0aec17c51cd838207ea8e5c8090f5b225c3d6479da37210aa3c1c7830f391f663b687d90571472612f83fd05e5471e22984550b79471628c8562a31f463c37651c38d7e0b628e0c5cb237f1afc3ac51bd86820aec1fe83dea37708142e58214a373463440451b787fe46d60be8432a3670ff412f82faa363089411083ff032546be2e58756a35b061410151ab841606e411e51a98cbe11b28d3c7c3234b223c3e751a3a2ea10c28d0c8ad233f10ac408c7851021217e3b6885f0c3546768cc8762a33702540de8200a33322a43f4c87b0fd11f9645187e4a32f053c0145195841608fa8c9c51d0a95464613282aaa31f21dc8c6c8971129462e1038409085e08c48c4c807230f228c3db518591561efe42d87bea307228c450518181860be28bfc43922fb0f0c1ce517b87ee10e28bcc3fd05e945de21791759142228c4035173880208928b8c7830f65088e104817f044510ce1048222886310cc1da8430a2df08142e283e7042945b610385db081208ba2fdc0ab040517e62fd85970bf145ae1d5840508610f6635a83d90b79) (ReplayFast.packedGroup 6 0x1daa30dc8690c3520c6433861a905f219430d482d90c6186a2cfc84f0b3d20ae424859e900321342cf47ff9096167a28dc8310a35135e41784d68ffb20ac26b47ed905a135a1dfc801077d1f763ff83be8fb71ff41df433f8fda0cfa15cc7dd05711dce3ed82b880171dcc00547718ee2002a3b5c76b00151dde3bb800a8ef31de4005533384124cca98ec06126394e062e7928aa617019c98543a388a20e8a98cc49b26310a3e126828ea57f092c95f52858e9a4a1212cc64904b149ee033927a81db082c0764ed7889e3b5a188c41b062148b6227922ca457113c915407f889e01fa8b9c20922e5056610681588e071d3438142c7849e0b1a10fc209043d08861048220844f0824113426f849609ba234c44f08d11ad63a786b4890f1144243434b84a20d2a293c4550a4d08ee105823a8483082c1204239841608e28d7c3f5235d11ae227846a88cf113c23353418d164d028fdc07b23f548962279224a5ef0f4c1e6839c88e719b422492f708e54dfe28e8570a6fb06c4014536d894a4db29bdc5d1032509fe337824526d209fa9bcc36707bd0bf626d85bc85ef0bdc1e282fca6ef169427e52ed80764bb29bac66b26d24ba29b9c5a1246f169427c47cf8cda1f3c91b92c0a6e3196c99151bd883e46f23d9c7b3077e216c400536f869a064a3ebc8050fad20762d185708f9f091422487cf103a09fc23c837b0aa2075a3b6c66d0ed94db601d924923d24bb29b5c08f26d349b434b53678c8219b495553658bd215d241ac89710694bb6223864125d94d8e12682aaa6c3472c214534d88924d329afc6f90b7a055c293535d82a616f295dc54325754d6e122830504f91176223845ca6b3091413f5329848a19bc9945309848a4c741829308a4ff19b493f53578242022294ec077049a0e6494e53558cda11da9a9c02f03da022a9a8c693055d4d3e0898028a69b155c23c534b817616f29a4c63f25814d1e35685bca4df1aac361456da4de022a2b3c56d0acd4d163eb861b100a21a29a1c4f30b794d0622880790ade121a98bc88910e61f4c047488b809e11aa430c059262d1fe620587a78bb21fe2004c6710d4a1cac442888b1122201443087a70c3600240d744ff88320e7a27dc4fb0b5a13fa99fc383248e023a3c9c88f0f251fee45187fb077d4cf634f8638a67705340f1852f007605b297fc55725fd11d62248474a5ff112433d92ff26730e049855337808202b2983c067260e4c2a98bc679011e1bbc39593170fad153e39a83a08a9b15342d1854e9087019c4215307a60e1f5a99ac3f905e511b6227846ca5ff4bfc23c53338ba20882998c5b30b5a15c2997c3c506314cb620c839b078610e2995c3850e55184e309860d26530e0413f532789f24c962d98570a647113c025846a90874c1497f808e902f016c3c6c78d0115023e122808e8b2b205c297889110861652990c62b0c5a00a298fc44907164b9c98592ffa5fe208a2b3c5670b794c763398476a6370704100531980b64c1298bc80511154c5644888610c3521f643e8883911e220a940c24500b2023e33c9280811b0234000808ea627111c019845ca6231eb43dc530f85860f7a937d26f102d4c3601992f2a617091433d827ea613208c97f827c8f1b1e34983c805104a49ea982c4490cee155423c5303809e07fa980c8710d2d4b6e92392da85bf0b9c16f83dea5ff21443ea52fd8c5e1b7297dc2eb01cd4be631e8696a5ef1a5c97ad25710d54bce223864b0a5a11722bcc6a109a115de2bb85ab0af14bc628e8574a5df1bdc32f8638a5db14bc22e51a9889e46a2975c057035e000c04552e987164b6a973c6770aba11e2972d2c100b621c4045878b90a21e2a1d1c68b00de121a1d0c3a107960e8a971c03f02624322925c24324954b6e12292da8f2b221c3ca52e1802200340e852df801a074a96ec24504fa49cc04552db8cde018c13f47a590e61e921bcc51124990dd61bc83c306e94b6610385d9082e1d848c2822ea5af17a423e8570a5ab1734969c5e30c054b460dd85eb0ae94b3e0bf85d10a95181e2f28606a59b0fa41f98bbe83b3076478681ed200107660f581f11e2907560ec801903a94b2e82e8fcf06be3c82964c4090bb640d2963d2c71e2a40040f08f64a58f4b1c78681e91e014b1e0f781e31eb91b360a7818c8d931734301461f8d9a187c36452c591361f8e43d87e2a58713fc27b80bf02394b063368696a57f198c13752bd87320a9a95dc53d0b79225636b830d112a225c3f352b98d561b721e3c0b701c508fe1e383c10bce08fa95bc11100510a3e2108423051d2a6654d8a97074e2a6295ac41f07354ace0a781d2a563187430f86dca55f1d9c30452a1a1f643fc36f90fca33b467418647e1a5421f828f3c65b23cd4ab6337806725571a5c3b6c76d10d50966121803705a60962954c14f03254a9e0c58372a54b02dc08e52a38bd216f2864c0b701cd431e86390c90dbe4312950c89711494a460bb9290a53f093494ec68d051d3d8e20d8f62a533168494c529b8bca180c94cc5a509ed11be22785cd08dd4a5e19884408c170cc421f46098c1616843044803915a0efc4098802a52b0e44949c8a70fe722343f952918ba210ca947c2f505fa0af407251fd884647f2565c531159508961048224a51b106c36e528b8bce180a944c0b701c94a1e107820901c9)) (q (ReplayFast.packedGroup 6 0x52f632d846ca977200444e54b9885652de8dc8758a96b0e44a59d2930ec152c62e79480a95f173c8b98433008e03640b78028a3c30fbc8f08756a95b197c23554a9880252a2a55c52102b120e63da8838a953173ca2654a7812a08028c7d18f0ea552960df9214a9470fd42e594a18d6e1d62a4fc17d06e5527612f8370a9371e04375443f87f20c9c21f54998a3a15caa4bc4830c7152563828372a927037c10f54918a221822303c5110c0d523e0ad8374a91b06141b9548b8b9a0de2a44c0730051478e36b91e2a90f149ca1954458c425112a42c5cf29071d9ca40c5e50c0951fe21c83cd239151f644e88050be551ee03c9210a3c7478c3b154798bce46aaa3bc6bf23824b1416a54758fd20c22a30c729067a5182a29c42328a551ce20b876128e34614118546f82c208528f0d1e106c551b61e982f4a8d710e41e682f4a8d3030c10c5467831610caa32d1d90ead518e40088aaa8c3200c3b2443f883610faa2fc41b063d51762e79398a8b71ca43b054598ece5142a2bc5e30c0951560b58218a8a7042497354518b9a1812a27c337088120fe41f88aaa89b037c112544b85e6512615f86c2a88f013c99f54458c5e1b0aa21c41922f551060cc943f8e3e0e7aa1ec283063150ee2e791f0a873173c1124f7b883210f271bc79b0f79382e7bd8e3700ce01947054e379ef638dc0318e0e9ef7015c02c805b1ef549a602c849b0cf6022c9348478a86f07dc9595387897e4e1aa1ad40106b64fe240cc03d280220649795433808e0654104821d0b7950c632a8888a32f01c48cb542f8cf609f2a16c15106951ace35983de862f01cc18b542782a606329afc64300621e243c39223234a1dd412d935f07d60acca13542b8bd608f2a14c08b000a0232a13c66f00b24d7c9ac833d081a1f7618687e90fb915b601981f10ada4bca9cec53327395096019887aa84719bc34b54218cde4922a0fc7fb0fbe0b62a0ec7fb11261d52a0dc4a92745502e331940aa8331f1412d536f8c9e4dbaa0bc5eb23291bee37d834aa82b20f42af5413809611a2a08c66300a248c2359c6b3058d503e019808aa81b054c2935357805a01549ab540b80a211b29e5d3cb04b54c063c59300a8130c149af5407896a4c8aa02c1df0115500e32a84c1264546a602791a8a7ef19549fb534389e24d0aa00c35b0c9a096a9ffc64f08b54ff61a0839ea7f7096c9fcd239075d4f2e9e5816ca7ef12dc23553f58ed61e3c06853f380760d6412d53f180c60e049ac52ab80ce19bc320848f25554fbe01e848f27c6096a9f6d3cf10d94fae1a0841f073d4fa62d08574a7cf06d40ac53e5883645ea9f1d22310da4b02951c51d25454d9628e9364a7c316ac301481b807a193c9ef835910361dec12d53df8a5e11729d2d3a50f854f7602182f6a7b70fe421c93d9879a0be29ebc8030ebd4f5633793d3a496190c913533b8076111c0a691c326754f462f48570a79f488c12d53cd8bda08f29e5c7a30f914f261c093a0a78f19bc9d1536f807a117412d852926dd4d4e02c9352862f0c5c9e2c68924294f0e01481c302394f06210839ea75f4ebc92c534d80ca4d329dfc41908754ef62fa87ff10a94eee1a0836ea7730b0c31c45bb8e361c6491845b18b6216ec27c53b78ca249ba9dac54524614ece31386c2a763107445153af908220829d6d3730c0d4eae3d6916ea6530f14112481380c64ca22cac59510254dd63209374a75317342a453a78bde1da29d2d25724f54e8e3208696a743190413f5063a0ca1ce4831539f8c7e1a5a9cec64b08b91e563ca80faa73701149c7539987f610ca9cbc41d04714e562108238a7270e049835391868605629c7c65508d51e563ca8770a71b16b4301538b88d611a432f854aa713179c11d4f599f7e3f0c2ab8f58a35315148d4538780de223a6adcd5b1aba16f28eac41f23a94e162f6823a9eef0e041c18f76a70701ac8d8536ba30e08ba9afc66f04f94d263438486a2fb45f421d46f78e961bdc3a447d78fae49ea99fc65b08d54ce60a791b0a63f16ac2d984f8a613107c1ce52ff81aa00a2977c76708814bb6452918d23814b9e2f39194a5cb173c1ff8224a5bb173c11048258b56152a3ebc8250fae09f291bd24d0bca4dda8e1c7a3001546c60e981d70842228e2f69194912f1cfc22048918d1e121a447c681090d223692685e5246d065e2e281969117471c9af4889889e222a443c05925b921ee24e92e490e708248d848698cde4daa433c6732611219602c933e90c7019c97f43d98e9e0f62430c3f32385216e24c934890b30e0c430461380c6184a428c44f25dd213e033931e909b1124973484b80ce4ce23bac2430ee9085610282148457081c1154231840e08c212bc24304ad0976121825c84ab090c12a425b8486096a10bc205042d08661028218842708141094233840e08ca117c207045d08b6103822c850309141404279848a09e223cc44908f109f6122827c84f7091413d447b889211ea409c4a525d91f0640987c08f6b204c3da479f90261e7a400c85b1001201642d88588ef320143bc47ed90a21fb23bbc8510eed211e428884690472144411482990f620a23cdc87b0f351fbe44687ee8fff225c3ff47db912e1f6a415c8a310551fc645187f0867f21cc19f484990e622223fec8870ff91dce44387728a37224428d476b911e) (q (ReplayFast.packedGroup 6 0x172c8ee9530ac2b18e4397828d0739584e35f9054ac230f4c17d560f86ca0beab06c6a10e951cce38393148e5f1cbc3998638ac171f9440353c186824f02b04c3ff0865581e12f82aeac0b17a427e560388fa15dab00c41523c551de1fa947688bb123c22e40bf841202faaacc3e92ab155be02c956eaae3126cab85565806e55929f7c64f27dd16562528594a74312949d05367891e4d9aaf5c71b2bd557fe32f8466a9931054a6455db8ba2576aae2c5d72b8957f631f9572ab631934ad8447780b611da932c3ef24c9547e292951ea93f1474a8a54738bc251caa4ec3ff293d51be1f6946ea85300b4a14540987fa52729a9c4b126a54f7e02c9408807700ec9ef52fb80964bea28dc44d0a350cfe124833e8573091c15c47d9848e1f623b9c2470ee51ff622587fc89af112c26b47ed88961fb2af4c5e12bd1516e208945aab7b0fd4ade42eb827e0baa9ffc03d27fd4ae634292b8a85f019ca1754cf8b8e533a986c4a726194e7601d939ca86f01aca1b544d88025132a33c5d128cd2136032884cabf7107497352518f3a4942afcc3fb04450d9e2f695de82a30d9c0a853b58cbe4ed2ac9c4512b254e6e262939a912301ec44852bf80a24afaafac417230e460cafa55f7883a5502afac5e12be757a4117871f033215d2af8c5e70c0957be2198225016e482aaf6c189044d57ae1a092a6abd3105c3b0549587ea172c3d6918d042a52548d755e78b8e058c1fa8214abcb0a0c95a545b8bba516aaf1c5c92a6157862f09187230608bc1c28760abbf108c08d8240abbb17642fa55db83161c6c2a554af880252baaecc0df29f5575e2eb85c50be94e560e69394870f460c3b1875f0b3a0e1c3fd55d589fa169430055d387fe088a8e1c0b1006a470aae8c5df033e08baae7c10b02893d8e2ed85f70f4e214c36791871ec603bc11855cd8bda572e0859194ab9317d4ae3c76f0ec157162be91c4a87b107ca1e55c3a04e17daae0c1b908420e6aadfc3d30786097c17a548986360c7c05b9488a8db0ff4a36949cab7b172c10b55bb80e64a7aa5ec04f257652f2adcc37d060d1176019864110f619b432092c1006621b443591f924ae11742c0957aab6f0a3c11e46fb8062190c43d415182a21bea9b7d1f924464dba9dac04f276956d625f939aab6701ac0a781f703ad56c61af825aab5f0e0413f55ad969603345ef55ab9a4234c42468d2699db067467647d780ce1f5a433c06710cd56a601e864f24a949f600e927cab4f130499f47d78cf61f5a9f9c64f27e55696ad28a0902c62872ad2c16b02ca2802ad1c65d24dd568625a9224ab3f1aac34386dcab3b480c3ac559ba3e61d62accc47f09950bae17580e8ab2f07040fe5587841a083cac353cb8c9a0d7c9e55595a34e495223bc49108ed564e106820f049a01ec01455918bc208c2ac7c5cb07ea1d62ac6d1890859562e4048428ab131f8c40651c3a38605b2934c1e70aae49a2ac3c6230c4a00a2ac2c65b008a130c235558183825602932c16524c9560e31286330d95560639a839eaaff143c08e554d809a5532abec04f0d9955ee02d8478aaf3092c12682a6aaef143c0a55575889e114426755738cd61a5aab8c05b2adf07c4045556d8ca21b12ab5c35b0706262a990c20d041e4c82ab4c6270d955596ab28258aacf469c12c445b8952116aab2c7cb0f1650a2ab1c5db076d5586204842caabf0a0c156555d88aa11442b9555b8cb619642a355598b8652e2aabc5eb0e6a07342ba46b18e9e1ac42de5555849e093418c40bf8ba202fc05b85bd07920892aa9c5c528dd55460e281cb0051553e2ec82050b8a1ffaaa6c36d2a41552e160831eaa9310842f581cd0479551e2e29530aa8b10840dc8238aa8717ac0dd823aaa8317ac0dd823caa7f10840e48238aa7b1714a9891f70be954ee2e2953123ee17da3cfc79f10b954e62d985ad0ae90ede11882dba41a17d216bc2db076e0b5aa9bd183230e105ca8082310d9e03bc28055358a3a17a423e92d70ae654ce38f819925b154c61f880cd042d54be88f8e6b092244ca932c5c70e1e1d6c932952aaa5b0cb40a4552b8a32160429c55298dae4382a93c17d06e954961f294e4aa4718bc38e55218cc209ba190c28505490c7619083cd0639547e2f481b50ae954760bf9332a9f70ffca7d551b81860512a8cc2830741545e0cc80ef046554560bf8548aa274bdc18d5511837e0802a87c5cf236d54368ba8760aa17106c8f255098ece515aa83c41b07f61d9c21e54f58bc2105c39494f4aa0b4d04448839ca9bb537444c55038dae540620b85e10ec553fe26d80c0a9fb106c1978438a9f705f410f549582b65252a73c41b29cd4bf631492fca9f3173c1bc541f8566507aa7bc3f708794a4e9498764a9eb06ac3b291850465486e077921aa9e71fec3ef82d4a9e3106c21e47eb8f7e1faaa77c3f71ef553b62e69456a9d71b5c3af54e9821a0c7aa73c32f22f5539615982d8a9c70cf4a70c70f23c1537e13786610e8d481e05282010286080c0a7807101fe481aa6ec8370a71531626d94c4a9b70a2c95a54d98eee20c2a6bc705235d53562058760a9a7106421c54d1821a0c62a67c3ef0e1e1d5a2b1c83f0ac5533612f834306dd531e06e94c6a997097c1b754c98dae1d8aa63c0d70051531608080c0a987097c15254c1814a080aa5fc34106e5) (ReplayFast.packedGroup 6 0x410436f903ca7af0d941ef4eeb881a0e0c18093d69d833bac1c08ec0ae33056c0ff56dd8bda08f4b6e9194ae2f01cc03b8ebcae2b22943af571386625c3ab88c6a105555c3e0698c68ae1b01ac0eb492787ea249ab85c71f0ec9597615d831923be03bc367965d2b2109ae135946cae1300440eb569b866245ea8c2d1852991434e86990cf0dbe43429f1c34128120ff4b5f871527c54f1603693c4acff01041ba56698dae590cb2ed1852a014f8eb6486390e5e0a241ce40d3884e034a913c5310ead034e20580d307d259a4b33832504be0aec1fe969b031659723e3c76920191e462ee94c881a70fa4205842f1012463440391832cd20ff412f80d3068250241b7870503161d5c2cb85c70ec61b5c61040d381da59a43b48aeb2cfe097c1f4840b085e20343cd821105920d3483592272e12428c72882a3052e443484186430cde095c3e392230f2221b434b8509025e04b401b80b101a5489e83584890d42489c155910d23f6190c87b93e304ad489e24490a305460a5c88690830c8619bc9138256ae13020c63a565d85ea1adcb2e8758ae0f038417951c58b024712b82c735039a0e7ab81c19d07215c068e483d306dd58ce2e89632adff178490b56fda63e15cab74c3412d7e46f43a696e8adeb10141d5842cacd359a4076840b2dea20243b480ed07d2403449396f286ef46ec8d7815b06ed59a61a0840b07d210bc404918d2cd25022b7dd6f703ad5be693b8710adef0d0c0a7836eadeb10c421783e72de72a4c1d58b3eade30fa43ab56efaa622faab76c3cb06864adc8ca56eb8332580a181c3030ebd5ba61a091bd083e1d3cb0a56e7837607f2b72c5e911215b8e38d8374adc31c6c0c28374adbf1a1439b561187fa58441b756dd83624adab2cc71904ce0dd2161c2c32cc55626b2c8572aa4b5624a9256db88fa132ab6bc0cd1d255a7e1328374acb70f3417d56259a9a4742a93c06900e207ea076c0ed02fa0ffcb1283e9023e102c3b4842f100e20248c191f5231a5a7cb6b86bf0eb2596ca9356d796de57a4b3796b78e3e1d12076d6d70682589407683e905065794ae0819903825b64204842f100e20248c387ad045e177cb5b56d996de585c58156d7ac4a0fa45f596d5080a10bc40487ad2c362d5ab6ad617167d549e3aa952705ad5b4e23e84faada306fc2408576aa4f094c3829526ad9757a4b60d185045d5106af49441045d5adeb5b8b5cad73202421756b384a25982b4dc3fd064a5acab12c7692c4a03b2b40c40b2d95486ea80921b2b21582e0dd8366a9434634a5051b5a3ba56f2076c11f0ed258e40768c1c924f46343d691bb235e056c382967c81db0fa4205842f101246341fe876901da53ec8da8ff905c616fcb4d952681db102c1f4842f100e461cb218809231a460c3b496b92cd2502407696c117221b5c806960b07061d7a076c3e9081610bc404918d2cd25a8c3d6825107960d0cb40840b085e201c8c18b3f124e516c5ae92b701d9596e2df965aa99705f4a6556cf8b7e46dab64c74f057e0f7ab5fc3fd04d61c641b856b9880e0ff41a083e9085e201c404918723064634a4a96b92d7e5b22b5cc341084206e41cf871f0ec2165cb5c8756ad3f0ffca7d91b50b4216fc3ab8705293a549c1e5969eac871784b2156cd870e0c223c1c78302595b2e449889f2bc2467ab64d59116054df60db937cad67097cb5956c790c22dbab62cbbd2c2e2c92b61c6bf05660b52b60cba901ea3072b5fcb0301ea2c92b40d68123755af64fd8028ad775a548dd560b880e0c3cb059204ad731c14a0456b7ac362fc2b5acb6f2c362c0ab4ed69d17a54ade08b92b6ad670dbc1ba95bf0e0a1adc3aa56b1a31208bab57c7052d5b147496756ab8b961d62181c3bd06060e3ab54c41304615a9e3dc85c72d4b46343ac569fa32a0124864534f82324d3a08ac5cb07ea5a7c10a410f822a043ab51c26903020dd2b50c0f50826589ab4fd1dd235d5a76b0d8b3ead371c143ab56998ba616f2b4bc175030e00a2b4ad1cb085d5a4e0dc8366ad23462421752a787fe4a9ab47d18904615a360cc81fead17101c2048b7cad134a74100568784e248fab42cbeb237e31fab41c0c32b795a060ad967cacff2bac1d58c54acfb097c1ba567ba0b2413436f905495df2bbc0d58aa2acf30f4c1e28370821f043c014567782e200a2b3acad518b6067c5c8566f8e0a1c6cb3756738b8e1d62b38c3450e0559be3aa87570d7e171c5f7566d97a60eac55a566b8d7e2faab34c7050e361d5c8d785c716b5599e44f8811085d59962e58b56acc7136435a5661868600a2b2fd49b101959762e38c7eacb7030c11343778e0a0dda3c1c783101d59662d984f6acaf10ccb298224a77347449dc83deacab10242028b90ac93101cb245653808e039ab28c2250866011c864564fa39610c2b26ce931fd6048c763564ba48a4a948e45649880a301ab23c1271d25591605b91c8ac8703d41185641ac220ddab1fc3df23a20afc31c563dab1a485ab1dc01f03ad58e619c8ff8ac6f02f416356358d7e3fc28dfc5c7237d58ce0c58226abdf1744af75631880a1e72b17d1af2c5b056c382854cac57469c9ac562988be1992b13c5df046158961928ff8ac4710841ef5621833207f2a33c3ff28cd587e0d585df045d58760c2854cac37172ca98561986820a0c1ce5617a382)))) (q (q (ReplayFast.packedGroup 6 0x8ac18381990eb709c41cd430d8eb63074bba830d0ed21074bc182b307e617b48ca80ef28ce034c20a88952d095b3635f86d71be5525e27e84fb09b2525ab5ec4212e095a1e4fb96bcace71774394945b0b0214640d085628fd71c6c2e89772861b1d6cbba83ff01a61da4bb09673061a1064af5830d07e60acc20a87eb175a1afc36b85c72d0e224c3ac430dae3e10541f982b30d7e1b5cb4f96cd11260c343ac87e90b2e22a4a64567381a65d843ad87692eea0ffc5be83f30d7e5c8c1a084192bd6510461088932ce55c8e3ad8b7d01a65d8435f841707e61da4bba97230bd25e4cb95978b2f221ee4382978caf2757e48db96850b4657d4449578b96fa2b04b7f8c068fd703d43f554418bc2105c8c3918328815e261b7866106e51d6e3ad80d3023e58e2b76c71f0af55b1e210839cad4f17b4b76563387fe061c1ba8049043d588e1a09622ab735e2cb2152a786e20f7c12982b105a91d6e069977507fe5d24bb0875b07e64a9c15995b90d7e1b5cb5396870fbe224cb6396330eb15a1e20a91830fca5a7c3af83092e3e1c7cb4356a78dae0acc1f983cb08320dc45c882532d3e1f7cb6155b9aeea0ffcba4875b2f124a9c20a972b01a656e4bb052a781a65dd41ff97492ec20fcc3ad978916fa2b042f086bf254e10ecb538c072e46485c3dc978da31a1d642df85c718425dce0c59192ad4f0d04147829106e14a9e1e58419254e301c61096a7242d58ce06185c72c662eb23add77507fe5d2406997612f1a2df4159841507e61afc36b875b1126226c3f287e30f020c34bb996c6af1b5e34069977507fe5d24bb087052f2256e621e9749082a1064b2180f50566081c0ee811f07e65c7c0ce95b91d923d7403892a52422087abc8c3f30bc2105c35f87551126461c8c196ff045e57a4603978f83321c7c27f578daeea0ffcba484412f1a2b0420a972aaf1b5dd41ff817d29ee0f2c1b7829d04055d86bb08bbcaf171efc1df5789a93a0f2ca7b475b8e0a1d6c2e3871b17595e1e15382af00da485271bce3702515e062ee85032c015dd6bc08b56aedf2c5435f83f305665d9c20a86d7083a5dbc18687e70fd246344549771aee21d62bb7c6d707e60acc07796cd23065a7c3c88b3f2ede2d72b66c6bf0fbe21d4bba569f882a1f94b6654d983025a7a13ac40b085d09ce13a827329b15e1603881d0860710348c187f106061feabc0d7812eca5e0e0698beaaf03034cb62577f8bd60902bbed1b9235d5d8e15980cd2ec55dee20a86d706195de620e9194aeef1424097577590c25dce09186e8aecb03341599764aee3165c3b1576f8bd60734120576d8bda46aa451c0ef114513fe1a084feaed7224cbb4d1830f215d9eb8e96d8aecb586cbb1c7b10fc62182bb0d71d16dd1fae147964304e21faaadcc7b90f7a1f6c3f495b8aebf5b545e947eb8fd60c1abaec40d040a1ecabadc5b50b4e1522bacc51520755d5e15d832505e95d3e2e4974eaeab06dc9c2575381de04aaba8c5c907ce5d3e0b18214ae5f094cb97574d80d201b418c54db837a536ab95d72b158154ae0b1952aae93107421e57258d121b728d9d7252dfd1d4e34496c90db90a3e2f0841706820e74b9e82878e3e0664b6540d3850e0a3c20d80d3083e312c2118b9b079a0f2c1fe825f064a50241b782f50e0a1adc8d98adf2dfe1ee48c6871b18da171c3a9570f8b5a249e06c80c0851f249c069970f181e0a1c1e583fd04be50241b7870523662b7cba482970ed25c7436b900d1c622e6c82c81e50d123dbc03b828eae935c3cba2c7691ff146ce0c2817d2e9231b45a487b50b8e0fd444f8756924f034cb878c0f050e100c1e783cd07960ff4ba284211896097c1b787690dae40347f1974120b21d7c1c0905f25fa1a1436e88a51ede17b439b86ab124e15ac8d98b49043a1ac2ba5d2b727095d260ad817d16925d1e1fa91baae8b034cb878c0f2e3a2e6ab87c28708320f341e583fd06625c3c12f940905ea1964220873f055e01b49d99214ae87148c39687152ce15c3e19882870796097ca048897054d0a1e143970ead83105c2f096c12a015d067f1838320195cfe2478e5eacbb105cb2e428786220a1ab9ec34107350dde1fa8376ae73078c7035737847a01c48ca571387fa061c070821eae1b224c8c1945aac973f4476383051fe559162d085a50a014f8e03581d09dd7196417b4ed3a48a4a9417c437d86fa3baa75ec47d0bd213da4ecc3d305e50a1e069971307fa3af4b9b82870872303c4eb89d9023e3b4c5cd964b01ea32fc9f14ed387fa034c21c89d713b2082c9f14ebd84be5cdc1fe8439181e3af41578683242a01cc03b8239173603d47634ebd87fa10e4625825f2e6e303c4eb89d9023e01b47698adf2c8a2e6cb2580f5033a3af4b7b81d0ac8b4f34b80825f07fa5bdcb8685eb2c8a4652b80c25f07fa010401f9700ac8b554494196449da75cdc036829b23f60ff421c8c0f023e027c0558c632e722e6cb2580f51d9a3b4c24c8ed0ae6f0ff421c9736ae7700fc056573993ae2764b6e573784be0a9c08f86a118c61424b9ac5151fd556262f49588ae6703d47625731914a516ab97c15b06dd5cb6007811cae3f5c7c603572bacd22a8ab94c5270b795c9e29891c2ae4b1efc45595e8ae47301c6118b7d2e43177c20b945b03565b02b8fcb912e3b104cb34571ba07e) (q (ReplayFast.packedGroup 6 0x3e248cf4e518e6a1d223a9d7652e890b9ebb280ed0ed20dec728875305ce0b841748ea51f9e415412c87c3234a420c82c967b0dae1b4c14c827b1fc5420e210837b0bda465427a84ed205a40ec98586e51fc60a648264e51aeca1da406981b91ca22c945fd8c0f07da102c21788090f5a46347c491bb2f3a46ba728c1b92eca10840698e51185e481436b88070472460c3f280ef0f220c2c62182710a9d3946bb2841503721da472886d721062d2490288071012460c8c685ed0f221d7ca678b5d0e3e4bc45ad50838dae06e47c488a50ebe1c7c1d082990e9139460dc81dd2eca1da4210837b0dae444411c84f509da43dc8808509260e420c14c8291052e443483586fb1ca15e760ad835f20d60a740ff4753aeca03b4069900d072a2fec56083ad181d0e56210837b04161b5c82c85ed047a465427a84ed205a40ec28493071fc60e543a9438f877a0cec1c7576f807e0392bb3c61d0db95d96baf80ecaec7107421c575f866210748eb575d83424a521cfc347073d5bbebee8806ad8b461c8c1830d2a0203bcb6256d9893619ec443496b854e25ac15656c58d9e0c8a166c2cd10055a763408638abc301341555513882a104460354e185064752076c0ed16ad4cb635082ac84e7107c141832b04e61efc45595e92a021c7c367951284e70cac20b85e1061a08bc0778199265a50f2076c2732c2e2dbc0768bd301a62f1c19e840f0bc25c845f885e92fbe461c8c195e1045e57a4a7081990e3e4bc45f754618e0a464a076c2732c2e2dbc0768409084e034c5e383f5085e20243b48f89201903b613980ed2fbd4cb61e995e481db5d9cb6c96c501da0cac84fc41f2fb53e261fa97cc86c30d1caf2427384e62d5cbeb83611f12172c076843110121eb4b774f8981da0e9cbaf436186c206e41fa811f2fae03b413a88090f5a46348dd91af06ba0d9c19c979c86c303b4beb97bd0f5a202421883ad2f450ade20686d70bba5182139c27317d6034c1b097d7265a5dbc59286bf06560a0c4b782b70e721cf439a8a93054e0ab45ae92bf008649941378b5b0cba153484f90d10d9a07a47c4532dac2e2faa4b7c283065610748bf4361afc60d84bb1496b808654821c7c39d04e20c221b0cbeb2c361ec43f180cd2d8a0c0e1598860856f06e4996427381a647f4b4e8b1517a62f1c4b5896f177a08141f6833d081a09cc5f885eb2bee2ad4bde97e102c21eac3d7830329c25ecc78687fb0fde1c7c393872317de1c3415b836110be14743e1857524aa00ac36642738dae103419e83ed040a1e442ee8729114a229c8c194610f5a46343f997d9056a0adcade91bb235e0e3c064815d04e55a768fe80d32d3a2fecbb28b32ad3b47f4b4e975d2ec75dbc592575d867a5d74b62569d980e2cfcbb1969ca52b1044394929528b55f8e1958440afc35e8c1d4975ea50b1c4c94257df8f56172cb7757dda30e0c32bedd187230651041e9921aafb30fd406987ab1126586c8dd91af06ba2f1a187c2bb23b622943dc921a86170c3c1dd830aafaf034c5999617178d5f5632b82f6afa71b843ac57d18e0a1d12be7c1c126c95f363d6918d23765f2e1ae91ae84e71c243868272af93194c38e57bd8b965ef2be3c35f235d5f161f685c902d60852a70c5cb02d65382be1c8092f815efe28e97beaf83101421651db87ea172c3d6918d23b5486e20b921aaf7f1c7c2ba57bda8de586c55a57bb80820632b0fc40f2c3d476eade91db0eb15ee633f8736af6f1eb410a57b58f5e1fbc1b057b38b962ad40b091e0aebb0acc1f9975d2c355ec638b8638af5f178411757ad8042004c07257ab88aa113c2a357a98092011c1b757a5824a3872b84c3e505a95bce953970901cd5b56280847d0a290b661f282d8ad6b1ab4280566d801a063aac8c373009a0dc2953c017001a039a8dfc5e1082e08ba3e3c4172bc10c3620b959081a70c348fe80d281db585c5ee40d381da0c3420f87c701a60a0cb3683e90ed235346a58341051e46fc13a8b6f07fe202435f930f23ea4154bcd92a6acdb0a3c5cd51bfa37e2dbc5cd96b503170fcc0c551bfa37e51041f987ab100e586c13a8b48a37f2f741f48409085e510440347c781da0c3419594428317472c13a40ed81da5e940c58b9117362a8c1d587c683175e9407680d30ed25d14806966d237e5b540c58c4aa37f034cb3696f328ce103c1f995e1100e224c13a91bf18d95bceb36840f2bc21eacb0d96f316915e9e21691892dfd5e96186874387ee542a076c74301da31a2b37c61f20a91d0e3a183ff2a160c323a1c0d30e8659bc186832b22f559be18680d308361d0e0768bdd2c2e2d220c5cbd30d7e0fa42058275100e20248c1918d2cde1d642cb85c70ec2316438f818b0e860a7c1ba548f8e0a523abd1cab52c2e2a4abd0c47d2dfb17a4b7e579f834206745d7579d8ed2428abcdc6590d8909b60c3826d06e95e6603b831caf2f46843b15795858253fabc9c24f049a0c6abc8c4d925455e369628754a8e3540420b85e128e15e2e32e86c4af071ca43b2577586821c6438a9614a61f1d3c98757738db21b6c31c572ba3065cacbb0c6cf2a015cae2078207230e460cac8838901de1fec158831eae4707240e18028871310442f095e9071208bab8fc04700920dd2a92d5252d095c1629285bcacdb59b45ee568587ca10ba44ad1870fca) (ReplayFast.packedGroup 6 0x5aa2c5fc5e90ae562f69da9678b09316acc2458bb80f2121a906d20d0bed62e63478638b12f2f24b908bdab08f625cc2342c5858a1ad2c2cd85908d162de2ec91eab16b0f9c8f558b38c3a121ac58d8531155571eae385f6b15f0f2c1e08370b15b05f41015325a64a140200fc01f0022039ac55c153031d627e125989eb153155423958a78b5e16e427b58a589524472b11c20b2c45611ec238a0eb1475a5c21958a187ce085ac4fc24f05e962762e08c64b1374d043a3589987d209d2c4bc58f0b12284ac4ac58b18e1624e02d9366ae3f5c7c8645891941a162c539588fa192087a9f3c52527cd62362e08a7ab11748942338ed70cbe0dd2c44c65508d9621e132804f06e952ce20894b307256216c428adb0b0a31aac42c58b0afa2b72882c40b20cd42061d58f95220a0e2c84058838832106c8fd58818b8a17045a9587f8bb2102c1f49034b0b30144c2c587d9406162c51c55c98bb25722c3dc3ff030e61e6025821ead670ffcb59837306e2092cb4b587787d25582c3ad29d0ae14d8e1259362ab6f1a3494e95b6b0d3092cc34587388d6004c31c5871ad4a1ee29f3c34327cd55a630e9568b0df1024217586da44a15241b68546b0d7003c006811cac7f0ff4b1f5677808e59dac34c24d0549619e8989145093a39a2c32cfbb05a64012c31d03d0cda408ac30c1ab05b55e9609181251bfd4836906822e9d8f3b1cbd28fea85b7176c16d822eb0bf033457e585d80c656bac2dc18102e24adac2cc3fd0096013cb2056479fd6591c70e5857837615cac2ac51d2546137c2b95801b0021522b30c3ff04124744b3083deb0a720142fb5667a37210c2833c3e92cce5bc2755ceab05a6419ac28c5db0812613e2fb920d046161362099562b097141c60843b78bb610241db58498b6614022fcc8050bf1611e2c58a78b08b163c041850709651e0e3c18430ac77005cb1d56f784be5bdac21c5d128995fe60859542afdb00640068194af63042caa2438d8826081c1c642338bbe06ac11947138e265ec23f0d4e50fc25322a96c0a52a595c2620385e107c60acca6488a5115a47d4bfc88112e120d3c21557a388425732b55d2090405572e1fa87ad231a56f4b5580c32f451f9e2f6841d2b950e368c387f10ff608ac180838c8ecb5fb445243098dae1784103833d08225fe415988a50f721f9c3b2822f07160c22c20d1dd2381534614194d0b07f47643ac583d8cb2548ea9186c2b0770cf4bfc5839837a0a2c1d058378d7e4992b3ac17f044d2bbe5779674a93f1744a4f58358ba20892c10d7df304218e2b96c0692e5a02b2c19c28325ee50f2c18c077242960be34d8748b05b00c4b6c582b87023dbabcfc15507bd5e16c11978495df5e7c57746b3803e0d1c359570784c25c1ac14c0e1304f05ec10f439789124c1a0aac39702a960967498e1d02423b1ac11c01f00320472c10d27d00460472c0fc4f509da1322c0ec251004a006c0e983a4b037197c38e581984de0134101415582aa1bfe37f834ab02f046418e545587da1724a2a5815840a081c58158138b464b5a1b0c1b306c160468d0945ab01f0fa41d394cf2372497a305c3f9083a182ac06c71b2919602e0d59294b01306fc0348200861f0fe420d8327061d57b62e8840101c257b2c03c41d27995e0e2089782ac871054b21580587f23deaa0ec3570fb50b2e1f582cb06b60d3ca0e57f38e6a074aba2c04d05e503b6bf9842701da5d12bf4c5e92be903b607683252fd15d960dc81fca68b07341b34395848a4d1413d40ed81da5fcc1ca900c99072fec1d38c06872b034c61e83a718a903b6bf984272e8a4034bf9842701da034c08f8339080260146418bfb072a5d92641c427023e0ce420583e3085e201c4049187231a320c5d496431839320e8c19549241e533c6418c20b00b034c61e83ad15d5600e1f48758b003012c86457ff8e5a148c2b84e439c82390c24c8e3eaffb174495157fba54e5ceabaad2b72eaa00a2931c68b24c55fe615983eb0fb55c0e19e83a92e055fde30e865d2f0d5b562f496d52c090d8e1d48362afeb003c00f8192afe75fcc6344287883e0a0c20b85e12bca0a1c1ce57f3a52e5fa2bb2c0d32ec95fc68c6875506ab47d43ed835505a95fbe2cc8758afdb0acc1f991f50fb60d3cb6157eb8df21c72bf4c61f2cd64152b27c3ad2c9e51babf3c6cf2fad5f1e7dd91bbaf8e46eabf2c263054d568ead182f2afc705840c68f0aafc3165c10a57df8042006c08e475b877a0cec3ad8306afb70eb4634439187520e42bd1c6b705ed1c068ed880885cf1c04292834a81db03b417397a32fb55e9e20b97a6afbb0d241ce57db864a5d12becc3250506107cb2e53778b424ddabebc3250506107c8ef579788165e5a25ec4bd01594a4e208929307255f4687b8762aaab108c08d9554af9b007c00880e4af7b007c072521ba30e460c90d579d88365e72bd9c70f0b8e05948f057a385ce0c44076579d864a10e2bc1c5dd2f055d965c4971d17f50b9e1738c1d082a59a45d4551387f2518619894d2a33f11f426842e785ce3072886d1bb235e056ca3042e7aeca1da488682e72a262d5c1f3842f100e20248c1918d235e1b5c38296b70ebd44468d7871f2fa14436bb28c68a2035f148ee94ce99071e4464150f787ea43da3a9c3ad26c251ba173c2e70ea543de45288ad2107))) (q (ReplayFast.packedGroup 6 0x221e3339085110e327c97c8ca0910f187433381e5110e45541d752cb8cce42146e492cb273e374c39c8dcea59732642588dc697ff199c9ac91a510d61f543c587d323fe1e9414f908517fe446a923d08503ca12741d78ea9069a4afa8aac34d005609ba88dcc891a0212749cf8d0d0e72341a5ffcbff09124e4a5ffcbff0dae328c6f581e5093a4bacc7d83b097ff2ffc60285572127377424e8c9ca10f4214156869b04960f5c1e8839b210a0ab432b90870e9e1d3476090930c7143366b68cf91b2e213c6d5509388a2422c35085af0b6a11442bd83d707a20e6c4d789e50e5236ac6bf83811a11422e8458c9d1b8e12446da508ba116325c24d8daea11712342538c98a10f1d3c3a685af0cfe1cdcaae86389a5b34cc2558d2ca10b0a7468b506589ce36c27c7c7310ae13cbe7978d289eff3dfc24784991b693dfe6e384a51b5d3cbe24c8d329dc71a2c2b787369d831d3c3a6824b089e198c31c4eb98cda19bc6b84eb38d0a1b726cccda12b0a3662756cddf2b0a3752754cdc91b72124464f4ea78cbe63aa746c641091e4b0273fc3fb043d192e296864b0e2139be2aa86770e550d961b2942c88f701942ae847a9ccf137c951438d88120f8c19e8429071a201a71dc6d70f4d2b2e28580f5159538d620485db23d5381e1f986bf2b392b2e2ed85c3309d2b0e2ed959c95330fe48ed47f79012203c3fac7ad231a20140cbc197235d18562f3841d0479184e39e86130c2a0a6c7f146158e7a185430987f50fee0a6484784a71c7521fec84911b1ccd1fde39e86150c261fd4c868e308feb421414c90b48c271cf430a901f0e7a1cecc8086150fea12242468613268240b2309c73d0e76640430a87f5094e1fdc30982a11c611fde39e873b320218543fa84a71cfe0a8c87446138e7a1cecc8086150fea14b425387f706b6184c70b82a31f1d1fde39e8e35054641a23fac489225245843fa99091cea44f401998f326823ec41c0990d286a0a7c83747f58546436230ad9010e761cf454c86150fea423c14c90d88feb1fd42448493095a2b0c43f8acb26823a9c0f487f695970a8414a8e3a958739bc14d90868fef56d425684891c7638d444893f706b6621c0278e8d1c0e07fcc758aca8feb422c14c90cc8c2b2a6439e86152075184e0f486128c2b1cf4823873d0c2a124c81646158e7a1cec54c887f0fee12249a08ea7320256d430a8e7520de0794a0585290c260d74a188f548c2b1cf439d8a9910fe1fdc24493411d4e64040f48615095a48947e04615ab6a1cf439d8a9910fe1fdc24493411d4e640471a940b0a52184c1ae94311c0d184e1c083af0fea18548d2861290ff45848aa84ad2b6a39fa3fbc73d153212249a08ac31d4d18563fb87f510fe469430a4ea79f563ec425695b51c2d2b0ec80838115853a36c8781ff0a0a2b32561d90109121a7c39e95b508d600ac027990f28692ade009846a9533122492384e509d24d04c80873b0cfe1cf4ada938f001a621c02780511d1a121cc8781ff04e21cd4152807f31d614541968333066e08ec54c820725962b0c55b92cd1d820df636b837c9d1b491cada8e8d091213a49a0940332021cec33f873d001a621c0278051090e643c0ff807f31d614547538e3b2126423c7bf8ee31e5e419402b835d029a090c47097269d4f0a640a14e8da8061cf47468ea905323ab2746d4030e7a3accc808489248e4d0474681e90e763ae41c0938f00560144a1a8ea6a48f4e6c923873d208e126c81652478e7a38c289bd247261539be7379137227a125c8a65137893612b489b4e6f9cea39bc2498e66b21f643c73a81ef1c0d643e0f881eb1ea9643625390d8a237446c253913cb21700c4a1a5909b21239d42489128b213123424d8e5cb20f469c425590580d202b2c81c0310111640639e900ca4f319ec93c46158e2218549f85277a4ee096ac7fc03d04b963f6b4a916eb1f7102c2ee950daa1a6262c58d8b129a938fe2e685469c7b38f42468e3e8edf176c2fb876f2bd163e61fd9834b1ef178ca4c443b87ee62bc21d55c78bb2571ac7ac5050a1629dab36c0192cd963ce24881e5227a4d047d858f187ee62bc21e525187c61afc92858ef833a103c16d58ed8b9e089ac75c5cd232559061fe825f2c81556e007800d01425aaa9a3d55b0d861d3c9a35311ae8e4c4411758e9a8de4c44ae8575d867a5d72c73c50d24995bbeb778430b1cb17641f485f710a621548c1918d29aa1d5cc71c71f0e0a1d1aa46c341291963861f486bf296e5a12401c2b310065322a6ed4cf0e1e5372c6fc3ed04296376442872aaa2b1744a8a5571806255c2119c40f046559962e19664abd70ffcaf555f18b9a57c2ad8c0392b61554e1f69552af2b044cbca42c38db20b0abc9c0311f811f3e03387ce9ec7105c7b15489af2652221c3c411070d54de2f09536a78701c49e1559d8b865672a82c0792a09636e5aa857d16a52b5ec6d8c5f0b162b5ac6dc58f0b122b6a5fec41117f9631e1f398c684d7194c13558d98b821ea62ec87a90be9635e31186310d95635672b84a11ce1634e1b898d1a3520dbac67c3f30ead63361f88216b1970fa4964559bab3617d2134c18104d20dbac64c3e92d49631e9b08216a7cf05c49f358c58b8617d2c61c65f2461613607a984cb1831024ae85181a92a56f41e99180a4bb102492e56a981ea) (q (ReplayFast.packedGroup 6 0x18f634890850d260ab4343884d195613b4433814f110e322443d863d0c7e2ffc6fa487b805a1274a11887b10e207740f8878b0f9e4d5c0388cc69957219c2a294109913421434982ad19123b0431e863f197237d4171956899131a448428693055a1a1c4268867110e12749564887893a3b046ba81f1110e00b465882e3257e55346be885b10d621c492b878b263202346bf811f0d0a35ec98e971f1989221e6ba81f1195621ec172863f2a9a35f2433c86719b200bc5ff8caa90cf32cc24e805b1d82219c3c6849d005e3394671884319d61a143718ce690cf32cc24e8ec100a23224017888719ca04fc1718843219233ac65e868510ce339a659c1f103d63392655cd751af207c431e887a9913127440b4887805a00bc655484f8dbe37d2426c687210a1a4c1568691192242147608c9d0932210c6538685109d1a1e76090850d260ab44268c990d0e213e65d8ca2909b421434982ad0d223b0422b8bff109a35c46e580590c7a1b7c6e68685109e3742426cec10cc6113c3a785b907ba16bc2d3824b24c61a1c42688699bf21b7c829484d9d821a1c22b884d1be635ec31e8059109f21a42588886909b198c22b86df0dc633d46ec9281280e1f5465b878b005a377c425c4b12add1a4684286911b2a3b044258d970d021a1c156884d1b39212e3488d951d82212c34d8d9c90971a446ca8ec1210a32546b680590d261274156866717fe36843b692f88d2335b43488d97109636748428c9500b24d9a425c29f1b011a463a7874d049611443488d9d0cae5a72348cd6d049613b48428c9500b21a446d584510d260ab44258687109b368c36f8bff1b41212e3208679210a32542238059048a1d3c3a6824b0c7219743308da11b4e506c377886d10d64c548d286a504fa368c17f86dc8d2311443a785b90e9a0f742d785a7268215bc345926309121cdc31d869f06f609fc6ce44eda10a421c14f84ed192a35b46ce8cf900b219bc3488dab109621346ca93a310e21e2c6e481e71b3521368428c95053e367442580590e9e16e41ee85af0b4e092c227866324c6365c3b685af0496113c2d3874f0b720f7433192631b2e421464a829f1b3a212c337884f1b4e213417292f91b41213e42d8d9a909b16bc125844f0b4e1d3c2dc83dd0cc6498c6cb954d19be00bc9348d9a909712a424e8d951b2e1a2c7604691a10a13b464a8d6d00b233e4843829f1b3a4ba43ea91a50f1621ac348884b0962366a425d5fd1b4e553466f802f28091a46843829f09da367417286910dca3682348d087053e13b46ce8d6d19f24ba43e891f9210a325417282e31b4232cc22d884b093a1a446cb484b8e3e4334348cc890dbe368a22dc02d0c7a116a276d087053e42143a7874d0496212c38f884f109a35dc6808059250207943e887d50f161a446dc84470066022c0428ea9094611446eb8865069a32d4664826309da18e2664c679048a54841378ded0c7619743778de9262a1a942738dea996b012465a812109d23322348c29f1aee4a043ea878b03ca1c7c76084ed257e0d3443244ed853e35dc02c82e3196a00b40428121024e33246eb84e909da1a42426d08719fa2132684c6df1af133f636f8bff1a7533d66b98d6f2b4235c2426c84b210e213c3358bff19fa35e467a8d7b0c7a1b9402b81e51bde1a5c435887124ae1e2c4268dc91a1137be254849d1a1332246b84cfd97fe19ac02c808f234a21ac6848d051a064be437284a9093a322467e4bff8e9e2ffa684c059011e469443587d50f1619ac0f28865069a3424434808b28524be431d802b04de0b941718cb69a13079402c808f0faa1e2c6e484b1093a221a644c6871d824192443cdc71b6a37843438ec0909f0a7c8428c9f192232244438cbb19461a1c64c884f0932327265dc74f0dbe32845ffc2e52f15221e97491a510d642143a7874d04963b0464b93751d1a128464c8c9b08a218e432e8ca10dbe139c651484ba10e0a7c842884b110e327c6488c89194e19bc409868b234a3b044358c9724923272443c4510e9e16e41ee85af0b4e092c4438d7719ea35fc02b81e50d16498c76086611ade35f46e48d7519761e22443c059110e199c3458def1a12204c0f287d5234a1e2c4358bff096237926e4c4a9281d221e02c84510e9e1d341258ec10c7218ec33088871b9219bc02c95af0d2e33ec6838cff197621b26e4c8871a0236e46f681e50066022c3c48ddd197747e49864887910e36e42538ddc910f12c42548db49097421c14f83d707a20e6c84288871d82422c7058dc91096327c64893c9192d212e6e4884b197537263a68d011a1233f467d8eb90e6e154423c92f51d19212e1c081e52236212c4098dc8a2371d343e987d50f4a1e2c975808b0aa200cc39b8dc0997735dc67a8d711ade07943209424910f42147059087053e199c4438d77192233d46b8849d223632ec3c3511b83ca1274a14808b196200bc1718cd92a9a35f49cf886b1977495c9a68d74910f199c8428e0b210e0a7c44386851bde329c6848dd1093a204c0f287d5234a1e2c4358bffa852022c9cf8cbb005e37ec171954d19d5221e33390851c16421c14f83d707a20e6c3488887070232246808cfd093a1db488d48878b5e16d42b9866726b2469443587d323fe187414f90850e9e4b2c88d8bff05fe0c943628887248e327c65186df1941) (ReplayFast.packedGroup 6 0x363e196810d306535ce228845527a135b680990230922389a680c5db081e4832673c451089e143c663c0a9099532ae211919493ff11144ff85cf123927fe4ff924c9597173c92649ff8a1a2774228844f13fe32acad58aca99571144694848f0c9634da565cacb198e11443258caa998f114c22a85fd0bfe16f2565c9ff08a240b4246904693ff331c228844f1595111622789ff08a2403c222864b202a126480949ff888a192c4ff848d091e40f24ffc44508a2192c81284a52045192e22889ff19ce40b439f8613205240ac8118ffd0dde129c71182a11f7e0d6c3254ce793fe1234673904699fb469ca004ce793fe123424886130e7e389c8219045200219dc150829b1f863f6c01e8067070658aca0049ff88a2113c80f900f0e7e184c80d901d20263fec37786770936388414d8fd500ce0e0c4ff93589597403c249901293ff1f4c4248e6e93f712a4b9f49019a025d1a46ac24704921f6a458c413159511164ee8d73088a22c44fd8ce713fe440466488d519fa27fc1088451004e005422784cb014e24040c781631e9533f64588ce713f627fc88088d50a1e2772673c9fb088a35cc6738cfd199227b267ed02f0bfe411a673c44519ce33246998d310bca471a673c9ed13f7339c4fd4cf9868252524fdc9fb116335cc2e58dcd088a113c42a8cfd1b1d11166b989dd07ea172c1028445198e364c2878dc31162232c6b685d50bd217b467c85f72b3a27cc49f88530d7a1ae43b784170afa146439087252ac620ac41680f10ff935b66b98cc71b86172c108844f1b9a21543d6918d1ada5d1c8d785d313da14c46d74dcd8bb217da6e1c027003a005401196869b7b11442278db38d4202ac2674daf9b6a36cc8e34cf9889e17546b985cb0b4233e42fb88551b1f35b44f64cf99b2635cc66389dd089e115428788d5220227fc67c97aa998f363c663844f0bfa17fc6918d21238d36760ad97469b2735cc6c7c44f202135ce6b989dc9b171ebc41b85369aef102c2164d738a06113c22889a38d42132246ac8d501a6268a6b6c7ad231a58bcba34d01a3ba563a67ec7ad231a5d1c29991ae99cf113c22a85cd19ce33e62a48cf58e0a056c08a4ce7889e115471f4ce3a36a563a664c52d0a5e0452663c44f203d331686b855d1f0d192e326803d24ee192a042c1210109022602a8125095e022202bc057006207940454cbd87e61afc2e1875899770fecaf74a99864e2a62655ccab207a40bc24a9022996b32d47b08559205532d62ab85551ed932ce6598f0f0a5a3c72659c5310a5e406a658c549295a152a655ccab206212648104cab8956124c8124ca98d565d9c3614c9fa69a33e264dc1f11a65324e1fa879d2b1d32263018768990f1ca48294bff8e360dca4d7c6df1b99221e97991e9249121ee030935488ef21ac92b866d08ed07ae02d802f03d6022a433c74f06265c9240ac81524ae11da343cdc71bba1254756445788ae1a1a365c05703ca372222bc24b08ae213432e86cb05220a546c58d8d1b0e1b7c2738d8e8d97115c14882950d96219a343c6871a51219e22b829110ce19746c648678d0e115c148824b1b0a21363a7874d08a262e2365c6e51b151a1e842868708ae0a4464946878d0e115c14a8d368d0f115c148866d093a1b2c331868725f21d3c3618d8c8d97016c9b384570522360a348c74d0d1a0e6439b463d993612ac64e445b80e248d222bc45708b634da22bc69b0496195c276829f08ae1a44842874f0e9a3b0431c863d1b5e00cc84586cb0e7a374a365cd711ba24a043ea878b2ade371a31ec5af07a20f5c2da863d09221b2c1ce8d930d4226bc394857113c91b2e31e84910b4e16d439e873b0d42151c4f08de70a5a37f231ec63d1b821cf46e1463d9ade4a043ea8823263236d222bc45b0d2242141258c9f0cae1a6c7608c9709da115c653873d1951115e64c8c9107064c1c22b908a89db1d3c3a684512d39116e34884ed210a1a4c156863d08b6324464b92ab19321b2c02f8c87197613d4651484b80920b8c3b6c13321911b2e84292ab193219bc3a686cb10d646940479359194e0dec77146cba10a508464e445b8c7a421434982ad08b6016c9b3849d0cda212c343c49d00b61db222dc63d210a1a4c156869109da092c22d8d6f1b5e01643439281234a21ac42684af1b62139c6de86df0d952136337884ba5f21b2e5ff8dba8d0f36bc3a68dc10d0e15bc34593410c761cdc244837b04fd116e8428693055a1904254845b23f221b434b94230cd23ae45ff8d7b1af2139c3728d7288b71a4422d84a90c82212c3c5887128461b2a425c69108b612a4425884d1afa4e7466c484d80b232cc6e4484b8c8200cc25493130a5213b4348845b109a092c026814f0d9601644258dc903ba064c1338d290e9e16e41ee85af0b4e11449318de4909b12a4320866b0d2e21b443591f9234a4a04365cd7d261a35d222dc4a90c8200cc3a7874d0cc22134335869710da21ac43891f9234a1e2c98992810a521c74132825f06da1b2c66c8d7903d6116c045808d1962015408f90c91989213633084a90c821d3c2dc874d07ba16bc2d3824b10ce114431c92630cce1a5c436887123f21e2c989884d0a520db438e4867895219040198d71284621c43c5884b1b8d21366bf8ceb00b207ac6e446878e9e16e41ee85af0b4e37046d7845124c5))))) (q (q (q (ReplayFast.packedGroup 6 0x50043e2956e9b7f00c402d95710f121e1c911925728024c1439e8dfa9af334dc39f8d4c90b32164699849b1a51216669b8c891a9a0a6439e869f0e9a1a043a7927d111e154439f8d1d1a26350442c8d46991334dc6448d789b7b36541ad8dbe9af31d343a78d73802a61a44ff4c899a6e353422b83c907ae322439f83709913353469b939b0e7e32242da85a70a8e348c6a08d330a5a30cc4cc848d1a521a7c2764ce987565e9a644c73f191132ae1ad8d409913115c6c08d5306b63642636c45718da355c6b2835d19a931b6674835b06be337a56fd101173d27fe34d933c93db115c6b3835919d5050603580ad02820cdc64449e5b20e50024eac6e12b1d273e02c9902938f115c68749a3a4c210aa4c7c4570c8618fc6b2463d8c7a12bc2588dd49307169c2da938a92c74bd442d495b827a5cea49cc04100d607dc056491788120f9c2e28915ad2a085a486c3ad2595241628e854691f348148c4964291d7142c8f5464b802a0be417a80b7243d188e68a91bc8abb005406d92fe89ef03540c6444fb10a113a229c01125bd113e6368c6f0b022b7a00acec1002911162ae90228047140cc294015a726111432580150046113c48b402388a64bcc01144518d261d1a011c01509ee008c227c5c30d42114422784c90a066392229c705002a170cb788893113a460c40285d9002a13dc3258451089e17dc2818d731346279200ac4f7088a005447589150b0a162c4ea89cf0fd64bcc2ec898f0e0a0fbc2e18757112622748c3880508a617da27bc01511e2271a229c8f908a2114c28184f70bd217b431148f18b8661fa465c5c52bba409c00e4635a7562152318c10908460c7e15d8329063d11561f184548c470054475893924da275222ac3ad0859009e2f58caa803b0f9c6bb4015802a009c19a89ff1b8623e431a85d9003a23c431184551195188e00a8027066a18c431180df0d864f6a465c905121a461418646358fce009e4658635002a0c9c68a80268c6b256c104802713fe370c84385d90b8617dc42991832992260a013c01507f223e43188623004e18d420d832705761b0c4f683df2fae56fc1a5495b93fe370c28585c30c562432484c5d9299118ae20a8e3a803b00541fc950b002a18ac00e8dd291e3106c19391de8d8f3f8482b83051db1115607788f92c9624321b2c0df05e5005622289ff1b86005448486c70a063632163c3f12e9d008e32588f0802b258c31886230d8a406c19b832b002a1154013895b0046039c73f819307f61b1c6de91e5091208246bc86310c56188c31a844f058e608420e962307be0d940a8903f1f8e405c802881920a147964ff88f908a2145409d813f23c9406e80d83fb0d8e4d9c2878dbca6cf11541fd895b0d8e009c00e801500464efc73f819327ca10e420e957e88ab1b1c9b385d123e204f409f844f08aa406c2a388972ae94d9e2e883fb0046595a936c4172ba136f647c845100465914b2b495b92b61b1c4ff8dbd0a29200e20a8802a433081c20b95b892f7486c90c495b866e23e44ad841b2a160f14a74495b8d8e140c4ff8dc31b7a192c4ad85d912f61afcb0051e5ac8a47c2663d47d197927761fd94d28d8f27fc6e186c7198e14144ee4cc792c6635c81946c78c62188c363926d13fe370c8438451089e331a6bcc8f908a2629c2d788f908a2114c6bc85009b1b17647034d7993fe18c431186c523ca114422789631b1a372c6dd8de902761454aba829726ce019c6bc51e58d42140c32583c907a2256c4ff8dc30bb21afcb0091e512f54efe00a8023026a039a754c3db1d514e8e24a84af1ca54e762e3851902ca53729c9c9ff1b8527862be85f291e327842c588f0a6eb0fdc9df53558bb21d7298ec4110f4d4c6613782ae995704246555313b07e5402986c4092d0949b64b190329e97101c2174ea988ae0bd26f9c4170f51339e053814893e7508c936827a8427056c061821293db115c1ed83c9064e0bd249fc3fb2a1524761938df291f31b3c318862b0dba24748fe8ea911561efc40289ff1b861764228844f08aa24fc20b822f033262fc4f995d111f254544f685c11e9524764ff8dc32036339c84386310c561b748fe86cf123a1e9c20b893ea5e71744bd552eb87f610e2974c409259b0f9c21752cbb1824624ab049e593ca23c2956d189240927962c289e4a55717141f38e34921b11144864905888a241293bc49d1ca9499e813842c923b171448e5263884206e49fe52478e36587291ac283054d20e6be288390a7148363878f1ca3df067478051e999663c528eec2b328ed472e1fb94bea38f02940fc51b99ffa387c24e9002a36b1244714479d87de1e74a675155a372533a88dc5eb30ad435e0538202a19b472c10a508b88320e6a843c50b1195421620a87a8a0cb142c2fb501b8c9627727eac8551ec34634a674f4b8afa17d2771c7690e893b063258dbd13b93ae60cc916c9ae7535438f8d729d5b1764a6a4ea9aa0224fa746c32723dd38fe1fb871c92c71afc4b14e0b996a3d92662ccc5217137f620e94169be7106c9334dd3aa264852325cdd31bfa12646f9844f0c9640526fec44f1be611448074df39ba6123425284510c9640926f7c5e71bdb173c3024deb8b4210ca6e9cdd30c9640f26f3c769208d374e6e9844f1bbb123c8094dd388a2408a6d7d0a9092242e26c9c0312801) (q (ReplayFast.packedGroup 6 0x11ca1bfc4570aa215542ab8d670d2233ca144c0150646050402b863d049a115c3a7874d079216bc1eb85b50c860dfc32f91a90c720dbc333868d0d2e15c4436922309ee30d412d8289007230943948cea89ef00541918643028218f43a6874f049a015c1bf865f0c7246a434682cd08ba62a46cb835919c111764f68daa86ff0054191814100ae0934349874f0e9a0dfc32d86390d1a1d1a1bfc3230c860504166863d0d260dfc6d08dcb1bea19b4960835b10da21ac91192570e8e096c9a680011a0611e42a8869086ff115c1eb83c906e20c8c3218141059a015c31e837f10ca31b433692c1009e21b443588712446495c3c58259269a347400a824d06b655c465c8d07194a01dc0a781f7005213dc056437f88ae0f5c1e483710646190c0a0863d0d7e095c5e092231d5221b443392c1135d0b3602b863d02820c8c22b8d5f1b36190c1668dc7258221b4911924b19ca46a46f19401006219aa166c32308ae357c6cd8c8500ae18f40a0824d0d260f241eb884d1122196c32f8ddf06e2378c4d587510e8e1cd438f934123f6309467f83672eae10441bf8b8117820b34af440578c7a0504191845708ba357c6cd8db50d0e1a3c3c4886d0d964d0467f80570cd51b2e22b8d5f0c8655cc6f2468f88ae21a46af468788ae357c32188871b8d117631e81410646353434389c71a461b2c6cb866d0c861174960936d192a21b44358cdf0d1e495c64f46cb8c862064365898308ba373c434881a9307190c64c8887a58221b4434d1f927fd1b2e3658d28903721b4ab987391ba11b2e40d86430cda4b04436886b24ae4d34365829719b51b2e677868f829e07dc020936e8d0f18f40a0832308ae1a1c6ac8d5308ae09344268297191e00cc22b88671ac619a436f88871ac219646b2468782820934426863d06461a1c14b868f10ce348c31d88692b521f2c911878b10da4924ab98669194637e436593411a0921a6164861f1a7a1b7c69d468f9b2a00f44338da30cd21b7c4438da10cb2369a343cd8106461a4c22b82af0282093442688910d1e18f46a686871b06364438c881b002a1d3c2d785b50e721c4c2ba886919b6010495448698b6a16bc2ba81f719a51a1e40c8d228c7b0504191863d0d0e12c42528c97052e360a343cdb5095219ae4348c9c8c7b35341918141049a19ac343884d0cb6377c31e8869852e362231ec63d09ce21a2343c6931b8e424c34386df1bc2219c6c4466b89621264255866b19323714ac28dcb135e219c6c2466b895612c434989830cd618f414b8d868cd701ec448868f08ae0f5c1e483db07a2139c3358ca293070934426865b00f6224434784b108ae0f5c1e4869307b60f4436f8ca1191219ae0228297243a19acbc39581015921a636f8de082830c8c349845702820aaa427c5d9112622748c188050ec61b8c2fb4813874e5f020a0c3230d26115c0a082a68cd710e4288876882830c8c6a685af0b4e213c40981411a661ce44348d7f19b219ac9b68d6f008a260a434cd1d0b4e16bc4098141138e34cc669866f0c86492c0f7835926da1f2491191ff10da0ebca1183830956126439c8dd11bb63704ac284e710d1204e4e3874f131e366c6ba8cff10261f44911924b19ca46a46da95a905925e6c35f8dde931f344c68e8cef0702018c9d08d23008a46a44c1484f8646353422b85b90b5e169c2da898f109e355c6af8d5113fe31b40a08cf30702018c9d095af1ab212ac24c8fc11ab6139cac28d630dbe35824ffc4571aae35446af89ff19e607a41c092da93ff115c6b28d5f07ae0f241b886930b7216bc2d385b50282152c66a8531186612643a393411ab5213e19186931a9a16bc2d3884f1922050463689ff0e8e4d046538d7d0a6233624ffc5a70b6a0f5c2d781410a9631b422b83c906e21a4c619989b13fd050602081f70281329e191866f1a9a213c4c789ff284621b44359223234a096c12b803707e61afc000827d04fe539415986d7070e1f7a4ffc5af0b4e27fc7bf4c918d2616bc2d389ab0e8e4d046e393ef1b6a27fe022814103ee260a427c32313fe3474427898f1a266174677484f9a5a140c2738d33094a213c6d18d950dbe3662427c84f1af635bcac28d08909f213c6828cfb2b0a1b7c681484f8cde07a41c093f10fa647fc1d78dbd06b656144278df69913377c2558dd893ff0c8c7978d291a3a34cc689886319dd0c8e69b8c8905460c8a4d5cd9b06b6378a4c8ccab1a3921966e7835b1b2d216635f8bc2864734dc6a68c8906460a6442c873f194921666488457191e32543a7874d07920f441eb870506b60dc442c873d194d216600a871f07060e744c589fe864734dc6448d4d0532115c42c8d5f064635e44328d648647115c6a88d5707b60f441eb84ad094e126c7e08d591aba13a427386550e7a13b466183231ac60e746b38305070625ca432c4571aa201646ab85b90b5e169c2da856d1ab219544328d5b10861cf46b3486588ae35446ab83d107ae1cf4276839d1ace0e0c4d548599a6e32246a68299006221646bc873d1b7e21946f28dab1b8635fa432c0311ae21cf46df83d707a20e7422b83c906e221946cd8d7506b60e0c612486588ae0f5c1e483711a3a07c44c8835b10c936fe6d38de31afa37ecab79273250126466be835b103226446b7865509d935c66998d1d006236fc6e78d711b87) (ReplayFast.packedGroup 6 0x9ec13c8ffd0cde00149a09003097e387a047d583011d0a3e1cd80cbafe60e72047c0cb049a094404795c112520a3c1ce8419083e255447c894a851f0934047824b051e0ec60559710851f032c1268251011e5704494873512d2177c08f824b051e3edc7ee82590f9247fc1d8894b2fbe5cca1d8c24d1a22344c12895c11252077431686250c6e0dec20f95e513060ec40cc83e108125a44117428f84a2032c1bd824d011e570400d862d0e6a121c147892904a20a1a147c929023e092c4a597df01ea3b547668ec32ace4c2a047c0cb023e0934009801b04960dec46d828f015a256415580831c56386470d82590f8646949858e23111e5524047934106a338240f48e26811f24a41268e1b04a20e74717841f011e252cbef80f91c010a3e065824d04a20a3c1ce84030842107c494966912950a3e065828f06a2343e4a584890c6618b4126824b06f61a8436e86d7209e3f247ef90490c9219bc69b869686a30cac3509578851f1c7c4aa873531f625a2065c0cb051e0d42481cff10f7b0b4c7dc435186a2033412782510f7a0f7c48c88f507fe0fec4ca83ad13851ef610489188a7b14f49a143518c6618941258d0f0d8a0b4c69d428f8186047c12680130036092c20c8421083e5f7c19c82a52af2593426380ac8197033412682512b82374448180cb051e5cf495a8419121623e4489428f819a093412895c11206047c125828f06de0dc40fb986905560d4439d839c86a3106420f8338851f09341e0828e81973744066824d04a25704481890f01961ef40cc81f70382248c2ef8351073a1c7c48184172d950d463de819907d6240c103811f0806107c11797df12161ee407a82b30fb60d4475d47bd87d6240c08f824d04a2092c95a97df121603d41598ec3069e4862065c20101963744066890f1bb2092c12682ab30d20944ae089030c6606640e089230bbe376c16987bd1c5a5e6c71547bd8d26240c0908127045a1ef43c086ec9bb70334481811f0036092c0108e1902423b0c116811d230e0cac403930d12253766125824d04a257040ee811f003600841ad8fb71c3204840938ec31f82047427482ff1f7e5b647e14dd19ba2030ca8e94fb1bab265438789e89ba70f041cd4dd1818653ec31286372a3a1c74319824b1f960b4c36290509b9f10641fd91d09b97235c06688da87230cf41c84dc7813e09841524dc580e201e49b94dc38d7e291a3cfc12d0f3e17da6e0c017001a03926dfc735306536f6ac6822e9b6b491c91296e09b07005c0068d829b57516438e4da78b8e1ffa6d1c4092d225aa26d0c42325cd366620483e722ed365e0cf858505b5365608593849b23108c08482389b13108c6964d87abea201a6c2d6fd09f6066436796c09b07179c5e08103047536062c285f49ae30fec2e794391ae210ca6bfc5ed1afb4654b9b88689af7175c66a4d798a4a07142ba4d758b0a575a6b8c61519e657ea6b7c3e9296e10ba6b3c3e7019a5a54c66477d8bb217043be94ce9acb11f4c5f41138576036408994fe9ac70f9c866801c9ac31eb48c6910c9abf056c3d697469abb152cabe85469ab70434a964d59a30e45b26a9c40b1a7b0f8c2e587529a6f21b44359223234a495400093589a5b179c9738015047934a620595c8907317240b588389a4700c402c959526b1220ea0086ef0f86220c3954d09870a0e0483e4d079f1a0e0c7bc48d381da234a682c2e90d89340e0508097005133fe98f92d699f71cd40e0857699e702dc023801499df4654675c3c10449214631383410c5218744284ce58df2150438e4ce180aa00b40424125a0723b640928e2e99b71fb415c4cd58b8217d2661d747238656f21ebc3d70792115c1b7871c9977178c9bf4825904a514209ac1352191005600a91969973005465d4cab802a556a653c01530e5329600a98a299470054b594c9f802a58fa64ec01530b5326600a96aa992f0054b304c91802a59da647c0152d2d1c4e00a871299130054b914c85802a5d525e0c01526f927fe00a974a93db0054bba49cf802a5dca4e3c015292d26be00a96dc93570054b534991802a4d3a4c7c015256d043e00a810e930700549dc4887802a5ba2434c0152bdd219e00a948890cb0054a574851802a5852397c0150e5d213600a9550903700549044751802a482a365c015298d1a4600a92068d1f00549e14687802a4a0a31cc0150c7100a600a80288cd719bc02c8643006219ac9ac868701160ea49f694228d0f190c980466b8cde190c9b4463d80b24d7c4e745b9808a12e423544f7824a49aa1bfc37f1c461234710437f894e126c80743238b861764acd42cd8a320a262e394dc82830114234405786561da2029c05702820934029884d0cbe115c1eb83c906e218f4618824d109a197c4c889c680a7005416680570c7a050412683230d26115c3a785b90e9a16bc2d385b50512356c336837f09ee0d34335868d0c72214431d8c6d2582013c4359257269a55ec23c8cf3191e014c030929d0732053c0fb8cc3021e4842335c5b50b72115c2d785a71ab60dfc6ab874d0e8e197c8d4871d19aa14a40f793af0b2513de0a082cd051216d42dc84570b5e169c6ad837f0646015c31e869307920f5c27b871f0ae230d4c68874689ef00540a082cd051216d42dc84570b5e169c6ad837f064618f4126874f0e9a359c34686390c76))) (q (ReplayFast.packedGroup 6 0x1c7c8ea88d111f2261a4f1c40b07c60eb4216880723060774126890d2eba17743c8893129aa24ac38f841f3039260e0ee80250036074c1268251117a2634496899d11f25c844b892b51315256620589258f2e533a491c35b022922562e68600885309341c384290b9244044c6892d081217846b1931106ba06640cf898b0a9e2672214c90f12260f5e2e3870f22090e1e46f910111ad0c0e0b18165121d0a3e0e0854e84ff17942868600846f09fc127824b04f20a3c11b890f07ae2634202830323a2355c2e58c93318e1adc06182d305f6253a181c303046e09e41eb898d080a243c1f388df051e0094009818d049a108c4b88fd3258e08d47648301060a10a41c38806860709e411b88df051e009400d830287af09e411b88df051e009413f824f0036094468e83df083a0c0e0e8892d033a3d7211bc30311ea0a3c012801304f2063413f824f04a20f5c1ef823702c23c323a9c3ed0ea508de19e82372f66247a11bd75d1246100c19e86250026147411b91930a9a63ac2d0892508d617643cc84b70b724d8a3ccc5710ae61c7c0cc94b4846f147420186250036009438287390e7e4d8c11b85b90a9216843cc8575122610740e84237803600942bb8571046e07423ccc3ef0b7e1d5c3cbc89f102211521ebc6250c6e16d42d78cdf18da014c0b083d70e72366cbad975d03da248c64a845d897215c2181d00d051f00940098279031a09fc00d824b051e07441ae841d23a21e5c3cc835918da0c0c1c1845d0e7235a23ccc8df03de34ca3cbc02500260634669435d86ba0ea41d388e686bb237c1d5898c851f00940098279031a09fc126824f04a20a3c1ae83df0f2e237c1d5898d083a47bc4964797804a004c0c68f0107520e9c473841d083609341258381070a3c8c796835b1e561cecabc8337195a22ca1aeccd90702333a181c24d049e094412583a9074e0d644738d51083a0f7a147c279049a092c1478381070a078446f835d06b2418c830428f84f20934125828f1ee20d6446f81ef1ef90a3e13c824b051e0ea41d3835d06b2235c4738f751eee1cec39c957929e20cc446e91dd12b10a3e13c88df03de3d9213fc01300360094105820904f2063413f81d1051e0c0c46f8ced12590c0e012801b041609fc0e8824d04960c0c6b58d5519ee33741c5835f1b52369439c8dac86070934125830306b233c41c08d4e8607335c1c08ccc851f009413f8013041209e40c688e31222262c0b08cd084ff0f3c105812884f3004c012825104960dc41b7871b031d04a6126801b004a094414740078c8609fca114005823e0934009801b04a2092c010837b000a001c3828279195e0e6c094837119460dd41fb80e303ee3a3c74880ad0c9a122474982a306723a7417f866f13e509fe13f886d00024f3a094c24d04a232bc1cd89e304f201f4002894f0f2e5524ae08895130604a43cc91f5129e0c0c4b8498393c632bc002827900fa253c8fe8796912b006c01280ef23611e5e128892d050e24b4128897113060acc2098129112a1e5a657c9e304f201f40038705000a092c210841f315e24b44c189711c6e590a4f1c007000a047c009824b0042039c747835b1d2909e60038005023e092c12682a5055609441bd86a104f20ce417f841f2bca0e749a0871f0e6a32bc4f18d131a22386c7ed849b1fad344e8008ffd0936387a688c24b1a22388c7df902303e2642a688c62504964c2c3e892231a223f0c6c98e269a234c8c1bf4caf849a092c7478e911d2a3a6c6ff8e9903e260b213cc24d00260944125802106f610641ce839b0e7a4d047bd83fb01c63a3c7488e951d3637fc74c835b03e244da003c11f049a092c0038419083e32bc689837b000a09e4003811f078218b4312824d0026006c31b8021015a34dc1d081fd0a9e1cec8d484871a2234ec071817d0e3934ee7488e951d363a647448e9d1d2e12944314d379a26047c009801b015a07741bd8005000e108420f83c10c5a094412581f703820dbc2438cad1a6e3a547418e991d1e0d6489b4d37802600840734cad823e5f7c126824b1fa63edc7628cad1e11344e08f80070832107c35083392af13446126801300360084056822303ee038c7448e911d363a5c03193a11d260a8c74e4caf86720a92656c3591305001e13c8005023e0934009824f04a200841bd839d0736001c0718caf195a0f7c74a824b1d1e004c39d8e9b26c63a746878e8306d607dc3664d0f86b2492c0f793f8800f0934128839b073a001408f86250026093c00d863700420dec104873b26c6343c64b83df0e3a174400380e70441278e4de98fb13c5001e294824d0026006c10d81f70a8a3a4474d8e9d015a3a5c3378489000e4e82687c0210b4e0f24b2b42799fea0084009801b023e001475080e31946350413c90090672092c7e58d411a7e18cc312824f04a2107c1ef86c50436414478e83590d7e253a4c1c92d01ea25c24b4c8070b2e4daa4acc94f11b6058448342798412373a047c1211c610016002808f0496560cc324005811e047c002894b04f2108449497df01ea3b2213cc005049a023c7e9824b1f7618cc312825106f60e741cd82790f8646949858ffd26821b146874279806e49543ba864d20061cec80440058496023c7dd824d1fa618cc312825106f60bfc20f95e5073a00143e8922304b21b148024005a616) (q (ReplayFast.packedGroup 6 0x23ee2ed82070eca106c20c841d080618cc31686250036009431b88fb197a224c8c1876128b61c7c4c3851d0bd24b5c3a38575194e07446b981f70a990c2606587650836106420e896d128e26ec4c48309134123ee19e83ef1005237e35f895e91af144c36447658eca10e41f083f707f622d44a795790882241c126825104961d9c39e896d073a254420885d90b9625044528855119f1d8c37085f6916b1afc3b248b382120c623b2c6332af255b47f84429849e09441fc8d1507bd0c0e28692ae846f1794a2c40cb82520e1c0128765002604a411b83fb031a1d9c31286370196179c6d594590c0a11bc18188df11ae23ec0b5842886070c0c4cc891f02c210a2065c1290eca032c45a8013004204a411b83fb01c600943b2818d0036092c0e892c711be22cc6e58e8f1d060d6474a423782521d9c3b28013049e006c01282511ef6233c0c6890f0b4e16a41ef841d03a24b1c11b490fa90604a2467c1290ece334a45ac1290ece22d4a548cd2916b04a41fc88b5117b18cc312824f04965eb436182fa916b04a41c3c767289d04a63b28129070e2304a4588e7131a189400980250c6e1c740c98983139510a66ea8f1c870f0e1c09489b0870f04a43b286250026009431b818d156e1c741c388b5117a243c4cc81632ea210a43d69453101248144b848bd917a05940b0891e917b3c7438789f2916b22f445a88cf02c2483255bc1290eca522c45e88b31aa622d24f1c24d0036009412881d32d8e075a16cc89b113e1f8c40882d9077610aa4d8c5cf06f2231a4c1c16524190dfe1bf8d6c8257173cc7341298252179c1058945023e26c43018ab70256014c4d886330c5a189431b8ca713c6399c4c1412b8eca047c009801b156e02b409485e7128a26c430185030c6618b431280250c6e008465389e319ae075c9c4823d01de0f04201812b2cae32b2095c6330c4a1b0c127824b05f6030c095879b101a48ec4e14cd7823e25144d8812913c618b455b86370c66189465380530eca004c00d80ad04160094210800523a21004656c18d19ee153255bd8e713631894009846f0b9a173c4d849e38eca004c0128021032632b443984330802039a4c1c9050e7232ea094c625002604a423798e70252189455b412999ae047c0098021025224d4b8e897701ca039c1928cf082531d944a288f519ae047c4c185e30eca18cc31680130036009401080e501ce4a1c2e784010866064c96989050a3a1ce42ba921119b204a436e97df07a233724c1c9e31305335e3b28013004a179466b82090b9e21cc8b99439249a0f2408f801b004a00140e89855138623d44f1899499ef1cfc9b14cd7928a047c3b28013003600940c689b10b9a1534c73873f19ad26c601287650026063431286371361335e056936293631c741c383031361251608f894519a717942e7945704121d9400980250c6e51440c988730a4e10cc1e48401108a16f24a2c945195b00943b28013031a189431b871d070e26c491883029363272c4f9899886070c0c8f443878eca0e1c47d49239f9e403445cc35912451d9645c824b07d21d944ca8941101209d24a0c7ad231a3e24be34765917262644ca8cd310124634a678765064a33da3b2ccd30eca242c90789848ecb26c466988b90eca246490788f9128126c666991fd28f222e412583e919ae26c4ae58809240a25cc4b883a7195926c645c8cd70b960fa4a3c862d0c6e26c4202842f20ce202438287ad2e8e056c10181fd054606ec39b874699af22e466994791232483c4d8840b07d2335c21583a7132933de48c8cf18c6618942008ced8d86627a66fc24d049600147fc8fe51fa23ee439f873d1fea55ac7fb4cd391721d9420583e9023e10bc404918d19ae334c48c91c112bd3376914932499b309341289308928b1794a2848b99386189431b876725de22e4151874b0bca36aa468c6bf125122ee35f890691731d9c10188d129011d96319862d0c4a1d944a288c10ece4bbc94b832b11721b1445d86dd133b1afc36b9168928b251405287650c4a18dc460876725de4abc94b832b0546140c45c88bb0e961afc6d585d52c012516101837911a3004c01288d0925b3ca4795852d1e4d23462e685cf03291d96319862507d22344463899d125a31b4199832d12521b1449586bf0566101c3b28931074e494492f8d9f06aa20223b2c6bf125618cc316824d051e251436e86d70f2237c43b2910e933b522ca2986330c5a1b74a3c840b07d2189431b871d19ae10ac4ce83a712e626d463686d70e1e0ccc36289510d7e459a4ced453002600944b880a518da08041018333037606544a7899d27021afcbc04cd7901246344f494cf1329334e0098021241e039ca8e48d191a2102491d4c6d814a61a2468c807230e460c63688d119a346fc0cc8ccf814a0802468c409049a22f41d388bf051e23442ef822f199b06641d0871f2bd131b6404918d0f5a201c8c383e904963eec63688bd299e46ec46788b502fe32beb1091be98db092c7dd8809231a1eb41f485e50a220de44ca86c90b9e533c8dd891e8d4f1a9c15c40cb849a006c01282510832032c6364237846e238a656d5cb2f8532568c687ad07de3e248dd906a98db0934128908a93e7354c48f49e383ba009400d81d3049a0f8c1d6840b085a201c8c3918313c62514a80830d2f4e57a436780ef1372) (ReplayFast.packedGroup 6 0x239e2f58d7891c7106491f48dd8b9a241243dc49510f5234e32798fe8eb71784116435587923aa2169c3eb06a90b2e16982ca87730ee43ad438f87720e3a348c32d0d2122be10397088d67083435947d3ac765bca3dbc41f13d911ee2f489c688f3101ca92439ba45a61621cac3ff19490e2e19694d087031944bfb436587e65b0a135c65104d50c56207970284f709444d5425d8a3a35920d7d2670be904ee1e095cc823b4e6c2a6406788020d92012c407084e0bfc01280672b9a093c6a68d4b04a20f7c7fc824b1f9e109c31686250c6e0ce464f84010196265448c8c9511a5019e6a58d4d0c6618b41278251004a0f7c03386dd20b1019e1268fe30c66189400d8021060a3fe476d811d027640ec3708d0520a9009600386d7000709347f1806720be00940cc838b0742000a012d00d00ce417c003824d1fc619d41258fcf08060e0c13d87d10fa6488c42480030842107c4958977237e00948c38551051e201c39588dd2d0a115430782568007019c82f8973134e000c0124067800e09347f186750c5a18dc12e837b0e6e06bc033982a84bb001c12e8d131a210976012825d0e6a25ca12ec3e9000e09347f1867508060bfc211841f0006417c0338f6f035e0e0449891772bd106be00386cf0c661894c8086c32cf5019e2a8856f208e40b4033942f0faa208c23c861300c712648264003849a1c7c1cd841f08460fa4003824d1fc619d4201893100065a448df40038bd21c7c2a8824b1f9e09347f1819900c60a043e887d30faa488c3d2884910461cac23d860f0dde40b482e847d0006238c978824b1f9e189400989b508da171c492901f31c263fa001c1990aa2189431b81dd25e206bc4da871d0006171c1a698e104b900961268fe30c5a006c0128637062a108c20f81db0e6e3dbc82f838b13721564823431587d2001c1268fe30cea092c7e789870da263ec457824d0e3e1ca43908973072a10841d086490c9a24ac0cc87550f6e46fa003c31520b20f04003843519da0c22003c31507821da40658007025226c2003c0cb0b9e10cc1a6824b1f9209347ef8251200e0dc439f87392092410482b8383000e122425291a920310c561e086330c5a00846b58d69062a1b743b48423083e239c0948cf11adb173c1bc965691cf032c49a89a72d820674473950f136326c44894d6b8c6618b49464d699ad23fe2676c6330c4a33b26b4c6330c5a0c526abc5132515355624384fa931b244c4c68013004a5f8c473442988520c226a8d1a32a05353e1f384090bb64aac21781232d1d350620d8327085134fe2ec96009a770f9cc7e4d3787c623aa277c5b309de15c2699c40b316d33fe23e8cfe9a27107c4d3495f92be2462688c6d712ed342692681bb2a8613a42bb4d078bba580267bc50b1c75242e36b890a99eb1b5cb604c9587ea170cc7e835f20cd27464aa824b2b96215464a89d11aea337447389bd015661a264ac211195a265448c840b0252109c12592cd10121da464a4cdf8f5a21546ba4cdd8b06575a66cc24d04a2570266bc941101125c6382897099ab599c8e04ca38b960f9c2178ca320cd257e066895e99a7101cc704cad87fa26c2653c40931c1328e38288091abe0dd2094c12912312ade08589cb8a2248da094c4270252092c4e5870506ea056c4f9d74713c71eb440498989397172c88249b184a2092c4a8c37119ea0dba488c15b2f6d22fe35f8c92916b042c8d84897874e0fa4b18875687375d0482f435d82521da213cc625049a004c00d82510496008413c81dd18da55e4c3486a106ba0d34b70846d112e328cc57837503ee0e6c071891f0e7a6404309906921d242d440c90d881c7004c01080e3122222fcb6b8950912f0934125873f0e7641fc83490a321d642d41c1864f007a4fea1aed579112e26641ae48978e7a3fe21aec27918da55e4c34824d06ba07dc1d0891f19be22fa1aec24b136109e67fc88b504f2225c1ae49bb8e7e55e24d8cfb91fea3fdc7f68f0b0c9a1bbc298835f2df256c247ac7ad2aa50d76184835d1fc9225e0128013031a18cc316824d04960decabc873f0e7a33641d086dd13c63c2c7f985511fca3ee47fa8ff7007219c44414279916a0c243198625049a09e4abc83c10d8a3f947fc8ff10e7a48fc35f88968f7b240c3de8e9e916b004c00d8021116a55e44cc8ca2916b22d44d888f48f7b1ef47494979880a101c4bc88b312e526c61d68fe4916b22d44a749a1867a5eca4ccc73f1ff1262e2e196f093135df4216498587ce4d84ba849839cea3ec40ef8f5492f3102420289308c03178c300497182b663aa459c24d049e108c45949478bb21d8a46dc2b30dae5a7a3b2c58b19a90d761ae8764912f255446d83ab12a11d964c589a7075a238a184c25104961d941e0830906e2225cabc491f923e251c6838f80928f0e2c6849072923f42846848f8c920f0fcc35f85052b390c261848765083618cc31680cb0dba55e434986a1123e252c4c489790b86241a48fd5790dae439c39f90e4921f170cc6749078a0a1afc8c748fb8bb65aa2184c76508361074319862d0c4a4a3436283091252241c495430992be18cc31286c50c5a1d949468309083623ec4b889078d7e54a247dc3f30bb6081c38287650836106438788fb130a26d419e880291f718cc31286c50c5a1d94946841b083223ec35f952912e5)))) (q (q (ReplayFast.packedGroup 6 0x519c1b8870520ce171c4f4400380260a1400d8003064a00846889058804318cc31686dc8007092c6a68d4b0c5a189431b8251123200940018c9f1246265200dc2850026082420089c3004a000cb124013850a231c19c82e500ae0b8c17f8013049e006c01089450006353464b42e380ae0a1419c86250c661b14463831307d2415435f82e28627584c4aa4057850a0ce4189805685c725b42e1850b05c50c4e172802101960ffc6b642e5850a0ce446382e502520c4a172c2e506272554b0b891285cb2464b0b896d0a164aac18942e39c6a0c4a142c28507f20fec1fb84370c4a18cc362824b20aa1afc45d8923129d0a16319862d0c4a0a14172832b05c6474436e83310d8a119449596cd125111962d785a7118e004c8ca876d2ca2257c46f8cb685c718cc31282e31a720cc436242e384160b941714313a3fa24a2172c32b04520a1446386330c5a189431b982112fe03d465f8cc123a10b8e19888d0850b18dc3128633083a18b420d98211ad610d446383310d8a0a14495899d12510a16142961312950a1607a86d71dfd09f62e18d6e83d7461c8c18ccd237d04fe2f197be826707a40f28e2681131c4c044408f9db6023c7524125a5761194ac3408d8a3a17a42418f8e81170a14c0b40898ba21d448c9405b855a010c15340598c7e6172019c81700b200cc81b40598542389414a8fd900b23ffc817856d102e4042019d011205e0a8414a8e251fb23ffc25380332ade1e1c8d292810e7600b2017c05d01621e52016c05b005a4074017904b094a4112043cdeb0479016e0438e2f005e412c016901d0112016cc49902a8113022c81c802d203a021c7178033005e412c3c491f9249d016e0459039005a40740438e2f006600bc82580891db213d402d408ba01600b480e80871c5e00bc825808b10e211dc815878b09d23b6402a863d1b91022e016901d005e412c32092c10d2e40ac017904b0cd233b2043cff7011602340438fcc811b00bc825813310da00b49e3901c805f0234805802f10c63f32017c02f024a1e24099d1f9005a4ffc80e412589e63f84016901d005e00cc27b402f805a341480e402d805e412c016808d9c5e0a8c7fb402f805e3f340168e2f04fa130c81c808d20560494435925710f63b640998fe1052e3fda092c02f1f9a190c13e8489011a4b04815402f805e0b9413e8489011a40ac3369045024a3db44b1934c824b00b4717812505263f82092c02d1c5e09f4017814f03ee049482d863f00d6122404687cf205504962a287cc811b00b471795b5097207aa016c08d1f9a00b4431904a811b00bc016904b208a013c9fb902b276a416c805864d006255c41ad9418805b00b41898fe0805b09f4244802f201619ac7fb8fcd049612dc0168ea305c64afcaa6905b0c7e61747b68cf3011a04fca08946701d10236244807d024a18f404644b78cde09f424484b7005d00b6016848909ef55bc822431386263fda25bc78b276a21c49cf905a86270c4c8159045201607c437d82911f990c4e13e84b52072016c8059045005e07c47fb829106263f348fd803106f650d4172d3b520b509f634981eb805e46a43a3408b852e3f8202dc6e320ad00be805805b205600bc8259045011638bc2588ff71e3e07ac7e6866b27a6343c7f0866906f6415c18991fa83d700bc8259045011638bc02d902b09623fdc78f82911fc219bc9a9878b10e24be482982e52b4240e437191e720ad016e78f9045011638bc017904b0962016c805927f03d5022e82280871f9a022c7fb802f20963c7c14b8fe127aa402a045c02f20961264255902b2072561427390530dbe415a043c29d1fed00be0178ff6810b125c27b402f805e0a8c717402fa08a022c76c8f1f00fa015401781ed053e0a6480582031f9a0d640429039024a12b4043878d0f1240ac91184b704b6283c3248d69028902167f08ed900aa500c75180850f121e1c91191a504aa096c12c82c90c1a414c13e91e70d8d1e3602a80870f0e495c93d82991fc1022e78f808b00e201a403a80731eda38bc8158fe1005e49a4822408ba08a022c7e688170f1a40aa431c29f1fed205e02893f68f1b022c7e682a11c5e0a547f08f1f03da00bc02c849b0f19022e78f808b1fc213ce14c8ff681173fdc1518e2f09e640ac25b888f09d240e48058d13011513ce7fb82a31c5e00e42798ceb102d13ce0f6904489e305349e5408b9fee0a8c717803100b218f404587892446500482d878724ae19546a28d470aa249e481584b709e613c42a084668c7b07c482241339fee18f475180b702664bec37290528c7b03bc6a188631c5e12bc09386e30c79218e33786431fee01a409b8d79205612546b990450156402c43193d31eda3c7c0a787ce9ae70114056900b208a19bc43193d31ae535e602284f50972415c370933f20a535ce78f81f71ed935a69b890529a2712b48224d05894e4112676c4e720ad33ae24d904499bf17240b58538994b1d14309874a992b08ec11c85a119d515b6253856c83af004400681d692d31024b42896931c127ee66f955293db102c2ec97d0938f0ca415d943c93730f9c81a49b5814e08024d8c7352f9d26ae1f49690930f0f9c4038809230e1eb48b681e3042913be2d684ee921b0f8c486497387ee5d22498c4a113f524961d4975c8717107c1c546018b9a1802482c5cd04fd) (q (ReplayFast.packedGroup 6 0x5fe41284611827e23dc28894f91256276c48d8611127a179c364891513d51846a7c891b0bc2081c226844b0b9620ac30887ab2ea11f063e087838ab257a209fc13f11921e0c47b893d121624ac4ed85e1096e26cc4bc85870b1a27c44f5873511711e0e464813f11ee24ac4ed80830a12082c43e85870b1a27c44f5808d0b9a1474aab89b300a60eac951878309b61364077863911ba152c027896189864e2243ec8f7125625e44ed486f80a616f209fc13f081647f42f391ab1366260436b886f12360f9c217880723061d7cbc1871f13e24b442d18d0890df179c8d589b32702543c4cb83e3074e603cbcb89eb0bba21bc4f8413f927a081c204890b2a1e265c1f185e1085e240c40385c7230e460c4f591bf241e06644b0861f027e1afc4a5903e8c33172c4b1461788d62372308c3e9089611341038801113a1d5c20587ff0f72203c30c86112ba2115430b887d0e21263e281924c90df550c0dd851d10dd0076408801c8d9710048b980d9086603843654979823e111c22480831c4e404c4bc9022931b221ca0a497f88d2119c00698b292f3011403780ac92db05bc3194935889a112c2ee946328b524562c68934921724f44858207122924ae286892a928b173c20091730e5e10ca49ac447089a17240b18d8b2ea124ae495896d128a172c1028935127a27ac48198990bba20244f887ad2ea25d1c47b815b2dcd25de1a096bc92db173449a928b1279258e20583e91ac625c44c44561910e20f42b04565889a112439485648f83081c226844b0b3e1f04117495f91a203bc11894730f7e1c7c45597610a1a255623e93311d7904fe4f8813f29a9253e2e7860292971564c7d4935926a251628692af1389185e20486190c2e22943dc88092bd208bc9959560926b081cc7385bf122924aec7385cf123524a605381449233081c226844b0bc236146d380ef0f720c3248ac5e11205244e05381fe9217172c48d4903889a112c2cf88df90226262468c47d1b09233e2e698e6918f17aca4c48c187ee49d245ec3412f1213c49fe48bb88160acc1f289a28637107c141831b07a60a1a459c08d0ba2082423e88b2917302342f485d1041214742b892d71167121402992a309b2136c0014887889611343ff487b87ea5672144c58b299e0a2444e859b100a1d9243cc6eb10f2540243acffb2006123c7fe486da0020e147b2486b80ea223a434d8af2e7921962ae93290181218e5f38bc322022c3a428c16f0ab9213602397bd031d206e192943c8e2b179c31b823c84d71a6c12f917904d651b415f871504f10eee1f2842a859f0eec1678914902f00a40c6819301b260d23e7c40104491f361e591d28f8b203c40288072306102c2ec85c3119e09f23dbc87510ee460c8c697708f2b3c343c6c78d0f2a2a340b58ae28f2b05840b28b4c8f1b2cac563816318651e2635596b48f0f04f401f806925120c4c4ad476d86be0226b7c825a8007000c0444751800635fa397c00319e51c4e0018d828df7000c68146cb80063622363c0031a591b1600188508d2f000c6be4691800635c2325c0030c951576001855c802b000c00a468f800632e2337c003195513b600184ec872b000c1ca466d80063272335c003193119a60018c908c7b000c647463980061c4a31bc003191118ce0018c848c5b000c5e04625800627fa306c0030f6d181e00189ce88f7000c23d45af800626ba2b6c00313211516001898e821f000c08744f78006221a279c00310d113c6001872e8987000c42644318006206a214c0030ea10d7600186ca86b7000c348431380062192184c0030d1d09e600186388053000c01442518bce2adc085934909f1093e10f8221078209362d0823c8497078c0f78f80825314c401c84f081971f14ad8400787c634ca002c4152339000e00280070006094412580cb06ba0ffc4dd8370819718943198003000a33c436288df21c5001e0018cf10611001600180050612093c1fc80c3313e1adc68b84291a82001c671890a800b2464065800507ce000c125842f1012572c00182788197244c06580030c66189412581291226000c656898c8253255436286bf1206338a065c24d0252244c126800318da032c6568312849b000c125824d18da24641ad89d7126a23042e285db2c2e142c4aa85f72b962152126c003049a092c6368cd9054e2464350835b13ae23044d389bd2c2e184c4e881bb123d0d6e001824d04960a9c12882791f723f944cc8ff528120d6c4ca40e38b9a181a002c43100060014261840512f2038a261c003061210444d3400580060c24002840b0006230420b8415126a22cc4bb4431800610c42618417082a24d4aaa89768987000c20191d68863100c0018d170006246431686250c6e094412595cb1f7234544048c9f086222e44ca424f8006093c1259335061112de90b918922d504a6065950f02511196159977a8007119400186330c4a1b0c82a833311bd1196001833700061194a7c876888ef4dec10f4465a74e270c09489f6886f176402b43138252244c4aa961711810b9620a8cf685c710542e18cf6850b176c6d140578a16381a012c5c328fa533a010c33d0fb5006e2be903480270664b76400380260c9400180130496006c1f48919117a25fc1fe920519ae265200dc2851385000e14289c3050a004c001876908020944125840b0196) (ReplayFast.packedGroup 6 0x1f14c4c4713864e4f922cfc3c1288115863dc88a52bd25e3c8df444d8ece3dea225c55d304d0ed61f396f483f3260413c413f8f820ed40ee81f9027e1714226844b2a9e167c3da88a5100208540ad887d0e2624f44f897650ac121f609f844b089a07e42e28801076a167c3da821502b6553c3dc8cae90030fd409f43b591ee07e409f85c5089a112c10285d9277a162c2cf87b528de1f04400841708220ed44a1887d133626dc0e68992876b04fc0fc85c50b3e1ed41da821502b61f044618999132d230e20889b29003113422581f9027e553c45285d90ec6171410288550bee200444e89d48f8307e42ec813f0b8a1134225954f10aa17dc2818205277a229446187c1120623a449d8d750b1e274c4df851d2aae26a449ac41112a9230e46187c1920607e42ec813f0b8a1134225954f10aa17dc2818205277a1ee445289372a021f0418691bf2bd21b3c4e980ef03321c7c4b848c3926a5e8c0fc85d9027e1714226844b2a9e21542fb89030a16230a481c90303f124d64ab81f9027e1134225954f101224d41f38274926b07e42ec813f0b8a1134225954f10aa17dc2818205114a26a44618411126a141c4e98955137d255e0fc85d9027e1714226844b2a9e21542fb85030b3e1ed445285ed1b2a042cae684030ec61b3c27e84db0c5a026cae780c301ba6284c66895693331c6c8e5459f827e07e42e28205089a112c2ec859e8e5b1cc43968278932b1474bf449938e6a13fa4c8c705297d2636196955e9303148cb38497982de189248dc5e909063e3c2bb95173091231e2ee9796888f086c0c489790e5e13cc03a88c6827f04fc22389f891fb17ac26182408f2f1e5cc014447888e246a43ec8fd0b1621f247ec8fd0b0a27f24b8d5392c0924ee4e6858b11d123fe24298be919322e44599533317d21f62be88fe88a31c1422845658cbe48c4c3d871c888f170c2b285d9088e27c42c2857d12761f0443e88c912322712464c9eb127a232409dc13b044524ee2c288f68f831134225820728c61f02481c4270bb2170c481813f0ed235223e0c4170f8124661f4840b0bb211262e188ea888f111c2ec85c3089a112c22482232d5a0f041f087052a821d5c449882b040e24f2224c4470aca27ac2c489192bee06ecaa0954908062394224847d0b86264c4df89ad12671c3c44b44498bb21134224844b0aee1c7c3b088a51a4a369a497c0b703f6549c01f80289233162448c91b70b42168c49e85d90b8611342258207082e1ffc45287b92be524662ec85c31232113422589931276533c10394ba923317642e1893310a6224c2fb94cf0a0624bc23e891892671134224844b12e123660be93e729f615740df809103f5111e2ec85c30aca113422588f70b1e162c46c89df088e250c10384171056214c49944478b1655244db84110b1e277c2ec85c3088e1134224844b1266214c41589811a4a347c0f884b9191524ce2ec85c3089a112c2fb850312661ffc45289558ec21d8c38f86cf12a924ce2248932930311342258d19105525c6415893388fa349246cc5d90b86113422588d9040e105c3ff88a51301236646c8411127a552411089ac91b325c446c94670a3a1764497893b0bd211f445c873512660ea43ccc33d0f3125c62ec8971100e460c4c0c90b0ec125c6a3389710442264c22a89be844317aca33851d0ba208244c0919308661524110871707820f242308ce5047a02ec26149818bd614740bb818912f202fc26180290902231a4bcc5eb0a3a1744104823b232a33bc26183d1269525c64978455126d258e15980048acb15940fc492b8802524a490c55d29fd15962e185d9089a112c2b2491583321d6a485c71f117123beb89854491cb06ec470c17d03f923662f5823682eb14940e281752721221e0d981bd0ab9219664a883d820603f4014483b883a16ba419c423021e08e2413c6150842174411c9195038616b42ae88650abd1856081953e8acb34bc9de4561a8b626ca2afc429266512ce3b480ec846f0fec20e869683f327e409fc13f046e111c226890b0bba157c10285c9124220cc0fc84b30afe158448a85370a6a0664394815b02d61c1430a8933239624ba259c5dd110e20f409f8237125624ec30a81990ac215942c089ad28f223ba0fcc90b0bba08dc2af85c9040a221c3dc89210f56238409f892b03f2587cbe289ad29de264a0fcc55f082e242c2ee82370b92081444387b92ba224844198827042220ec223844d089215fc2598561122a14dc03e819903561c7c0ad81f911b1157e472890b0bba238409f82371256276c48d857f0b9e1a442af48e591c216fca4048e18ece04fa41dc13f0ece23822afc13f046e111c226844927320fec0ad8f7b0a6e20cc41d89210abe081c394893291c3140c30448d9827e08dc46c88e502d613fc470490b921627c2490c44d089617744154915889a11244c64237827e1d9ca588915046e248248ac90b027e24542ea85dd28b227f248ac915027e08dc4a184170ece0814226844b0b961ffc40088a5113a44443b04915827e179ca2c89ea8ac317742b0490b921604fe09f89c492171d9c4958447208e407ca7684671dae27ac32f8f210a62417243ec9eb2bf223da389c93d2bee23da2b0c44d08921582308d18d0f5a5d1c4b891ae84a3178c978413f827e1844a7c892b0a220de42d2890b0e26))) (q (ReplayFast.packedGroup 6 0x6d40b781fc99235c4c6484c978d0e0f7a64ac0290df65442648c17d27ce53ec647c0d9005206fc0fe4c8b85e60bdc328944899131c3c0ad833d074e4782642c4010ba21f3c223c447086526861d489a0958f05d4b8986250a8a072c4f7c4c30d0e249a4f5c927098523be0ba88ee80eb31b4aa181bb0aee239c96880750b4600a405b87ce92f331b447dc1bb12f25b9a3bdc4012995186e3bd861a8f0b176c3c288fa93ab0e14680487d803200340c9417782ee21f4214496781c200a24abc1570a4d1a36346873690673664af4410f87d23e24ab0401d90aa21747c4801c810f108c15d840118da021c419810f0c5a5c3c8ca4087836205bc043491787da085a2c8cd4f122d0efe1df859112ae259a4e2c6d705665a7c4494591877e259c2c88a7d13aa27145d349d58ece084453e974907f203a44f5861f12d23ada4abc32b25dd21e636b88788b23259c1df948516a90efe1df89670b22319c1f48a7d12ae172c8fe840b1ade419c2178ba713de191440388090bc236648c387ad2bd21d8c118822f2b7a5d1c37786710d4a03cc07880c9158d255e1f4840b16aa543c4ab842f1876201c40485e1230e463411794cf033231f44dec17f03f9255e8fe8ba6908f4ed40ff47278b9e31b420083130866005c4b6459198ce26f44b383bf14fa102cc4c8809231a1eb440391830bde07745aa8c85183627bcba391af2b1e23e436b815b0e0a1adc35e86b9174e1d7ca3c86ef18a61c9c4188957108e30ec8808f890b2240024dec967077e275453e8c67313220343cd89bd0b9e1f3c0618313251606dc2819753271132164f58b5512d2338a4b3cc8112ce246453e4c6d880260a2624cb870e1e2eaa619c50b1a652f46962886097831b5c0024b2b883a16bc0bd89ff813e080a4fcc33125d5266e4848997a3b2533a4c9c0d90b4618cc316815892cf265c6338a7d12ce266c20d83f9064e5d8c9758baf061e2d724b3ca7d13f247f449f850b12cd1fb63f6883092cf170c2ec89930bee214c42a918723061eb48c689ff2c3656f4ba3958f235e259c06280c90d7a1ae43b7830d15bb46fca8086ef0ce203cc563c14d0eee20c24ffc057162527e62e1841b07f20c9cbb192eb0bb227e44fed1db10aa41924fcc9a7160122f63d6918085c30ff4105834103721084aa296c90cda22f216ec2dd05c20f7a4fbc73f06e927c62d0965093d72fa40668b54932f265c633499d883a20bc2d7499794fa265c4ce89c5ae3a306a4cec99d175d265e1df8a7d138a1074baf861f12d2265c81949c58a1632024cbc5150bda16bc05585fb0d42465402784e9099d25a635f8be8905f05ec0708e7e877f0efc57446cb900e62621dfc3bf0d96265c8fe840b07d210bc4039183230e20bc5f48ba712d20c34a8095e9033203bc440c6cf138920be1f48c5319d22e9a388c711110220ba3a6c74d24811b2e1df86cb132e0fa45d38ce913d35f6462946cba3fa265a09fc5cf0d9500be09f802e93bf04fc6614733827e1cca4edc13f2e4d1dc609f8770801704fc0054779827e1de23b5c13f0ed5002609f8008905b04fc4164831827e20c24ebc13f2629186e09f861a905f04fc417485f827e217a3bbc13f0eed26ee15e8636932f0efc21389971376275630f83392c6a2fa24e6c4010e2926ee4dd85cb1836593c20392051876419c6b788090e0a1adc3d698a12e8e030c0ad9640937b306c47c8ba6937729f45aa85cf0802089420580c331ce0fa4217880d0f36273463943bf95d226ec6338a7d16aa265c4eb89d5174e04fc1fa8205061e105c4de87ab0f6a45c48c39183113e5bfcaf49501235e563c33886a50c8a1bbc3958885262a091c12483be93af29f45aa899718365c745d389d58bce1d9c4b9945103223c840b08163187d274e0b19310939b020cbbb49bb9376273463349d183ce3dba4e6c9972a0e273453e49cf866227724e6cba707f61d9c7bd81d51ede0674b8e8c04938b1c7ca7049c3a8263b5c96e49bf87fe1c524ddc9970d22319a3a8c5cb28dd0b4e8c6980305a6496a2ccc4010ea10b4e2cc82d2924f136c4934997990226ec8fe8996937b586c5f449bb94fa142c60d89b78b8618aa4d9c4153075265e4cb8c80935f0eacb1e49a98bb6015a4cbc5c3132e29f42ec89b3135e29f44cb89a9136617642e18add0a16015c2fb8bdb10a60aec192918724365bfc20f8c48936717642e18b9907d2102c47549a994fa170c5d385db135226be20489ad87d223aa4d4c8b118190a161f48284932f265c640499b97e2585c49f8b5c932f2e9c2ed8a7d1336265c2e1850b00ae3d8c559499793362e9c1888996934f142c7b149978b86176c53e80570656265a4d1d1db10a9266e53e899d1336214c8c39643183526761718b7a9337170c2ec9064932f176428585f710a6461cb7f909f17a1264e02b8b6c9303108c6d0823d0362043a38ac5cf287210cc02384210e2a02dc973424dae2646dca7d817d0b460364316824d0796056431949578f5a56f4061964092a30ff412f834112a117e62fc889c9287102c8bb94c88f8b1f14902484f8f6e213c373493d80ba24ee07b88f78f5a23da49bc4091207170cc7048f7827e0fd42e59747042e053401a93f48713105c103918723060e243fd48e987ee230e1a094950ac121f634394fe850f0d041434801882e0f8c3e2842e8f83) (q (ReplayFast.packedGroup 6 0x5832332c6651a5231723fac8a50fea22aa694c58918c9330e3b291f72bcd32de0dd95430cda07f242dd05d208e216c826406580ca176420585c307d2237c4aa85031a65328e23e9588990b14742b8807925e12b5e2e283e718652a4612f8ca294a7142c69f48498a3a555a400c69f2fc919de2ec98b0821f215442e8811021d11d6902984a862f011499f403b8076147429480230aa24e9c31d848908fa4b5c6b287350cee411c8168061104221042c981dd25c21e943668f2080c311d493d925900c23f8c3398edb062e41623d2c8211082164c0f7900c8cef147496b87351aca11f4244808d0a52154488d81c50396411c8fe902d242a3f8c93d88211082164c80681ef03e23c84bdd8e308c7717bc31d46658bde25e231dd8f52eb1183e3158a568ba718ac529447388e6174c24791b48ba740942548e2288e7403c80a849d1c41118e24e9158835b010c33240a1841a5c12047c045260500ee032803b0046023c6b28525040207f40508194811f01942f493a70076008c2f78d4b1a9a023c2b59699036a11f42f497ff09b2136c39686990df6327423184ce811f00ec03280ab19ae1a8410193b50e8d01962f7851531ea4e9c81d403b804617bc0c88c85004617bc0328a9108fa06442f485510e6a5ffc56b802d06f612249d39047205a19dc92c881f104247e4424803b1cdd019601185ef152211f43b4902d03223c8482384890aa2023c7b7814d03c6019423a88210f4a06b44008cc2811f008c2f785d3152211f43b4902d1a9635342f497ff09121544047860f03a214942b885bd09b21cb434c863b08e64132047cdc100e201ac047460f8b8647f465b850b157100ee30786ef00764174c0d901e9523008c0c885ef152232166428ad78ed23c82548c023032217bc2e187690a16411c7908ad70f1a16242c78a9107ea34ca689d1b9008a21d2642d5a5144e284c0b08a6294b732746b24a358caa48c2113c401005220c40bd822693df28448b58a68931701c490849798a2a63d48a64933860a3f6a478c5ef0a2a63d48174565880210ca240c5db309d0906bff869d0696344a110c2ab2822133a03dc1cf038e00a2011c241004615942e1822111e201ecaf68d250ba2147424088c9146a163c5014481abba34a442a871f231a5bc43828547271e1d1a03dc5c312f2120439a81c119f60a3c696807b2a3e34ba240c48112660fa420585d92bba06bc4c58a5a92f3611cc3f48f1990a17ac11080230aca25e48d5984711e125e62b285c304820884011897907d2102c2ec98472bba06bc52d885d102227ba52dca6b0efa296a4f7d16b074e28224c5c7c710a509062b285c300461fac1108241126729ec2c48a768f3328d42c48a38848317bcaee8d2910aa1c7c8c68d412de108862b28a708047100411082230442159412080230f32170c5388d431316120651c8a31126628ba011c2210046350c240496781de2342011c2210b86008a3ccc47d19f5008e2b28a3300461c7c240d6d13026259a011c5d928e657a407788ab00462342120c979044309043f595ed0ba215942008221252210cc40b8481117217643f5851d0e6a17a44648a33146228bc20583a70f31088611082418aca27bcc48824130fa23bc38f898badd617bc8df87b9231a262c6a0c7051dc523be46f95e8848309046a0856513de624420585d90bde1c7c3b088a5231a262c38287692c1909062b289ef312223bc1208d438816176438f950c91bf237c45649ef8bde379a120c24119ee10044f79813044d090647385eb080209042bb95391a5a0f342408831044e030431e4d4199824b5a697c8310f9d3496692949e92cf10040be93e712cd34b62d193e89a4b52b4b564d1f8a3a62fa68bc3d32c1d0e961a083a49a275b2434c439babfe0e6a688c73906e5343eb6486c29a13115c9eb4cedaa5e24c493b911299531b746548cec97fb102c20a8bfc93df061c4f74cf781b233da4f7c1cb038a27ba682c5450a4a4d0cc5f469da47a010426746998d321a7413c4d0389061cc42bb428982ca0a2267bc0e1098533ce2838c5c99e316940604ced857e0bea65bc40b0bb234dc65b47038a461c0a675c4012e0d3396c2498be99b307049f54321864a097c04a832099af11f46d94ccd8e6a0704a8c481387c6204a657c51d116662fa64ec1bf1939259e113883181b2259a391c723106126b6a67850b2405232628e88c88acb15944d68cae998310042d185250f9e32e621980e1032520064008ac8995f159465785c319721efc455890b2bd132e618680ef1972140c28388d118b932e62ed85f7132a214a657ccb90aca62746578853230e460c8df95e90e3e3302661d89d195e190632088549983066465c85ef0aee379c23e8ad6897b01bc25e4cb98aca32e44d6c5c3082e176c4d64cbfa30657a48c3916d1316600cc3b86ef0c8a1f1c0044cb98aca17bc6f38c910802088c6328c2b0bd21624a678c5d112611f4afa85b32a6d19068c6863f98ca533c615456592322e542f785510bd63214285876920761454244847d2ffe40b4350904d08e6190431f901f0aca417255cc5ef0b861da431591fd1572302c2c59046996f2b2461c85d90eca2174408920517ed27ae2f5817511de18944f583cd2e6e1a1a657c5d90bea31942c58ad8995b14142214cab837e529a64fc4850aed32760da80289933) (ReplayFast.packedGroup 6 0x214c8c3921710aa46342a887eb12fa3064c0196f10d4a1c2c377873331b92a5654a840b0bb21fe4c2885f710a6215442e9187231a2044117805d197d33c62e18abd16ee176c20485f710a6215442e91870f5a20441178cf1163d34ae2e28b1e8ccb1cd43324cf187ce45bc0f0956099df2b6490b8c448f471e8c0054ceb8a1e5b4a672c9271952042c9ca89b70b862af460085d92b8645aa654c9b7181130b61fe860e8e231bbc3884b7182c630b2432c3e524bd130e6758eeb1951061e1ae91c882eb17ac0ba818701b6035441e84c30475061e2f58175030e2194261883d0e312ae62878ebc830f0ffc0c3821e924f008c45ed3a72c71211e36b8a548e3346541e68cf119dd1376ba1871904f10b1626e82c490834afc2674033854e0ab402180ac80070234001402380460c440194363a3f60d8cc5f460fa31a183a3c4c6cf2da51d3e02292308c1f528c45e45d38dae42122d8c7f512110d8e8fd987481331d3cbc840339082008c19883f929a600ca039c47d0b620d8a019cd8300460cc41fc8789006601cc7698927242900ce6c1878900460cc404c83f9006601a493892a51af247245b880ab08fa5e1412e988d108e50442e985030aee1ce43078cb31fd9174e23e85e90ba500ce0118331054a0ab499680328ba70cc41fc8ed307024b0a019c2631b061e24c3580990bde1454c7a846b0b86174c019837e8f1334ac5b880ab1b06008c19883f908720f3420184d90a063fb404c85d908fa17a401183f90b861e242fb8853230e460c672819927c62ae4117929130f9136623e84d89a57008c1988d2b1a9218ec6a24d4980460cc49968d2a86c711f42f496d31a824c7c1b14d2b8bd2008c19883f90bde1454c7a84391a563614c419373263e352427d4d858a2a0a94156803309b1360ebaf80229aff1a1c17946dd8d5619f436e4d7d883a325a6bcd245254a0bca6bac0f301e21dda6b9c071242533962bb8ce50e3e1b3c9aa4d7183ca3e9a6b6c6512fa935aea0898bc9a9f14746b48d4f015935a602280410a91353e035806f2931352635897249a8f4a742b94d4188fa4dca26cc5e909f613e499884d91d650e061c0926e99471ce42a54ab9a5c2370455c4c978bd208f40e2854486970d2c3a54ab9af7a074237fd2b12c8919862d185a11f1d0d2e26481d909a109063a486610e95076602298c28133008c1888098814707647018e1f03de389a04ccb710046026419886a10156351a04cc02306622dc412083f90696534c0118c97014602641fc83311a820cc43508ab9054e3454131825f08ae03bc1fc85e908fa580c6b28d0329321cb42d1852531561bfc2e182bf1a0a192c20192b9258e328c54f85030901325e1fc83311a821a84156807329a62ae21a5cb71004609046a480a307f20cc4a6986a106965e1c94787318c3a4eca1a5c02304822dc42e1847d0bd25ffc2f78d49014602641fc833129a6115c12f8d1506961cc421c8503079a100c3c4976f01765b5436787a686970fe420e8239038a0d2c64b4d498d420cc46a3c2ad1a8b0abc2f4847d099e504428e9499253a4b5a173c5b705cd350e0239744832f1ee48c387ad231a214c0cb4d418872534c20e97849a7f47a48218533202534ce8118ddd207934be0f88e249a5308349104ceba8960bda660c6ad2c0932a612f8c91acf247225b8c023066217bcc7a9734957347ec94f857693d75e1c493c381276521c627085bc90473ce484d81e11f0d1cc623e85e90e611986330872c8f1319743c482f88e6333fc43884fb263e1cc41b1c6b10db909064118023088217bc01182411046249c1fc843907960f34a6987132e2627ac648825f28120d8c39c88f0924f0fe4a3f48f1a54a01c464f48718b4611f46b292d726e61cd4bc2485b8b4634b4a3d8570908f608cc3581928cbb0be432e82f284830904420c8230882008a411c33100451be637c97c88b6b1474660424180460c44120454f8516073c2a742e78b6a0b9c1ef4241804609041fc92910ba247c44188caf117201dc035873d06620ab2410c02910620302144c2bd124d090601183f928c217a41718023183208241fc8241105e3264144847d192a5ffc06c82bd124e0d2c1128e7f0b46169c6b292d707be07dc39e95bb086a0ab2144c8f10b123042120c2e30a16090460c85c3051233042ed85f710a6461c2f4802307f217bc1988439079a100c6758481045e03bc0cc8573090a11f428a80ad1d8d0d8e2f4836305ea47ec1c087898f121b0a144cb7105122a5237fc52305ce5b2413c46658e5a1bfcb64463ba3f61cf434198310aed0d8e15382a50e7a1a8434d85152e5a0d8c0568485264d0d8e07092e1195225c2120c023083a17ac11e8cf71cfe0fe4b9b95f7038a205c11b91952a9208242f7833100820fe4b23851509d20902032c33d02c20d8a01dc4b1094a3952011c06514e24e9c011851d00ca170c285803b172a18ec2ed85f71aca214c0cc8593a30e46fa01dc5eb0a164e9c01d80230a3a1544aa4863b2076122423e8571205a01844108823108221c482384890a521c6c2c9885b098e64040f88e308047008c0328a70804719949d3802323fa019431d85d93102142c2fb8853230e2e548df81992c061c7c3b747f587ea1fd2332c06514e201943328b952e3a3022332c065274e142c55c8665274e06ec66b80ab108e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19745eb870b997a163e703918d0b1d146e0138b9484bb146c12e870b00462c3c23a8061105247f457e48298bb610244d7930d1672201c4078735230e20148b6876503324d945a9470b84ba146c03081af23fa17140118a3716d21bce2058d668a37066c12e802300c229c45eb8b430b8a54c43d691fd172a176c2c7953a84bb1f0428d41af87ce17142ed8409130e17d40d7825d05b517c639a8d8e8a37066c5a180610a36108c08493952efe07140e58c450bb210442f88bd72382381c44985030a0a460c4aa8c5c8be30ca42f8451b83362d0c5ca85db1986146c63246dba8de30aa28dc5db0b8a146c2fb95350f111b4e1d58c268be3311420885d905760c7c1ae86cf23921d8c61588f51149146e28e885310aa57d42d08d6088eb0f941f38b0e88bf463465e419b8336176422f80231422015c55744718a1654ea22fc19b00c2009c54f810d08be140c46889b688bf066c0308027153e170c2ec8f631c0e2aba0cdc06123fa117c01185d903362da422cc057146d066e22f870b0db6170c28588c9082e081c2ec80230aa217bc3b787a7090211d42fb86cf0da61b44077847108fa215442b96d50be220a426a98ef05b61ffc0cd86f30e56221428d805712ba2f7c4eb845930891b6e2e186da8e17105c030845f0b861b6c285848101de0cac67f46db882e1b6c28198f52a6a1c2c2c58a7a8db736344be458f8a061fe222fc061127e018419785c3021a17a42c78dbf171a104468485030912339423e86cf0db21b6cbff87a90d3209e42c584c908be2e92684cb8d15fa170c2ec841b0bee4c7442988550d9e461c8c6831f238237222c7c06108360cbc086858f19fe140c28287f9231a3424367831f19ca2f7c8e08d989a135b040cc819d1266313267fc58f0b8617642fb8f6310a621548c3918d242e37248e08b388b1f170c2ec8735213e214c44987650bea17dc2c7850319fe342418791c117bd372e8f98cbc9b932da490b8bcc9b7b2bf4a378b8287230e445874db3955e2844a9d8a8e9b5b0f941f18a3e9b53023431c4da7821a23426d2c40b2d09367e20f92749b2703fc08280288d570cb414180a92659197620082bb01be0ca48e7865d0d861aacbeb4d59833254624c3c3e71b26261cab087ab03d235626cdc3c123b5364e8b783e7130e07bcab04d73a61a2c1a678c2bb071533ae1f28af099cb04346754caf87f663e4948855c97830acc5e047b383324c42039c2050f6654c2030c06100e629540118437176d01ce2e1806100e62ffe1728a108bf3142c2fc8cbc80e701842e9858f0b160b942ec897d108e29dc53d82b30c560014046850301de01ca1c8d46f178501862e1806107222af43f38b77195e30442c798ef17fe3002657c4170a1e54d4385858b18312ffe3f38b770bb633947038bb70fd30fe4232c33529a50e462e1841500c21f9c2f48caf153e242436b862b114e22a43d4850309121fcc3f4858b08fa13645d280ef020e1474a4c846525ae06645b4871f0e6a0fe45c68d7324220e445ff8b82995f33c4484862b1156140c4db87bf195d33c620a89090dae18ac6f988a511565b0428185050f5a1efc0f18caf2e8e33c44648d989a8f533c5644d0996a654d45a54cbf97ee51bc58f4caf8bb6104c118822f01de0664bd049ef833224ca4b8c47d002524ce28797a0924f0cdca6947a59da224cc8204677866e45ea31acd470ae113be4298013a306461c2f49537237e004caf444758bb217dc42991870bd254dc3b791bf002716cc009406180c213bc33b84750c6a364c2e1840b0f4a163c2c58b9d119231c23d2d5dd0f5221548c686e1300518d623a84ef0816018433b85030b86364c2ec8955115622b43df8805102257743b284550c6a1474aed88c9170518d64b88ba488eb01846c9892700a6000c2e185f108e9000e10485d1195e342404c81cb09b6000a23ac67700c2249c6c984ef0816577442e881108aa11d4aa489ef02ea45ac61345f18b1e6252244c505173909760f0863480c313bc33b8cbf0bde366c3b484ef1b260fa42f486770a061544244847d205a411c26c85f10b16367c12e851d00e215c439a806124221e947904d9f928630626cdc4ef0cee249c65fccbf19c9249e33b89270a0613626ccc5051695364e27787c51579208634388208897004422547878f0e4b8a4b6c17b12d9261e2e289869a130824bfe406587da01921b4c3691a11345e1fe8d169b170ff4a664d7b8afa35ea460c419118136262c0939c9b0b008c1df481b8576206a6c1c41f2c311b1620f86c492830fd44a04d6187ea35826bcc5e930a90e361d3838c85b30f9416c498987ce26226a4c4091b791fde1fa87f6904b17344124d458bca5752678cc710dae162cc6c4ce58a0a304265fc5d90a0a2d2c654c3e71285249e0858926952b03bc00249b78a0a2b824bec023148d25c6c3b81e922d91fe645287b92bd254048df830d0e3e1b3c0cc80ef12e113be33b84ef0f13141462e44ef95b213bc2f78769208e162c5ca953518c913be27786768af7105c2bd473382c24c422bdc47d0bd2461c8c18231045e03bc0cc96d3263e1b3cb85857a8e17558c3d480ef0f1113be2f5850b0a0629c42828c5d021611f403996d309f21a14277467799ca15444db8ca90b8633c454a8b770bb610242fb885d102211545fb85c30cee1fe433885db0bee) (q (ReplayFast.packedGroup 6 0xe9c56e8c3c98a702946294d29880231b406f821f136e05bc6c94d098666050c1248d01820e00a20c3c18702e2362a67fc5e1082a06ac3949783252622a41de947499cf143c6734cefab9a36541e681b1036e18b41ae94c499b7102cc084cc3867a0e9cc054cbf85ae1bb4129935098a70ccc575cd95021606c40db835d02852b769f3818695b71b5c8734ac58d3e098c15749f9aa3a05fc443c88703f90d866c88109036206dc1ae89b6820b0ca41418361020a206a4f4c0910051041608280ff1b8e00a24efcdb51377029c8d6418786520aec0c349b7814a0cb40a1492982e2060401443218a1e24a215ec1992e31061e190818684930af4a624247848e09243fd49878a1a261a4d7c5cf2a1126661fa9312930f11f4485d29925a523d61fa83f3150523463679312919336540858dc526ee4d249b948bb8dae4c4a459c769065a438a442c86b09f922062f3945890af107c14184f12fb9152e2e6854a8e031c04c3b48398e1e20e2419c3c50582595a3b9c3a7067a22ea354d1a129a91a5e7f68fef094a3f9a305d11f228a129c735438995162b6c0b58ac4870f2bac1c483870c3e1d9cb098aae870f1d9c1c386970c162a7a34bc767142210fcb8e8abc80430fbc0104619829a277a1d2c4010d2d0e2656c8619074a102c1f48aeb142262644038809230646343b98ad128b60efc1c48a9f23fa2af436b875f2d3e1c7c15988b9155e2b9c5638d4687136264403918307d2179420582070bc2462c47c83892a02004c07886a911662b9cafa85c70a2e638466d882a8ee7626440391830ee62a7caa491fd15d21e4455e4773942262644039183230e0fa42f0918b11f246fcaf4950101de2af40cc88808c332b641d2840b15d652a455798e10b8e179428886c915cd0e9630c885715b2102c1f48aeb11e62a3c50882050b96585c5579899220a35bc40388090e0a1af435c91830fca1eb410a821702b603144198a9f04160e9455e934515d21774c7d87630ce21bbc27b882d15921dcca0e43a588421b5c3c8875f15d21c7c0e6939531d603bc573830b220209c41d28ac890670fa42e5989910121eb410b80c5019208544039183230e102c6b786b90d7a44142f0883315ba462a42bcad908160fa45758a8f0b9663845578857153e514caa48abd15d217744a1485787d217844a197d9157920a60cc82508c332bac56c8a8f15a2172c20583e931c22abcc4c91051ade201c40487050d6e460c3d6945b042a085c574815b01861864b208ac88c3344041d3861915cd209e1f787db18120acc5eb476d997a2eda3b2c64d0ed91cb60d0819f17191b6e2858a54871f1c7c1c746d38be22cb40b28b528be305840b18c388b17360c5db4391997a2f5a1bbd1d9197906be2e181af004e162c36988532306516c1bb83910be21b4c429918310aa4634484820b197a1f045eb8c0909ee1d921c8c027035e162c36988532306516c1c8890923fa30021c8c377035e009c2c586d310aa46344299183121232f44e791fd176d0dde01381af0b161b4c429918328b621541c883770be31f046224377a31a1eb41058909197a1f045a186db18122f5c1a091bd07fa115c1bb4391804e06bc2c586d310a6460ca2d8855231a1eb41c88b392b7a4704ac7890901862f3435b8e8d18010e4601381af0b161b4c42a918d10a6460c1058909197a0e441fb8cf9161e13dc58f4391a31a32f43d68391062232fa2c5c3bf0fce319c3e291fd183506be2e181af0b160b3c2f887c1172917c616786d310a6460c4848b7710aa463465e8b6908025e722c5c5d9004e2e9c20b858b18ce0fa43e298e1135e306c4f48be88b17009c0d78ba7077e17c462981d531de0674680858b2d821b8463e8f693086187a2f8c51b077d06be2e181af0e5a0b3c369885310aa460c3d6918d28b636f48e08b8d0be22da20d7c5c30bb2009c5aa8ba707ea330c0d78c7d18ce1eeca3797471876056c4cc81d5258d1eee2ec87ab0f5a1ed48c18855113e5404be985f68a9f516c0d0854e8f2f229c3bf91c48ecb166431f46db8db62d0a396c2cf15f918dea2783be8c2b06840cf8b8a8853068439491c481fb185441380fd09e6157c21483c301b6157431b94aa8cbb0ff41058421068252fcac883712d925afc1b484f10cb91b4e2eb8d8086ef46343d683768d8b0b046cf465d93764f02311cd290325166621085988be30ff467c4563883a27e22a7c7290ac5146e19b89dc88cb0fec23243dd8d9e4dda167c4171b2d009e013819b04db1f0456c425d881602341f4968107120b3cac7408d900e5a12030c4f707ba188a013c51b0816009c1f480610b86176481a858b11d629ea030c25d0a36018401380230d8a187c10485d10fd6153c45c808d0132000cc80872d0c72115cb14805280c3066c2f78769004e008c30f806104ba09b428d905510b20eb480640278a360184013865d0be21b1620583e90b86176436283ab31c22f32362c42d100e20248c3918d197a37222a7c3ad0da509b639a841f04120ffc36283412e864fac2a7930f04f2071c306978904da00a41b882c106d11976030825d0a360aec06f840106520be435b865d0816170caac879707564724613451b8336146c0118bd7086e29c228dc19b00c2146c030819b04ba176c4148c4519de1eec8c387f310a61d9463287eb1856242c18a48298bb6) (ReplayFast.packedGroup 6 0xfd42e187b30f765d1c0ad8b1721ae461c5da885319591ece1ee87230da11db686b80a702b61ecc1004723882e0fd42ed85c323821eec4499747230e056c58b46d18bb61fd4a8086d10db654ec42346d18bb61fd4a8095e90ce2105c1fa85c3129228f428587bb0da217dc2408ac32b7a5d1c1b986bd006a057c5fc8d750e450f766e983dd13be30621eecdd30b862c748db817d11b2105c3b6850321ae3054ab187a901de0f7258ec5db160a241c35f83f31c0e32f458e83230a06224c2bd857d1645374e36d876d8bb6170c2fb8855231a1db260ac57d0b1230525fccbb32c2e293a443c7c11811069e20785db0b8617d416d956310aa069c3d688f7016256f2392c1850bf636d235dc17d110e53ea078c5c30bb6105c103857d0a320c8cae49563277a1b0435d87210e4a03c43f64bf58816638251aca3509a12fceb908b189763170c65e850528f90b768db85a702fa08241fb84190682277416e93ba8c33017430c8214962f08bc0cc91c693ff140c2bd49e18b8a1704590499d83de07a4988437390a610641a094408617170cc6541038f82040c1b9830b02061f044f08bf5149a57dc5fc85d7133a2c5c2e2850b0bee214c8c1945b17e5267608187c1061627845fa899d0f82040c18589e1149a2ec44ff9617162d27fe08187c1061627845958bf493c3278460448a38b86175c28585f710a6460ca2d8c0086e71f9c604430b9bca040e08187e713fd09de13b830a82070dcc3e081032ebe30aa1b9c1031ba60dcc3e08a5d2bee29f42eb841d147e0acc36b88a30009374e1b989ff02062cac6f58a53160d331e04f91ec996f03345e149ff82061f0461548a780ae2c1a3bfc6bf06450dce0818de6860f633c8d78b0685c31074975427b8a1615f4663419b96162d145a38cbd23e635ea081c7c1033609ec3f381590bb2036c10585ef13be042c2f695cd1b2a040c1e583c107a206c417085031b025ea407584db09fa4bf4293969885c362746338909115620146fa427b833627840cd87c113fe008c1df82e1060e37ac53389090e52229c3bf88a5231a008c1df83fd0bde1da46ec91af14e61c14ae296a3033209ec1b949ff860e37ac52192ed12110c1e18389e1907606044ff424da36e05f4a7d824d0b42374cbbc48e58e0a3772183c8e514420c1c01183fd05c22d1c59a945b115620145a385c30bb217bc3b48dd90a1627845a243078bb22c2c1598307166a32dc5a3945b0e522294453918d0efe243c3828df729b216ba6fbccb7168e0f2c1e0980d168a57140cc959106e70dcc0b88624860f10541a0954524c65704077871f04e21d848cc830691cb05f4b0485a1235623942ec83ff044662741df824d0bde37c43b483390c3e438c6e1850b1beb17cc2be8c649be3214c5ffd1831403516c622419b8f8237c43e08bff0336212e0d78ad8833706bc500819b083a4bac1fb85ed2ef208f4b9b81110c7a39fc42593bb2df5294e35f8a529403280420e8a530d7e5a6c541437794320ddc4844df3997a28625ffcbff0f8237c60d787e715b12b3ea2d8ace97ff06bc2e28bfe9bd7171417241b7821617b4ae68d95078206c40db855d08961c643194b2f966215f45974d81ab9a0f346ca95cf298a36026f3c1af159137960d78abc84d302740a5410387fa573467783cb04d1036e8db94fb01b60354081415982b206040ac81bb013607ea1e3c03f078d378e2ec87f69bc31ca4a2d883f907e57126edd6a31bb53776a4e963304f5376e13d94088de717143794bf3aeda2fca6ecc71b301a52343a58745068a5ee26ead45b14d5374e97182029ba31ca4c7d4dcf8bb2101c1f29205206a201c2be918328b631424dcc5c5137137262f081ab0e5252ca6e2c2ad054a1a7cc0c4dbfaa9a1d1a6dec3ef2fe10e7e0d9839e9aef102490288071012461c118893d045d0ee6204834f8b966382165c2b30d7e0b2a16ac6bf05660b4a165c2d5069e0b2ca0f435381de0ee216ad4f306a65e3416a438d866e30f4196838d06665f6cb358beb18d20fa460e840b1aee0acc6cbc2d3101136366c6803b9b2e00ec3054d97893e12ac2568e589b2740fc71581ed1e31364678a8f0103ce380a6c7ce6b30ce126472f4d8db1aa39a26c5c07903a5360e199861e885310a441f97828cd307b470d462d83ae1b320c6c00d031908ee053957682b3550c9f3883c820718b42d185a1047a08ec1e58103107a19a40ac4d81813618b2214c5dd085103fe07f954a9ac30f0c6e94347868e05cca554d47a57e0aba3f9d5e9114e1fcc18a4c8793662292575c2b3000a03bcb008aeb0fc1314e281814495d7140ca8d4add90ae09e21c7d1830fca1fec1c7875e91fb1a6c13c48b389b623f22eac3ab19b511e6677809b15d50e361c3838d1752314c30f966b11662facb35861f071a2ea460e82b30ed21b5c8b485d525fa3154bfc8c812dbe321a1c6cc6907d211e43b485e11a8e31541c68c3d2bb20ff45ab89432e423074640832915ba1c021c6cd4718aa0e3460e83291ff1351e6a381051839351e2f08c6913eb0fa44a1438d867a31a41d382c90812081c1f489f5023e603c92f8c7f100e20243fd82b5241e0e345ab81a711ed11e65f5861f2cd61da48718479065a307223ccc69081211e254ac3e9074e0b4cac54479b1c211e4b3285c70186547463f45d5a35655142ea8a9495bb))) (q (ReplayFast.packedGroup 6 0x176c17f85f510a621548c387ad231a085410b875702b600d438281a729ce254c5ec870782be2b4a353c3f50f5a46349138214834f22dc52181a723962902009c0130b86117c42a95dc89b3176420584d88337170c3c240138012170c8fe80130336285ca738bf515f1066e009800923fa066c5738a39113e539c4088da5172d066e8fe8009002615f42c4819b29ce1c1c3538b930f8a3692383c5d917321fdc6d246a780c2029cba18ce50a1e11f46fc96da833715f4030879914fa176463e87f51c0e28c428189348027004c00485c30d4e539c653819a8d4f176c51389070afa1a9a0cdc70b03351a9e2ed83bf1be6288c70389ff1125068e0538ee3057a535a009c5c300260d3403083f103ba068c8e083b9112622744e4918722e237fa0d1c0610bb615f48e083b91c0e463428187f9082e2ed2009c00929ce176c009841711d247044838e0714d6224c53c85032e42460c4aa8a7c802715f43858a7c801337ec66c85db0b86004c2fa8853230e002420b95c9237e1c7c0cc93eb10da2c22004ccd90b86004c08f8009077e176c2fa8855231a142c43d91af07ea191405a400999b216446fd85c30026018417f855118fa27541fb85db0bea21548c687ad10a6461c03081dd235e563c1fa95bd292a191406480c50676068c5e784172b921ea418691bf0e0e03cc00441a38bb617d442a8853040e103c16d956311aa1fec0d18d750d4d004e66c85db0b8637ec70d8b110afa16245898b0d08fa004c42990649c370d3403081dd0bb60fd428585f710a621548c387ad231a5d1c8d7853112ca37fe8df8619061927562f787691792403428589d50edd37ee4d48cd89bf3134432a86069bef176c2384cd9a3fa10dc5b44c7d8e6a3362569d1bf005e0c32559c6fb142b03a4bca49ab9aea0ae24b3d85f16d123d60d58d48918701c4bcc46c5841e1b122b0c36b26f101862b0834d061620b41948061035e31f45748a9e905b15841a6830b0bde1c4c41684f70ed2352a416c5611b0a175c0d78c7d19a2170c2fb8853230e2a7cb0f8ad08ab726acb0f40b5840e17d4429918710aa105c3d495c9061a46fc46a86a50ce21c842ad882d277a02d43fe456198fa15840d785c311862b6420498e1155d15862b0946718fa37ac461834d0616106c0d78967068251044298d7b0b61230e0d78a9e8ac331f40d780270ac22a7a307c60f2e8d15862ec83f711ea15845598a832e42230c5544561869a0c2c20d8c7d197a1afc02b8893231a0c8c8c391830ac246fcaf48a150ab20cbcb958ad2963b170c1fa8b1c8e17176c3854ae9835e009c4b38ae89beb5c8459d4deb804e2ba26f3c5c5151d378ebdb88549207125c89c460da61e1832227c5ef089e15f42c2840b120537761e983c52b21374ea2d8aa89b3b0994b3f4ceb87e2171410a4cd18a1628420bcc179005132b61fb94f098fb0d348fe830a9543188430e87368617040c3918005061606bc63e8aa1153e0fdc2b08cf9151d2a8663e95eb0b862a842e94c7d92ce2a7a5b5c15b26212b9e65e8b6a937332f45b1494b880e48144a596b0861700143918103035e2b644dc8a9f040e101c2eb830b0afa170c1f4920513562024b13822f0f5a235430c8a8e93732b64a3389b906162a862be8ae69373101c2eb85c315420fa400d490392062ac24b3d72115a116c60d78ae684fb0294c5640058e46040c13e8005174e32b457483f71b0a0cd48bd83cb301a26e42e185db12ce16c463e4cad82061c8c13e8005174e32b41fb8be90b862f4463080c329f62d52656c00515d131861f882b30826081c8e08893113622743fd87e322e20cec1b2972f042930562e287858bb6041e6e585f4800b009c0838723000a23642e189670dae540cb6087851149259e36b862b2d8236640cc89b48f0b1eb40cc8d9d03f9001608387230b86176c3c2884712fa0acc31580050a06259cc7a4bf98b861e145138a490dae0fd435f9312963b1eec10a41078e46040c08380269143228465e410797f2170c315850309122c7408390d7014e4ed4b6d49e9813627a25fcc5c305ca28da5f9c72f04012f461598bd1197926e6aec8d84832f0fd40cb47c58b12378c57d44d9a06a26e4675427d89b20efc3918103174e09f46338ae90f8a2d5213ec413077e319c57495d912d209f23e2c41307ce4aac69d842f0a0a056c40387c518e52ba60d78ae8976b176c1df8907197a318405382bc8f8b029c8c38eb903fd136639187c509b12c7627c8db4962f32f457844d98e46040c5ca8b170b8613643c4862a89b3009c23e850f014e15e2265c69f0e8d041e23e850f09b2029c2658107020250444948374962f170c3c28a709293029415ec893113a461c8b8822f057a5d1a451c6bf07e622ea3c2c50b0f09221e2e284130bb60b6cab185f500ba03dc42a918d110d13e628e85e908fa143c05384cb08c2296c26d810109f1221e8e088f6907f142c51c47b38332056c8e3472385ba2fda307c9950f5513fea2d8729035620fa1eec58917610b766f28103110e0f741fb8b7705ba576419a8b1f0c1e1ee466842dd96ee170c1ee83f71b0a0b7446197211146293a16ecd852e420fdc27f82dd17e62c84368c34130190b76afc82dd180513feb9084170afa0b6cae481990e3e13fc4708b1887bb2ddc1ee86d11ba6277c3918bb88da3176c1ee86d1082e) (q (ReplayFast.packedGroup 6 0x17b411e81992eda06e45e7833d28b64a547c488a483731764238407382060fb42e28c0b17b2176420a82b32a8e01cc3d5833b067a460c623876103721084a1f4353a3fa040c1eb820505ca02bc52b8a7d0d76292211cc3d70b8a0b9405783e7077e175c306810306a6102c379870717722f3c7a581b90842201c69d98b50472460c0ad850702223ab40ff8be10e3e0e7c37d43538c1a040c1eb83e7040a0b940578a570816292490282b30d32201c3fd81b9084255143f283528c1b0f5c17280090c1a1bcc5e287072d262f3a306c2e5015e002453187072d2629aa1ebcb5305cb0b948fe910102050b961eb91fd0b8202bc30695f716360b94510460da3fa040c057860d0ef914be7ea8d7a87af47f41eb810287bb516c59a40afaf4614bc8fe80af0fce5fe4102810307ba315c5f68c1f0ee631aa1eec20507ba3144383d45b22ea204a297d1fd020602bcbd18b3b0a5e5fe45ac452fa8b622b440888130e0d02be8fe8103015e5f143d587ad2306202442a852f1af6040c3c997b10f091e4e0dd95430bb2535438f88e70402026c41e47859026481460240af8fce47f4bfc97a3015e2d523a1c5d900490f768fe97a31816311c1ee97308e0f1f9c5a246c1874e336a297c7e70a5e5fe4633452faf4636540cc8de1188902be0578d95033214bc4038de116120fac58f8b4316720e9c92f46bbaeda1a665358c871ba918362be83be8a5f460c484945b16310b362be82cc87bb2f644d98c4685b3175c1ee42858d7e0b620d3c10d0285041e42988552306463465e8dd2815f47f408140098b860d34004810705ba069c057810319a62e52083c1a7015e0d34004800502060b74030828513be041c2be8ae70d7e1b5c20a83f3109d0a161fb834d00120b740d380af000a175c0818061050a57e4c0680fb06760fcc1028802850b0d3400480050d3215f4057810305ba0b9451c41a7815e0d34004810316d103c62be85d2815f018405796cf050a14bc1a68061015e05f41ff8009000a175c2a882dd0bde183436080f10d76252c0d346c187fe15443b48dd881e315f42eb87432d421ee48c3918d100e48140788991319d1836142852f069a0184057817d07fe002416e8413000a175c2a8984d05b617d40d5885510ba463440892050c1a574c35d81a68c1b299c4c8890e850b02bc1a68009000a018434c82852ba61aec3c24285869a002400286990afa14bc057855105ba1834af59897050a5c84520460d8e0e23e4524452f869a0184057817d00120b7473f80c3040618345e8852e8c1b05f41ff89dd053a4eea057c5c3015d0dce22f87b8820f175c08340af86e60d3400482dd000a175c30686c10b0615f4057894b168a1e4c5a040af869a0024002857d05ba104c2eb806103ba0fd40578cbc8f271c6c9d3960c8d83175c1f983230d8202d23a1c94b14e518361a68009000a1d0c306857d07ee0d340308341301a002416e892717f1183620c8341069a00142eb860d0be91d0e1a68009000a1d0c2be83f706e6018416e87932dc26034129833b0566104c10383f30ff61f7c1b2479387ee31846fa4743869a002400285d70bea215422f83738a5e0d3400482dd000a175c2a883730d32160c2f7876913ea1c1c5ea871b2c191a661a6800905ba00142eb86988b3f167c67c46998bea214c30cd18329910dce1a0834d00c2002400283f7301a0dcc6bd88e916211836a2088528ab717ec522452f869a002400282dd00c214bc4ef97212e3a2902297c7850ba50d2eb908c4681f7015c50b40af912622748c39171045e461c1038231048e1862004c0610e4a47f4057800916d2170c5fa40098012047c8fe80af01f500262ad91fd015e018400485c30a5e18341a583bf0bae1a646bd883f0bed1a6642a885d231a2044b42840513710d2e8fe80af0bde156c30684270b865d0c3b4834b1b4a203c4028dcc8c1b2464515455ba3fa02bc3a18b65086e28ca0d3c1a718cd03c6b908c47134a299c1f980f0834f5c846f88d7b188d02be0308009034e02bc297855b00c246dc2df8ca68ab72fa45e684090ab514be0be83ff04120d0420f860d297d02be0d384270bde018400488d92e861da405785c307ca0d2c71a40af834e109c2f780090ed2170c057434b8a06187cc7a847d05861a641a540af869a018446c93e702fa5964057850331ea02ac350919e815f10243c985db0bde61442fb8853230e45b40cc805d03fe027c05580950e9e145401491231e9e02bc297896526751e4e2f782db033207fc0558978834f0184004817d298200240d383bf0f260184b6785db0e86372c6bd85f70a1629ca3c9c3bf0e865c841438bc8834f069c3a185c314e2176c2858dcb0bed069e3c985c30e86176c5ec8a430a1616242fb81a717a91e4e00485db00c2170c2fa8853236e168c2d095f48f0b15f4b908bce8e0f2f642be8bda89df176c2fb85030a0a25f46d38bde834f11f427740fb972a539c51b40c78b22171420485db2d0a34ec4038809230e1eb48b68231319a01740a680cf018e05b407d87930f41004e34c87468013004c00491fd16d100260098009034e2864a7387c11615069e3e083f50bb6004c00485c305fe069ca73895317b21eec58e8197042e05a438341a780c2002400985c3034e176c52481970afa16248df8b1d14fa29140cc815b27ce2acc0ff41a787ea) (ReplayFast.packedGroup 6 0x241b982d908c232f444c88371762166c2eb8b011756312466f446195be2bea224c5d917610b665c38b8505b22e021b9d0d7014e5fb4100835b829e076a142c5151aa901761428bd7050a01cc5ca85db00ba015c53842db882e558c2ac947280bb00241428c2b00e62e5402e835b18ce14bc16d8c6486b70d6c1c88c4486b713bc103840f18560cf41f5863f11261fec1598c09199e0d6ca6081bf10a10a16142855b06e60fa420485db0892291a1b9c57b00ba0a140048bc30b860dcc053846117ce1c3c44b931b17990dce00482851786156c2ed805d08b22f7c1b98be68af700241f4855b0bb60a1402e8bc317d21e4c2978bcd13f22f9a230c17f293e26f4999846101aa32722adc073050a2da222cc17f0a3a0b9499943918382333a1b9d4cf0b120dcc44e4285850a0024039805d126e170c1c8845909df05fca4f9333009603546928c9d122511665c185c3174a029498d820319122e321c8ca3707ca30ca1b9c80531890a1649b8073050a2e9a16dc17f29810a1603985d708b201cc0048b8300ba0b6c0bf933313f2030c5c683a7050a32f216dc93700e6002416d43478a5e28e216dc2db174d0096012815b21ae122216dcb830a5e2e9216ac5d714de170c2c185f4831715ec8c391830f060efa0b6c0ab1a8e134a063c15b0bf5017602e8073018e05b4277810d172a176c0778c09082608c43dc918d072105b6063807315f2176c585818b00e6031c57c85db16160174077810d1636104c1b98230818f031c0b682db0bb6017407784090462461c40387b90f5a45bc0ad88530b220b540048a3f10262904acb855b19ba0efa16ac16d00ba0b5420483e70bb603bcb48823085ab01cc5b4807300ba00245c1810d05a90c6e0d9834682db0174077800902da176c2048231230e201c18d416d80e605b457880fb8bb203ea0b6c16d0bb6017407784090462461c4038009063735cc1f1842e857b5404367831a82db01cc02e810d02d9043e052898c80bb043c5eb807300ba043c15e80e9172a176c53880cd2a763a0467980ab2f4913be5eb8b950bb611c45384353914a1ee442a87830be90af6039810f15f2176c585805d0317015c510410f857a01cc087859112ce2da42e2818b31410af602e8a47021e0ee4039805d146d043e039810f15fa142c58783e50b8638d2087c07300ba170c50b8ca7143101761a9810f00ba13bc5eb85db1812104c2e980a70579174e3c48e06819f176c2e285f50ba6033a1a9c6f309de043c02e83530e2d0af615e8cbc86a72f5c2e282ff0bb6047c06785f70a061e24a9a8c672e4231143d980a70b8a33acc66815b0186244c0de979506a606cc01446f389de043c02e8c1517ad033e4299187237e21543d685c507e233acc6680cf029a1a668c38207082e091c56941bd837a07fa277c05d168513660df88fe821f01740398b9480bb017416d84d9018e176c08f895d1aee2eda063c2db0772136202ec2db00ba1c5c29484d9018e16ac29480c70b8a047c34c8be9021e13ba34cc58317be5c843558bcc8b5700245e140c787ce171417f84090bb6081c08f81dd018e4c3469d88071012059c0ae91870f5a45b411898a111aa00ba26cc937161d0b56379880916ee102c16a416d95e605b490242db80e60b6c5fa83b780e62da20b6c6991011017638b85c302da14a402e416d80e605b416dc5c515f905b603984d880bb176c2fa885d102221543d6840905b60edc0ee930d0b5601740048d73129a45bcc508035029a05b405887a28e2f1e14632878500121d0c38b87b5113e002431f47438f0a2d0a38bc7170e851ece3d587a1a30e460c3c1c783237d1e4e1d388f48f0b1e14c4087930f661e845f3840902d634ea3d9c0091786176c00487b30bea17dc9868505100e30e461891870afa45b44f78c3a8f272c3cc4087c50b561e4cc4085db0bee4c3440398db1b32461c75c89328f8b002459647b387ce17144298855230e1eb48b687b304291e8649b87848f27102442e88112d091e1603986bb0ee644045d2477380e62bf23a1d7c5177d1c5e6758c6502d630aa379d20516ed1aee0048b828d33463458b460d8ba62b4a2d5c3e32591141e0ca820d26b90f5ec1c841f073e00a21a9c461198d0b960bf85d1259e152438b9322811b47f452a407380e602342f691fd117a107441d9737001e027c33542398b56465209dc5831761023617297b104720b948fe813b2f62040c205820507de170c6008bcd056602343fd8d3b06ae419a09dc2e500e604ecbd88b388677140c0a442e580e65fe417291fd02762d545f485d9040a040c1f7833d1006306a172d1fd0206516c45282e5067a104408180730276463419d82050fce209a19dccbd161d0b968fe8707020508e63f38c44815f029419b96891b8901ce0398b2b015e01cc11c824f077d08e611c91fd1832040cbb682e517b21c1c5e742e58b86373c6324239815e47f411c83bf00e6093eaa181bb11f600440bd892f049d08e6172850b0472040a172d76d0206533c449918328b629a211cc57d0e8502be0db807385ca0f5c03995f723fa02bc2ec8ad717b2302caa3953b082a1eac28185072306255462f40af87ae47f408183ed00e657dc10282e5015e295c5248a73082a4814159877310121f6c535833b08425602039c3d705ca02bc11c91fd02060d4c03983bf083a)))) (q (q (ReplayFast.packedGroup 6 0x17dc01a815d01fe214a0b6c5c5161d03fe315869881e7065c0b680ff0bb603cc0dc95472a7654f43d58503031506e60b68197004a03fc0799535077e033e65e86bb019d05b60cb89a9004a017407995f91be6224c8c180ff032e0ddc50d95e90e3e03a4bca866f07ae287ca2d83bf0a3a296a079c05d01fe002407940ff832e05b46fb80ff037229da0b6c0ff032e176c02e80252bf205b40dcc1970bb6241a0b6c057144503fe02e81970bb600940398009066e02940b683e1199e53040cc815b01fe171410a87ab0f5a461c42a822d0bee03bc19d40ff804a01740528009066e371466780770cd65304039816d07c20f041e181972bf206e413d82af0d261a7c34d8613250a09e407f92150af657e4282887902762c8a13dd2bf02e60a549a08472837332f43bf870b11261e845a7419780e6065c0dc9617146d06e602e80252bf21dca0cbc05d0012065c079c3370d4203ca0cbc05d004a57e403994c102b632f444e85d922e2241c6758afa81ff1b6407f413b8bae04ea0b9c2951b7d05b6a7e944f066e02944938dc5199e530403b818302e6076c90a863b0c3a4c62057d187040e105c18689ab0ff5009601280af17cd031e2ed85c50bea214c8c3860c815f05b401280c7015e16ac2ed85c1135a01742d585db299e224c8c194c9127e28f20b6c025015e01741fd94fd0b56266c5db40f38a1e05b2057c0c7004a03cc0cb85db0b8226b4057419780ba009406380f30bb64404a67889323065324a808449160903ce2ed8009160e065c1fa894d040e17040dc8a3f0a1617dc56188550d721eb48c686a72b7a085418380c9018a057c29593bd061a135c0798778837300244a6811f0bb61fd40cb83f50b822c74a6487bb061a46fc0af8169005e56f2057ca19015e0fb42ae40af943229141f68589015d031e012807300ba031c0048b610bb2533c4499183299224fc5af40c780e600940048b610b822bc40638a2b0a165f143d680fb90aa3732063c02500ba01cc0048b6115e205ac1f68205299e0b344498b6d230615ec5b1833d08221764a6487fb128e0dcc5af4025886e01cc063805d01f6009451c85c3114624fc52b40fb818e009403981b9135203ea0dcca390bb6170c4838cbd14f2224c44e88050bea1e842c840fb83722bfa063c27b0bb603ec2ad802500ae0faca6788932306461c2f780c714fa326405585fb040205ec0cc8c952a021d6c36780ef09b65b52063c0c705990fae02e85c111460faa13dc0250ab603ec2c7807300ba174c28588a10d261bcc13d847d19f602ac2fd8cd7040208840bd922f294909ee2e083bf0bb209ea379c93f00b9174e2ec94cf1126460ca64893f1459163e02e8073001228bc52983eb927e1c8a07dc0250ab603ec2c783eb299e14bc449859192e20efa1f5c5db001211c41f5458f804a156c2c780fa8abb02bcbe2857d0aba1eaa2c7ccbd112622744028d7b0abb25c453e40fb804a01cc004858f0aba440407d458f942e4404517455d83722bd2057c5c102d602ba2adc02500e6156c2be83bf001210dc2c4879914be17642c794ce8ab70094004877d0bf217644838a5e89df3aac86843eb914e2872190cbf3040506ce0538bf321ad009603981b3004a156c05382010332435c0b785c30ba60fac5d286bf197a4c4c44986cf230e1d6c28780ef064213ec23f855c804b00942be81b30ab6170c2c8805d21ae05ec0b780a707f653f400484ef192a4c6c06a91f10b4616841b183371b8913be277805c8b2301740d983fb29fa156c86b816f02f6029c0398cbd1126460c4848b7b192a4c6c06a8b7323e210442d289470d9e2ae22adc07300ba06cc004802507f653f42c885d90b86174c1f5855b174a105c37986bf197a4c4c44986cf230e460caf4871f1236146c19b80a51b8a529466746f38b06228c60f45d3801230e22c8c5890ab7170c5ce88a31821118666794c103322daa224c32f29fa1b3c1e2844886e70cbc2ad42d98d9e11220d9c59108c20b641f5802500e600240d991010b86176c2e986f3120e31da0d9c37316b2160c65e81b316990dce2c4857d299e2d3c0d9c893014e0dcc86b9187040206640d98195008e1d6c07783208ba7029c2ed837321ae08040ad81990366065402382150f561eb48c38855045a17dc0778c5288c301cc16c8025197a224c8c185d31756160c3c8945b08c22de43558b8e8ba715f45d342d9804a0174039800905b21c2c004807300ba009416c8b2f0ba630fc379ccbd0d771e8444945d38bb616242be8c350b37105c3b642d995ea2e141f885890afa2e045c380a721ae26d40da81950bb2011c35f82d90e460cbc11d40af8bb6378c2fa402580ba166c0cd80250012146ca278337014a3714a6080af0c7636fc157459b804a164602e80090af6513c19b80a51b8a333ca6081b5032a011c0268143055e043431d457ba636070439a828f19f61064acb80a701360e7cb7292428ab71b3c1588449821a517a0cdc3fb29f9009602e819b0b86009422484ef87f653f44518c1a8893170c02e851b00ba0feca7e844911463002224c40f30c10096039800917062e945d382cd0bae009216cc6d715d5066e0cd84ef05b201742e1807300121764224846121ae029c0ad8201036606540238cbd112622748c18805174e17cc1668503029653241978b7889df01cc35d42d980e6) (q (ReplayFast.packedGroup 6 0x29c216dd75f00490016063800485ab2a6c4fd8b7e82ef36142eb8a17147235ec29787f510aa28bca2d83fd19f228c207bc5db06a503ceb908401037203640bf8a67063620c40de86fb00da0b540f58852800b03cc00282e316ed03ce51b800581e605dc458800501ee5c84004806107fa1b4453440f780120b24002817700c2176ca6486d7114a22acb6087bf100a06640d4830d1af603dc46688f711c2289a079c5db05ca03cc45887230db6170c1f783bf0bee214c42a918d0eae1d6438687a1016903ce52a85db0b860b9453e83b701e60fac5308847118a14bca6496c114f6229416d81a92bf203dc47b8a2487d7176c4fa8a70876f05b450843a595ee10144754389877235da1bbc2e5077e14bc2d8437384620092185c52f14e50b960138023004909b60128aab2a7a2a2a11dc02500122a9c50489a9152d08e64168a08817705bc10585ed0c4a25b447d80bb111508c6118816f12da086400b8830846331b42d783cb0802087c4c98432843317b40bd816f12da151438c4213844605fca8e83c1040617ec971823901f506e62e8967483675ed4c6f41a3871204ec5b8418b8afa03f209dc16102ca2d1207ec519107103ee172951c819f509c2a340c780ba37ac07d80fd127e03ec063816d00ba047c54780cf061e2aba07ec05d02da031c55e81af01f603f45478ae908ca228c55740fd818e01740b681af023e23cc36b950311465b0445281a912760b6a07dc05d02da09b2063c05d02da2a7c3f3805d02da2a7c8fe816d00ba2b6402e816d018e04ec07e8deb00ba05b40d783e3004e175c55e8407206a03ec22740fd8276610c07e413b80ba05b454f805d00c205b40c58ac900ba05b456c805d1bd6068c0b6805d03662abc66a813b074e2b843558ad0836705b454741a380ba05b454786310d9e27b20c5c16d00ba031c0b6805d1bd62b6402e840b07c605b454781b90346140c0c541a3881617641d2418b840a175c2f6810b21ee0dcc4f68ead0bea1b3c2a984fd09aa553c415880907d610b207ec05d0316009c495887d02164ce46ca40fb80ba05b407e8deb15b21c1c56840c78316040c54b405d814a031c012833507f2068c02e80fb0a0610e420182310291068e05280fb0bb601742e280c7004a0cd42fb88550f5a0fe421c8403090203bc1018213028503ee0638025066a051c1fc9763173a176407d414799ce06cc11d40fb804a031c19a83f92ec6051c244805d014a00941fc97630b8a080c0ad80fb10aa110c5d241478bb202940638025066a0fe4bb1848901ae01742e28201040619ac0ad81bf01f621542f98583174d03ee8c687ad07ea563c10c86b701864f6a063c025018e0ca407d805d0b8a04340d180a70a1e051c06183f50f7656f20d1c025018e0ca415d87c101f6176c02e85c50f1217dc42a8d9b0615031e06380fb082e176c02e85ef03461c7c96c95e9033222946af8912818f1f0407d85db00ba171406383770aa200143c486410bed031e3e080fb00ba047c3c480c686ef047c02e80fb0f8230244e08377110d031e2ed85c50bee214c8c38995237e176c2e285f710aa1eb442991832a061dbc3918975181a1564c6f8917034a059c06340fb804a0ccc07d802508f22e5207dc3b701f610dc02e85c5014e04342878147018662843da889f0f5a215401282bb08f2600c5d291010d6e35ec5c1917928225b6c5d344378bb2009407d84790912017408685c50bee215420587a70d9e366c18f43b78bb217bc01280fb00ba043423c85c5076e029c2878147018662843da889f0ed246bc382960c876f01742e284890bee0edc42a40fb804a11e45ca802508f2017407d85d916ee2e943fb920481f70174012847901f613e421b85d7174d10de02e802508f232a45bb40fb8b8a0edc24480fa87d71eac44997cb22dd0ede01287ad231a572c8b791af244a58b21d2c3730bed0dde62e858318cd08c6077823086e70fb442a908310b908c62ed85c5046212043dc85030f5a5a0c0a5436199de03746c0430b8bb217144bd43019b6a0e6a02ec30b004a0fe419a805d014a037c10f882f056f050c0b780f181ae340202ec02506161fa459c8025061601741fc83352ec603c457e80a501ae170c1f786d7056e4c4c5aa86b704024f6c06e8c9c856f1b5c19e8207056e372418094f481e30d8458f405d86c21c8c012830b0fd20fe419a8439079601745938005301a170c0788b3a80bb0d8402e830b004a0fe419a843907962cb4002980d09fe2d4a1b0c02506160fe4a7e433b8a4a296a185c02506161f045a1405d804a017457e40678666019a185cc6d01be100410f816f014a342401243078b961a9a16ec5dd0a9d0b362e394e284f733441c342498b9254aa116c62110ad085e2f383a4837305b46f341af8b860e1a0cbc72317f503ce16480f283170d341854005869a00120bbc34d05b9035e06b824882db07740d740ff84163412064c69d032503162d0885a815f57b40bb40898c9a022201cc0390ec901761b08102804b03cc039805d004a57e407f8b690bb605b40048a47161e2f0c4ae83f50a1622c456185f70d72214c42a87ad231a245cc6f91af019203140ae8357015d03fe0c585db004a03fc02e80f32bf2166c587418b81e60eda07fc11f01e6017401295f900e62da42ed816d00122c3c5e18bdf07da14143dd8b1d042e) (ReplayFast.packedGroup 6 0x6c07a85df004e001c02ed4cf0c32224a02bc0050965009e002801b01ea008c01294cf1126461c11989cf18a900960028c7e80470014634401b800a0fbc53a8a59147657e42ef8a810e1e004e2e39465299100262ef8da2800f00145e08bee800b00148fe8013001201840028713000e17bc02e802307fa1da401380570036376456b81768037009c009800900c20014389805d004a170c0398a3300362e2a02bc0270026002403080050e26001c02e80250b8601cc2eb8af9142e0fa41d240278bde004c0048061000a1c4c3b4800700ba00942e180730bae008c1fe972101ee46343e08b3507ea563c6ec86bd069615f405a4025800a004c00482bb0e260ff42f787691a9635346cf4013818e009401380f30026585c5e14025804e009404b801300ae2b22013c0250026001c01340579b0a161402b4025812e004c002802507f20c9cbb18107061e2e0a083c013012e00941fc8005064e5d8c2e18007143a269c57a4097812e03cc0098ad7185503ce0098a60812f004c0038a1d12322ca2013c16d150d004e0638013004e025c0b681af0bb2001c002827b1b6617dc56b88551532212a04bc013076d009e0b68007151d004e01385c500e6175c012800501e6025c01380f300262b5c2e280730bae0094002850b0bee214c8c187a1020e2802079c027004a0014079832707f20c3cbb18a3681e7009c0398025000a29c44f697e70315025e19383f913f9009e00980730bae009400380050b86009c04b832707f25d8c28585f710a61e8457e409780e6009c00385c30bae142c2fb885323061e8404b85d706e60f7204bc025000e0014b4981bd15f1009e0038a24803b14746ae936480371044394850b2b8d004e0638013003a176401385c50bea214c42a91830f5a554c04b80570036516c6e995471415025e2ec85c50bea21543d6955310ba20444299183000e060c7c488cb04da2b3c6c240278036004c2e185d90bea214c8c1801d000e516c54482cf01e62bda00ec1b900e6175c00280250576001c00e841b064e0fe42e185f510a6460c90d945b2ec62bda00ec0730bae001c2e185f510a6460ca2d83dd085a287a009c01d0026009c2e285d90bea21543d6955300ae025ca9e8aae812f46343d69553197a281202bc00500ae3612013c01d0026009c2e185d90bea21548c6809702da001c2fc8a82812f001c6f9402786220012009c013003b176404b80270b8a17d400e85c50bb217d442a87ad2aa6463400383ef000a28341368323235e361438680b523fa0b52013c1eb0b86009a04bc1b9004a07ac20580050b86025a0f5c5d9000e0fbc2f785c30bea21548c687570ed21c14652960d168106e603995d710aa3e248004183941a204c5054107ad2606f45ca4097afce1ea202bc32707f2268caeb402788160f8c2ec9034803701cc6f54013804e0012003c16d0036047c00280130306004c00385d9012e006c08f850b0b86015c2fb8aa910aa041c208918d077e571ca67871f11722ac2009c0070036047c6c280970a1617640d785f710a6460ca2d8ad0800f025c030801b023e06bc13d8013000e2b22009c2270372025c00d8005002647f454f40138c3e06bc2ec811f04f617dc429918305ca001420f85ef082e1204af4950103d65104077871f0d9e0a2c146834905860a1431c8012844f001415d8097035e176400d811f04f617dc429841f10960c9c90d82e1153d06e604b801b023e01841bb8ac8830747f411d40f3a3fa001204bc01b01e6060c0028025010e01cc04b85c30816142cae387291719025e04b8005004a021c15d8401170608240dc40978306102c03985c3012d06f6285840b000a5f9c3d341b982fa4eec22b8d9e830700140128087004e2e52079c01b0b861f040399721004a0014079850b1ec63112079c073082e175c00280250576047c01185ef083e142c2fb84812b8e1e9c42980ef0e3e1b3c8c396c5237e0a2c146819902260a141cf83d70df605ec0ff40978bae34da013c3110049006e06380970036009c53e401b812e00140798097003628142e1845f01ed006e04b8005003603ce8fe8a028037025c00d8005064e106cb90965d0506282a00dc097141a102c2e1801b1b0a03ca00dc0970b862834205801b01e76384502401b812e283400d8a1304721c1c50580f30b32280a079c2390e0e282cbec8004803708e420583e30bb2170400d409780e600141048025010e0c4404b87c114ba28cc27b972114cd025e0028025010e01cc079840b0306170c04b818b8e0e29a204bc025080206e406c95ed02fe1744002831b07ae089c38f81bd2b8e025cc7a418380e60d1c0398707004a001429797d914d503ce0028025010e01cc18580f31465040e1d382cc80e7009402e8d84800b05b41718de5000a0d4c3f382e30bb20c3416d80731b0a040c20e85ed107646540c180ef040619bc03e98f51a561e7a039c073154a11c45424103861a0b8c4f0835305b6176400281030a1617dc429918328b6062cbb68c0322022c620c5c2e3000a040c542818b157d0b6e00287e705c60b6c5034353861a0d4c1718d2b07d510b62ec837287d717641718005020630241b9c40b1a6d0d4e17180c70f822942186c2e3000a0dcc55e42e382da0b8c18680050fce0edc01280052ebe0c36171830d018e2842186c00502060fbc02e85d91286))) (q (ReplayFast.packedGroup 6 0x5ec46408c3d0d82315209fc00516a2440463c4113800a310c5c497211851017602e813f02260ee4205820507ca22fc61d82cb1836514c0b641138226177420591c11126460c3c887630d9e2adc4e5810d16ed04fe205813f16621afc0bf8b012f62514c59e8b2305662a520bfc6bf07ca22bc591851106f204342df88d1246d04fe089818315f9044e1bc85bf0a220f9435f87592626224c3679187246e03bc48a8cce80bb04fc02e81b117d2179428886c9022631245c38bab235e22748b89455018602940bf41b18816178423041af8bbe35da02ec13f00ba179c6ca95cd0a2236041bc88c903620f4436485a30b4a50cc2fd405d80ba06bc5b4405d837217740d78b8329162ddc02e8ba483730ca42888379021a4dcc91b8ce7029202449a441af8bba102c230413f827e060c0898b1283075ec45968707167104fe5aa8afd027e177c5968b1f299222948c694cf29162d4a0bfc333029505de65a8445005905b65bd813f8a22356a089c51106c1041e00383bf020e03b402c812b0d7e187c22c811314c2102c09f83a714d104fe3ce8a7a8227001c1df931b051e0a5c7f84107800a03b402c8dad000e0efc5328a4b049e28ec1038409000a001c1df81070f3a4944b578a80820f00141d382cb14da333452c40ed800e0efc10480ed0ba20264b5640ed800a016430f80d30966173c92685030256270c5eb8c2b18ca317438785c70d7e40fc80b84a5231d034e02b812b000e0efc22c824f00b2034c06ccb69081603ec5d240d380b20fa40698bc3081210bc8aa8be681a7015c09589c30812173c02c861f249a140c986880d0f0203ec63880f7207e1bb42529016813302646d440758d7e2d8a01dcd8d007601d430584a3224901d625798a480b3001c1df801319320c4441795f72bf2273c94b833119561d9c03a8831282239fc8f893db0b4616842df86b7307a0d8c66b851501a601640fb964680b30804150805881a700145328a5914760fbc45d408782de06d40fd407588021a1c41882f28027001c1df801319560c4a02ccfe51fa23d6c7f7869700b23fd2009c005002601d42008223010e1c7c259800514ca28ec54089972bd101d600383bf002631b4089951f193a327c01440138462001c1df80130e6a109400383bf0026100410480970626006433292b1037e17a424288ff0b6660242804013800a001c1df807501a623c48b9801281a7001c1df8c6d08020a2464e85772a7234b4219848502f605bc4104007800e034c06c83ff2a15036600280d32a1e12cc00280d32a1e29fa069c00701a6541c08380d901da001c8fe8b8310b2187c81f87a10d9503660698007027e03b45c1917301b231b4b908c2707ae1c7cc7d4107985603b606980072a0e03b207dc5c731c103b606980ed000e154407d91fd02da05dc383810682ef18fc5ff889282db05fca8e92a725ba07f400f81da8233179c4c040fb81a60c4c04a80fa820f0f8c13a88091ec2314205dc70f017503ee0698313040201dc03885cf000e0aec19282ad0632230c34984030d9e263c2ee8763293622a2076c007083e034c2e785510bba03b40bf920f044654740fe820307860f84061807d25c604ac07d95053092493414186cf0a060e7438f875d115222b43cd881104ea04bc53840ed81a604ac029800701a603b42e7924d0bca1544083861f05860462076d2dd28725e540bd816f01d9046606985cf000e20cc20f85510412007c08c820302f6086c422874d290d046601f8845045a5ca2083c5e5083e173c104840105760c4c3a683df00320a2c08c852710e21f32076c0290786536a069c007127e025a063c00501d9025e0028013896603ca003c0132a1e001c5fb80132a1e001c2ee80970e4e4e04281841510b2478a04bc0132a1e001c04b971d1705025e009950f000e2982009c005000e004c0cb8a59003700140694013800a001c009801b2bf2025c1268c29188208c42e3945b178e22941f986bf2d49025e002809701a6001451d972114d9025e0028a6518522e2407a86d729e9006e009801b012e46dc2df802311ca0fa405a80bbae1a1d5a04bc007004f001461e401b800a001c00d80d301e5004e003801307f63dec20c89dd2eda009c0be834127763444148839c804f0014532971d1711004ebb68005000e006caf583ff02fa52fc38284b3000a28ec53a8a810bbe0fa4009401b800a29945c48c2f255a5a82003c007004e1a443938097003651e460480bb0446547411f92a7016e4b8c33540bb8e0e300a04bc0270b9e001c348809706721c3c294812b018e014c0bd821901763fd200dc027000e025c00d93810a06084c68380f78d7e2f9a063c5cf02564e0496e8433047e1e1c1014027800a30740028007018e109c259802681e7001453f40c7800a001c06384b32bf25db4079945b114a4634a67802481e7001400d8c58818f001453a87912bf222947b08a80816b001462a40978462001a013c0050e0e5db45364007804e001c5bb92052ed2201a039c0051751009e0138007241e109c19c83ef08123fb421787a1100d009e1f78007004e0024204842f10124634a678c18804f295400385df07de250a003c007290a30240039485172a5c7401340618d7e2f5a013c007290a29c2003c005000e2e6c5be95f9175a006ebb594ce800f001460e80050036001cafc84b2800f) (q (ReplayFast.packedGroup 6 0x7e40d84237800e26bc1df41f986560cc43b381f92cdd087e7428eaf03de3ac2090ce2b1d3e048476a41f98d7e2eda0ebc6bf161d049e35f8b68802b1074ae6869101e600546fe812703ae35f2093c127002a57dc1c385eb083a5cdc6fe95490d2207e410f84710c3e364c088863d023608861ee89a1032d087e00a85eb046e1a448fe837683f30b8409380152bee0e1c2f582372a921a4419383dd06ee26845638196824f158c00a841d1bfa325c09381d7808200fc73f4127802a1a441fd811f1bfa59442d182ff2bee0e1c2f5823708e2187c093847d0d4218d411041279c56020c13140158fce0efc0038127300e58ec2b181d707f617b43e98015043d075e09387e7077e001c20e83fb03ae4e5c4f8823c824f10749e687e7077e001c0e181c923621f9c1df8007038607241c38691024e39fc41892e308e2187c6c94127939e07e439787e703861a4430f84711d3e40cc07981271c5601042a241f983921a3c3f383bf000e070c3488515022213a431e86a10191005620e9779002a08f20d7c26703f1026e19a809b06660964068833304b211e4052809b066a0b241348187298622440d783010ed221fa0d7c11f035d09a605280d71376143c86b8929030211fc51a9598835f0a34194826906c20c340d7824c8137029410080d7193a026c1a4838d0302080a1a4c0d7037e327404d80dd0382050c0868203009a0bdc39892151b8d0cd61a4833507f210e41e680d7199e53046a18c9c86931f9c03987e9056f02d4b90834884b331b405280df08020adc10f413f827e096227bc4df0b79135e1e189d889ab0a344cc8328898b0d1cb0f83a488db1314022846c889f07bc227400187061bbc441872b00024c5a259ce031c56511c7104489a07a155c81244858bbe067c4e94005800a5a2a1c6c00507190e1e0028386890300145774477800a6052238c0052cd5117e0028c8288b70014b2a4459800a5922227c0050b2911260028c5a888b00145514443800a2ad221bc00514d910b60028a58881b00145de43eb800a2df21f2c00515810f760028c0687af001459f43b7800a30a21d2c00518950e7e0028aec86ef00146104373800a2fc21b0c00518f50d4e0028bae869700145ae4349800a32021a3c00518dd0ca60028ba286470014581431f800a2e42189c00517110c3e0028b9a861b0014631430b800a267a176c005178d0b960028acc85c7001462142db800a30ba16ac00515a90b460028a92859f001452542cd800a2f4a161c00516dd0af60028bea855700145ee42a9800a2d22146c00516a10a2e0028b32851300145ad4285800a28a213dc005164909de0028c2284db00146074269800a279a131c00518e909660028c36849b001460b423b800a2f9204cc099232508e620b85e10c2222943dc95e9045e1c7c41442318bc2257a116c00d003211dc3e742278be22d0c596895916a508665a58c5d1aa630c2109c2192fae0c94109867d1ada4edc116421384325f5c1928213044e0bbc13183c30506107c1ce8685045b0b0c56e4227864a48d2111d1592252123c89e42198432107c20082bb04121d3419297d705062004303421b9c622744823421985060864176832510360a9405bc0b702625dba10cc3252fae206c14182bb021a02dc6e097cd25125dbc325826124de194415442138576568c8e740ed8b9e46dc07641bd866609a2092c01709b6049205fc5e725ce02fc36341b98a6e523c29a417f87824f620bec06f090d05b619892012a264a5c18883cd02da097cc5791790e7e27aa0b6d20108060c44a89975f0662059c0b6817f02f906c60028c1c82ff001436793c5183a3f947e880052e3a2c0c5c88b8907063e24b8a416d800a5d7ca89831106622b140be816d055a4cb436e820304024f6c3978ec709ce4c8c1bf8c172e3a2e8a0bec005183a1b5c7f9416d8d12485403b94a682cf047c0aec059000e1dec0be83bf068653ec6368c8e810b387c7dd80311fa60a94155867b02ce3fec0ae8ec9010a49ac24d900082bb00147dd8e1f1a3634740b68fff0982057427184eb297a028c101838682db03bc33d80311a32125c93d926b0fae4c1c40f811f024e10349118e95016e4bec802864924aa096c15982d1067a1b843ee4085810a04847ff94031d29059e33d8491102a4ffa0aecfbb200a192433d8e1f0062500c74a986504b2348c3e187cb06f6495c3c5900124d2126c7ae956524f24d5c0ee80a30aa2116c764411389224e94ad440f98b9e5822068c005011631a2059c5cb07d24974c6389891926201c40487090e1a1ae43f282470f5a5d1c0ae816706ae1fec05980d10f1e1dac3ec885f01f21b5413b4105800a2d5a045c00500ba0fa40b6808b1666310c5c485dd0772044c4a18bc7020a065a045c00500ba05b420583e9071a06c40bf85cb21ee4404c7081b9021a06f42f095010ec21b3c0f580d7063e0f0438091db074e1ee4052808b18b208bc218968c83d700145e9872917e106f60028baf0e0e2e420dcc0050816060c2f089430ec2308c3948c068363001420583e90ed206c45ae8b030bba250c592810d213e201c4e39685162906c620585cb21ee63840d8810d083e0af40028baf16de17743b186cf063d06c620581830bc21d8438f87450e0a25248d74183800a2ebc3c88b7c82ff00145ae8b0319862cfa0b6c00507d2) (ReplayFast.packedGroup 6 0x325c4c397372b9a55248fe83df01fe05542b595b70b7a17342ff988b069a0e1c132833b010a0dd439d8377822640047e18f15207a618c9e9411382263c440f78ffc8227044c0f78f071e1e4fbc78b41139e1a401c7fd90030ce64db2042c38702b621340a89337054a0ce416482fb0d6e044c1bb80851ff90dde0f884b31c3220647164113a046389c7e1901302263f6a19dd88b070e0cec99b887e86770dd439d88751a6607bc78884991e2d0bd62478f40859f3f6c3348f088563207430242a985523e8c87a81e51cc10aa61548f9103ce3922154c1e903e2383a0bac175002a0a3602b81fe84b3187c0d9c4711fe105d6aa4810501fe0e1c0ba80b507520cf4b3283ef04b208140b0875103661eac12984110ff60ac448084710d6e0fe419882f4850b440416889a107ad08861f2822106ed05d60ba802684b305d401380ff070e55248fe81050046093e22c8d3c83ff036c07941bb803603ca0bac0db0036025c8fe9549085a10dc00a8285083a0fd42e5917b06620b3c08bc6bf138a1d62081ced708d201140ff40ffaff2582c0dd95f70bd65524aa19541049e08040fe8111022e0f44201815b086219b4020863301fe547c292833b0b7e1c7cc5f8ecf09ea05d4304873d0e720964538828d14ae293c0818a4c851b1b5c3af88ad102229a44098a6084b3096414681591856317463286d70a121c3c8a9428d98120f9cb4a821484b32d0c59c8b2d074e0f8c4098589294220220bad543037608040fe8041022218cc19d8525317e13d4336824f2ff217ac76795492c1657dc0ba82a9050a09ec14583d7051a0e9c36b850921fd05d6aa181bb03fa19b410080412a820f4407f85bf02b65524b0595f702ea09b422f8d6282eb550c0dd820103fa0104aa083d101fe16fc0ad817502b30f9c0ac4175abee008a0acd0cd1e95036e3f3802302ea101c06d834f02b216642ca810881b716542cc81752f460af435f815907d2036c1a583d719b6236c1d5889305a2277c12c40db8b32519c06d85c70049036e2cc80db070e16540ba97a3057a1afc0ac83e90eb20d244499769089105d68fe81b082b316648fe81750b3e056413d834f12ee11620acc1590b3e16640ba8407069e55241eb9665069105662cf859902b205d41f491fd05a20f948e088932a92236c16a459f8b3216540ba8b0f0b9647f4206840708e235ba2cdc4070566365c43245998b2a11c430f838d1fe116563f3876906663fe22c8c33323ad163e57e98c116a9162e36b95032d8251c449e88a48b134a842c4910f0dca442a2c4d2a10b121b8c88445898dc24a822c2cf931c96079c87c45838afa1254738457d8aba158c25584931cc5158e25784ad120515766c798670962126c899455b8b464f822a9c6ef0c35153e1e0965a8a17142c6768931274510a66328c450852319a29bc1f11ec9077e6c8853703be07b47b245379c4e078c70444438bc2110a29ac73d25ad14be1f496ba8a1733b428584a30916398a285ce59092e445a174c2e91a1d14162d2938c89ff34b492644fd8e362092226c15b1201110e1f38409045e1ee44888202876b543c1c341b788161aa20c2c3fb0899034619383b50fce5e8c04d8d95036e5fe43b484710c3e03448af94c1030256cc0c284691cfa129c897442b8e7e62ba202c4051c7a3902202cdaf094e126c85243bb9c860eec85c84b121750eee24d849d219d0c9e1938387080a0eec13183010dae101c1f484430856201c8c187630b2e52e423cc6bf17bd110e20283bb07d2098c18086d72f46101c2f383ab17961afc3db86e90a061b2407d8c4e880b0eecbd182630602101ca54840507560eb459b8c2507ce0ccc2178c2d1011101613194a916960eec1318301080e261413185e7080a1b2463844058a22098a1ddc7e718b90c9ebfc82630a220c9a1dac5112ff20c9a1a4c6bf07e610141d594b886031f9c18094530692110c27e8abf1816307c1da97a318050ed620583ab28b622b440883b5077611e459044fd8bce13e628886c888f352a45dc44438692514c28892d518310d2618083870692110c23c954928a653e458f97510f5a20241da9453180111e6a298c1a88870c041c385812f461464a2982dd18010d26a298c0886031444bfc8301064f23241bc43018a22360408594531aae029c9bb92b1298247b4023846e85c31024b48962683d72f9c0b183868213109c0848b0f07fe07ac18080db28ce0e1c186832728a61c5417043278c3e1da4238905485c32ecc5dd81a105c10c361f4840b1286165c2ee832685c32ecc5dd8bb90e520b82180c3ff07d2109c1df85dd12860c042e78715061a59446d0430180ae0b3a0f5cb6902122c3c1f485e1128607acc3b8301050e2eda180c30106e65c841664301aa1e0e1c1d58bcc83d70fa42f089430816201c8c39183045e53540cc871f176e4fac0f5950f17d21cb41c3410987d2102c084830116d20cd62178341100e167c4044301866a2fa2084c30102120efc19ad8fb0e522f32186cdd1176504262e5840b02120c34193c9691add0c361f485dd12862eda084c3e928a604241b982cd28b6229445687ad102256f4b7a80c3136e110a180d7a311be0efc3c885dd29aa1c7c2c542e18bba1e5ca6a42898ece25ca118c50d046109a62e381d71add099e1478297263509661f987592382171c14441f98656))))) (q (q (q (ReplayFast.packedGroup 6 0x109c10c8b4b0b9e0c9c076838707d2626440391830562313467485d5173a0efc8fe8c110dae236c3af8bdf0e3e000c2009173158e239c65c42b1b132201c8c3842704c6002c076840b061a2e7415885e111f208bc39a8d5918210c36131871523fa5524200830d182108660058389189a29dc205834f04322f7c47c833e8713102c1a785cb0016098c1938219220a278c5ef97210a5e1c1454883bf02b663ac1c44327801629da10cc5cb13c60862005c3d1064e002c19385e107a20f9c20583df189a33a4230838687bf33c41e883e7064e17844a18c10864f0c9c5ce43d184c653e45a543cb8e8a1be43a4439b83321c7c12883be8433047c1f38211314208545ce80b1023e62644048811073622b410c439b84c617741df861101fe31c4af38386843346348d794d5043231c41c483070a660e6c809421984c60844213918d0c2246bc1df87050e523134a3c865d04320e1a1c4cc312f8a31c21abc15b28ba1e3219fc21318210b8614f98f0857332dc530424792ce28da0d4cb53019a2f9a0d2c1df070d068e2d686048163068c5ef40358aae40a2005c3b917bd00262e585df0812081c1f482e1085e14bc6b79067100e202435c9187048e1eb411795bd035206940588035001623dc3bb877100120ae43fe87db0ffe1bd41ab833e802752a4a87801285632e741f4840905620e241e5842f100e461cc608c72879753e45464389877e0e541c342b185620efc1c398c1230e201c97442b188120d3c08f82b111da2b9455685df07125f6455d42b188120d3c69e82b10f7263045f1895118690ac62048d3d069e0e545f182b118690e561f484092d2263021c5c46b1d4e11a21bfc2110f1a5d1a0b6c09b02da03ca19dc3e72de2563c38286b72cfa50240ad94691a2d08fe2e792dd08665cec034823e865f178425b41e383c6352217ac0ff077d071608f81c485df03a474981c5838a0af2167c01500e50ac61998c2c835f13740d7837084cb089c1c3424b8aba15f42b185831cc108d6a288190844f06440514223abd25edc45241cd88360cbc21c83c50715072e86d86e121b9071607980cd0209068e53b80cd169505960e2861682b319d49ad406382ea068c27d850d0a2259142f5850102ca003c031841d08460f041e580ff070e4e140e5945726621ce439e81c52b2205640c880a3008a0dfc69941cba87233dcb2b41a38346018c11a80ff035b4b1c1c341a382ea018c4c3823502ca107421183c10082013c02394390aee068c3098472834717aca4c81ac82cb05940ba85eb0a02136c4b0416580c608d42a2813b8a4a62fa031c063192e018c2f588b30a01044e411811184963c0c0f48f30810b068c09d8b2880c705d44859549001a47f4089921502ea02142f5823d25ce261cae681cb01fe0e1c031811104460ffc4a28def0672187c0e681650e7e4cdcaf0422382ea261c8fe81ad81fe0562088c01507ee0fe40c8878d01d229dcad687671d0d018e0898175010a17ac0e583c501fe0e1c031801507ee0fe40c8861f2cc6044402280a28223187c0c8838702225ffc13c869f035a11ca088d7ff1b56194c113811080c717ac11e95cd0396018c11142279a2607bc699406381fe05d44c38939001a5cec96e8045070e089c0ba80450bd60ac43098062844705d44c381cb04ca03fc1c382230e7e028c027847284cb21fc03f83df1c61088eaa4800d23fa044c90a820b02ea02141e485eb047a4b9c27183c5078617fc2de97ff0ad6132c13c86b50c3e0ba417782a48227082c0ba8085079217ac11e92e709c6044c33085bd0ad61a6c3a341cd82b20ffc4a283391fe2216407b870f1fe905967f888591e16059407b41138cc2072c0ba89870c3a119c1058085079217ac97384e323fa003400783c501fe0e1c19d97eb072a0a242b0811302b1072e04283c902ea082c1eb92e709c64b520e2c8dd009e63aa042c175010a4b9a088c1111e7a3d242528f46822304447a8848d1e85044624c82f4810b05d41e8850d0a2250ac0e281cd010a0f6c07f85eb0416044408d854509c609941eb81cb056256ec11182cf06df028c1c342cf8322464439d8ddc844710f40ac8613008a018e11180632059072e105817507b6138c1eb8511022209940e28545023614340e581cd01fe17ac2ff87670b7a15ac16792150c761874313873108ce58dc0ac8473052e0e9a0acc38718e231745a58c110b96058c0ac42cf8a1a0f4c167850d0a2224e4021836f008a1d9c1c3822782260dfc1138f1486ff0e1c2c6837f070d0dbe016836f0f2a1e3478a8f1110863c22167c3d307c60e1c1f281910f1a0b3c7888f1b0dae1f5a1f2cddd0e7e46421f1c3870146013c0c884730e7e56421efc3df227a12c48a043df8936118a1ebc5cd25450f464858174874f5cec9ee437f987231946a98b52810b0214c53817506ef1434029408582ea573497385eb047a0444132808506ee4a642ff843c86ef05d4ae692e70bd608f40888265010a1d9c19dc1750bd61812132c5cf128a595a042c175121605d497385eb192e261cb9b95cd2a9247f410583df01fe0e1c1328cbb0ae20ac4173988b010a044c99b837e800319e40004113869a028c0218d9d0e7e044c69940859976622c1a68387010a028c0218d9d0e7e0dda042ccbb31160da40a887470c760212132c20b02ea17ac11e92e709c6) (q (ReplayFast.packedGroup 6 0x172c8e0811711263114210838e88eb1b5c20a8005095a179c19984750f6e1ba428186c909622c3c5a985c72f46045c59c44b18b9635ba053c0050bce034446b80a6895f1a8405344ad866e0ccc25584ad172a2da457e8415069d12b619b8333095a081c5eb44ad8bc211d44a144aba9f20012103c2b30dae5404452918d23ea081c20a83f3114636f41b288610fb61d54044c5c7006e1bc404444a98dae33fa252cf791f160c1475f445d8bc61734302851d31d6152432f873903f6117425244a79c3e40040f38f5c894b11ac8d48d6903f50e362e7800728ae0efa169c39b1c990b2e35f840b0566166c16982cb114a1674a6440fba26a10148904005800a036c0394005800a0cdc1c684a50046104c07d44a5865a06c21c6c3330579001606d8337065a0e341998471004a519c25282ab000a59946b744a581b65994011800531c1128e718901f08da40ea250ccb31a7d04ce0748132806b410c01a8f6a89331264812903d080a405224fc49f08c611cc817449fa0260f7c808449d873640c224dd047203e11cc82644998932112c239900e8933408c2119012892f639c2868d40892b011423484938b9a32c2080d3490202272a0d1c5a50345124685590bb080a433a247d0a908964292244c4891ecd123683b840520e90c9e1998326891705dc1df4003894e000a23cc4a9000511ce252800288df1424001446d8946000a231c4a100051186256800288bf161c00144598afe000a22bc49d0005115624d8002889712640014449892e000a21dc495000510de2498002885b12440014423891e000a202c48d0005100e245800287cb12c400143e3895e000a1efc4ab000508b634a800283130d04c6940bf831202fa0dec4010459022e213808a820f109c08340dd81ba06f2069c11f01a50f1e09883c682b3017c0ac43d1a92205d2076c11f01d90f2e006844a8777195423643018602036a1c7c415071d0b2e1f982ca84bb172c12e41e38b9e4b740208872805f354401796ee831b17842e5899d03c6358a00cc01903190ec622986cc8753000c202807f07750e6e24f8002873315349cd820287130c4c2228d3d06450dfea6f82ae86df097c30f40b1a81602c2128c2510b090d867e38fdd000241421aed65f24090d5e2c68002868b031c07940a78a26029c10090d701c6134ca08804f276a48c43a3856f15420e641d8433f998a155c2aa8f8c82ef05dc70542919f0a33142ac90be82cf5c841df40838106000a099c61f048e049c74f405182ce04cc91284b50cc616e41488051029203ca028c66300a248942f2846f096a180a0e5d0c7068a072a0b3d41108ae0144ac981670a7a198c2dc81fa82cf198c2dc854303f504ce91284b50cc616e414896470266014419f811f070e43240b39288868b431c37186e521c10cfe14886630b72489425a8ec682670a440998fe486531cbc0514133a44a12d433185b905223b1c148813303e23fb2099c133244a12d433185b90522591a099c6630b72028c099872f1c110ae615c8b2c83f7080c1b7415382a6055c0d2c1fb03490c9e1ae8d7e84a309440f88d70862b0c840a5403b8076134c00142639fde1b947f542519cd207a4708424d801a004445a81d2849701bc26f83d7090d092604d80f28477006c013408583ba021210cc16102c62f1209fc0770739038e268824b000502c6266850b0005019623980038006098c0718065016208645a5828911020dfa071c0e3186208ec03282190ea22d2a071c2630ece513c09f80e300ca08645a582492bce29e4b0d8be10e265c74609424984322d2c03280b115c6283caf18aad0e265c7455d413f827e53bc3b38262827f098c3b3826329da098c2e683f70e361d2c3a2867f0e6e0d1437e986d06e1038e0328263016208645a58a9d0ea25d1caf38b8102b62e7c3b384fc80cb08ec131876700ca1eac8c380b10432038c936824d04c61eac8c380e324da1ebc41b8289027e1d9c1248b670662097c21d4249843261045a5413f84322d2c382871b0491038e071813f04c61d9c03280b1043209365c0888106ae0c9a09fc26305122e72071c7ab230e038c09f96ff189904fe13187670e6a1d2409f93750532238a09fc73504c61d9c3d59187237e0664128813e81c7098c3b3863680cb1eac8c3826300ca1d9c18a823b24da0efc126870f01c631da18ac0b1070e0c5413188810ece08645a58161069a02c4193c1911e410c56131876700ca1ed444f87ab230608645a58ba10f2247045ba843f16cd09363da889f043246bc5a5424984922e7a032c2630ece0934626826304322d2c1a680b1070e05841d48065173a22040c88f0c80cb1ebc3f782191696019438287ab0fe25adc18a424d84c608641a680b10e6a1d24a7692ef0546099211dc0b1070d04fe2f187350aea54e469685b7079502c609f8441066e0cc410c80b101d2187c23c8e9e827f09343b38219169657dc09f8c4d04760d84b8691c0849b1d9c10c8b4b0476470444986bf0652172c09f8c4d09aa1b5c3e381f91fc908ee0b6823a827f1d9c1268419043256044d88341027d09363b3816d047608645a583612382224c8c18791049a0734186d61701e5086610c826285631b14bfa4219a9621d9c001c00318b902ce1028f890165002e2058455100e460c1d685e1121a57a41cd8d488007014c005840b04c6) (ReplayFast.packedGroup 6 0x10b4811413f893a000c22a900e826f400470f80031ff5046e84a9097080a426a08bc4b329e1029e053911d1caa115488940a7814e000c2169130814f397c2028e68811317fc4374085b15e19da02ec4711201001600285e50a221b2404280a701120cdc199805d09562f6c6358b47058e1ed444f80850666022419b91c117b5029e0538085011212ac199811717da2e941dc8b58822f102c19984ab00ba0fa421788090f5a5d3c13440fd87c60c0403f9156811300141bc83330c3e0014a7c808900ba029c19b85a30b9a03f408b903f06ae06345d24117800a144424b92d708fa04dc1f840fd8b460014a7c85e3014e0ccc09381d7082610241fa8d87085d022604480050c120ccc30f805d000a144c823835701ee4152044d4ed0009021608d80850666187c81f83330c3e0174044819f0aa2029c7b49437200a07bc78c408580ba045c00280fd0a26021404480a70666046c30f819f0aa204fc70a81f11f2d04fe0ee84530af201e46c592b302ae1a8401d85bb06ea152ca0841178aa2022402e819f022e03f208dc0850112154402e8333082663040849187100e369208bc05d014e045c7b281dd00f24acc0514117800a144c2bc40fd810a0174044819f0aa20774053800508be045c23b80e301fa07541a0829f0c12028c39f873d256662bc09f4117800a144408b803b0d0262ec7ce8fa708da384a08bc42b000903f67d18fa70892384a042c4ab066e0cb402e8089000a0ccc1ca85110bca1b240428b0f022e2c6a06cc80730dd021619b805d010a067c2ef84172621022604480fd00ba029c199800509562c3c57a86bf24ca522c5d24089814e0cdc5ca834d01fa029c19980d906820fa40a28b0f0d7e102c2ee832d15e60acca6487e1114a47d48c6811b06ca1d64044925a828b01740538333000a519c07c83ff25ca049c5d2815b0186160428c85c73006226444d88370fc614e4382837104a60b5c5b440d9814e0174199814528ce03620a2c3e90baa2bda07ec05d014e03f40a289f302b6058c5d2871b00ba0dd414e80a2828b029c19b8b9481fb029c1ad8ba500ba16040538333028a5d443da889f01fa47045b0414580ba029c19b833316ca60dc5bf41178d7e081a080c065267e12da02ec14500ba00141da8387014a46b42578005199e0664a60815b233624a405291ad263604046c1822f06c501761c38145022e0294002931b29f2017208bc005022e522c2578004822f029400284cb06b6144408b44cb800a029498d919b2916223c05281fb1b06104c1b144b7896e132c22584571ce5132e73283e5227512de73b915708aa44fa215d48b12fd0d6e00285cd06f200120a2c145070e029421580a7040207ec03c835a896b38c480f842d2059110e73e9143085a44ba215c145070e029400280a7040207ec0a781db00e211dc4464145828a0e1a203c4071ce6396c2398e76880f101c89383e52255101e23c800322ad0d8e76b824c845f029c1998413024e075c1f48409085e201c40491870f5a5f84117414588ee0512126c24d1cca39cc2028e5a849b0934893845522310936001842d2275051619980050c3e0294100819903f6178c2a8832d25aa4b4c56586090ab616fc1b184af1dae045c14f873d0e7e0514829824d1cda451c0019120849b09341808e391c66000473d430188da1184893424d9c9e11b48794145814a029c1998413024e110c0eb411783f63b5c01d40eb873e44aa068cfc12f2600f472a40a788ee0014053812b01d5029e23b80050bce1b2405395cd070e042c18084b5080e47f419986090c064e044e585bf2562119c08b81d70ea60b8c42c829f0855029e05380d081d70014bd1810b1b2a02a424b814501d6029e35080a681d70ccc126963b01d512d61808413022d11de288800488270cdc199806084330864587438f9c4e112c711434b8ece53ba0c6cc65031a2d4a194d4130282052a0c6c40b07ce0632191c13106510b8e24d85ff093e0e3a160c735247d0a2e25a828b202a100c812428b88c610ec807427b842606c2139c4710c3e438a004c3e730de0ee44048009185a0dca0e4c75105c5070e0b0823a80a3038c028803a82470294a9681430a06030c65f411ba31a5fbc3ed40c780b6031c139827a818f016c191971d01e600140638123161e016c08d412387f203cc00294d282370acc35f8323082611dc6de88a52a05031ea21828a80b71f9c079812304f607e408d8367050625bca1e81c903860b0401480c70e7a016a091c17506961774a6488a523ea1b5c3f380f32a262c3c15989630d7e21840919600873f11cc202913e85cb036c039819d01690b4606f8c8a850b0a14168839f22020b92142c025050a0edc145823b2bce03cc3d580db230e5bfc1894285850a009225ad0212022108c81844918576107c8de8622891f1244247842308e642e2259c3c1265d12c673f98f9032512b673c84731cb9127671184051c4109ce139832288eb001c1df40b1855a0abc44880b086d30da40ca442999320efa210c1ef070d0fce022846b0282187412543f18e7a038a1c7d015093a40f208bc4ad082a1b5c08b838f000a179c1f487b70dd2140c4a7438f800a045c2e786d7082a12b42f3833706662f5c1f987b70dce1ba43498503014e1b2496983872f4610a208bc4ad066e0ccc23a8bd716860fc410282b30dae))) (q (ReplayFast.packedGroup 6 0xd542de84e12c9606c205cc11f00b2021c1c383450bd201f400a8209086a07ec0b4814f25c207440c5801b032612c464292a702aa0b7a043c1df0bd2016403e811f07f6005410495f902da006c04383450a2a11c430f8ff1020e10d42fd820102f6327426d80b9044a04842d185a7017a5e7c96b40b9864202e466582e72865077e02c807d07f6077cafc816d08e2187c10b846f2065085e8cf96db0caa48c40bd987883bf047c02c834500fa00541c38083233e5b6c32a821724624b8402781de842f147429a41b79fda079c7ad4059836e0e1c08f807d08ea173c926838d02ce17f4a1d945d008e016442295f92a1e0fec1048201193a02e4c738053011248a41738435075106de957850d0105062e64d8d1c82d301f425381e50a6d059e98d847482bf01ccb8e81b0820f07e407a80728207196c3a740d9a1960e6c8584007812e0704003831b0a3a5f3cc7b92d50b9a23fc26f80530ace083c01484311ad24732003c0972b2e4c6c04f81c1020617a40ee837b19f60a3c39a951f01b2340c149829b2a7213fc3a384e7000e0654921834d09ba0f3435a861f0592055c0af9003202a041c7e2415f88e6034e7fd8fbd075e48e40694157a02640047e18107a7f256a204bc1070722025a083c267083210e41e1958081b30a5c14740cf87ca000c89640bf895a39d205dc461086e0e6c72940b38ece0fdc38d834126ea1d2c14f8370811b4e3c067854c805f187c1264013802629840598a69005e29c40798767011a28dc0b38a252e4229f411c8a7b0696411c664901e8167004c530802f066e29c2017c08d146e17840598a2507ce102446280f30b9602ec534972114fa08e453d80bf1ac6631c6a4816902be00ba05fc01314c2023451b80b3144a02ec534825d148e0f9cb4085cb0f8e1eac19d40bb816628941f3808d146e1024009833514c102ce0098a6107d203cca878387011a28dc6748a69068202cc8c194412a02107c42340b3811a28dc1f480d8802702ec1c380bf14e2023451b80f30026291c08383b91449004e538808d146e105c1f780f30592004c51280b32d7102fe079876708824a5c079838d144a172c0468a37148e228c0fc40bb87de023451b80f3017629c44ac800b14f502ee0468a3701e602ec53e89af144a08e48808a7a8177023451b85e1082e03cc0cf89250e6629a40c28a24811b03cc2f3808d14e202ec1c380bf14c2055c534954914fa51646c48a7a82af02fc53080bb070e023453880f30bce51644d08a7a817f03cc046828914e102ee079808d14e202ec1448a60817703cca3c8a69011a29c4afb8a7d002a28942e583f50bce516405d8a7a811b055c53080f303160e1c05f8d5314d228944e68a47059602320c5c1b7077e055c53080f328f2062a0dbc15714c2552453480bf036d055e0798157070e543c51285cb28f229a410b83bf28b622943d6918d2b1e0cec6e1421782ae06de07f838682af03cc0ab8a25137e519c5348a7b0b8e59cc53e8349158e291a0abc40b02ae0eac5348951069e291a0abc5cb1aa6102c1f388c501e6324c6b18985131219140ad8a7b0e0a63ac1df85dd118e06dc35286710e2102fe0798d53134228944928a7b0b9e29f428e80bf0782111ca1c40bf8b9e085c97380bf30024b72083d50f020d012e025814a8223112c74c40db857e13c497b40d38c86095a003d4f901a64e6c7f68007070e036c08d81ef03d2031c49c8f83080a3e12063cf35080a3cca003c007007e05ec96e4007a9f201642e785e50c0a187c0698acb00a64e6c003811109ce1d9c0ab80ed1b85001ea7c800708ea10a40148c9d00de031a088c4750b9e179410484db058a16f434f852311f9034ea7c811100b2173c2f286052a1e0a3421380d3020e291a146c76701da29c2088d4f90b9e179410483871fda117c1df8d4f0282123c03793372e7663b41e481bb245204420ddc1bb073611cc86241bba14e0f7c8554059aa1e016206dc06f270e0e1c99b823f015a5cec14d98ed02260f0c1e092e10ade0e72063d4f90b9e11d42bb873d28ad016e14681bb00b6212406d83bf01e60054063816d070e08ec3a887ab2306084c3c881b0837747f41468015018e06ec06d830c8377103402d884906e617741468015018e172c06d94c90376229417687ad28de0d6a02dc0db00b6025a1add76d070d016e012801501b6016c079910104750d2e1a580f306b60d840ecc37503b207ea1adc34b01e60d6c1b0d3b50ece63c21add6e30697489407988cf28210cfe24b981f130d0cde1a580f285f714fca0642e985f61964174416787ee03cc00a8a37135e1d9c7bd816714d10a4619f82908387070c082433388aa112c2028e1d1fde4e6c7f3432d9d163ac40f48eae81f70cb407d82a106664e1c1ad83610e7e0a6c19b4361865a0ccc8a8839b225d0d6e87e839b21e50cde2a8873d06c2414a199c32d01f60a849c3855120da0a6c846910322be1cf4829873f0002457207dc33301f60e6c21b91188667451c893840322750cb61968005098e139c0ab432d89ce02a40754139800a04e427a81ca85af00140a540eb85ae0e7c075844b22310b5e8939157084644ea163d22931750ace76580031c0109a6198946a845f43b487c80031c95081e7738edf1de6000477a418da16a430420290d882af42b485e840521a1051609f8e272026) (q (ReplayFast.packedGroup 6 0xc3c02d80e105850026082801f00120054079805d0116026c00f834703560b6c19e840f002a03cc0028019014a0ab413882af055601248e0405d820a007c004801501e6001405280192c0e007c02e83470556470435f88931136461c3f18781046603bc091405d802a03cc00280a50032581c1dc82bc8013041402c801501e6001418f83a50012022a00fc01501e6001402c816d29fa0f841e285cb003e0c7c02e82cc803f005407980050b9653f41e283e102da016400f835306e6017635f82d92625007e00a80f329ce53f41e2841b02da007a024c893230e1fc4119839301de1c7c4db804906fd007e02c801501e60014a2d85dd114a22ac8c687bf23820b0c03382ed003e08ca017c387005e008c00a80f3000a05b400c80a5298232ac6678027055e01340b9929f0ade539c4208100805f008c0b68470804f006400a80f3000a02941564019805e0e1c04b805d00320a5414d802f0d06016400a80f3000a009c1fd819b05a2110490a863b08e2187c03b809c804f02e40428026817301cc02e801501e60b9408287510b261eaa039c05900e502160428096813b1204078409780ba008a042c019052a0054079800508821cfc0424093848619342a9940080bb0234049801501e6146c082801905361fa4051815b00b9024e1c3802f8126025c00c829b0d42224434f801501e6530400a80f301362224238802e812700643418059002a03cc002802301261cfc39e94c1199e1a7c0a7807703b6485420d950b07860f14381809d008e181c433409d803200540798683199e01dc90a80050536069a049c01501e6513c011406780b20b0c16681ab06e5006600a80f300320274150809301721a7c033802307f20c9c00282d10152029422083110b2209a439f83cd315e1b741798285027a04c49b8852126ee151a033c01501e6016400280db00ce0414a8987692b96248c452810712a25d841894107afae041a05cc0b9002a03cc00c8093014a1a8400281130ed232bc238861f070e00941ab90d082271cf400a80f3000a044c3b4841922fd044e00c82a10e7a1cfc00a80f3014a0474082801501e6001448f82cd05aa1afc2268112823b0164035921106ea04741424107802a1da4079800515b606c2078ce151f2e07c47d640e180b24704449918701c2131418740e180b2116c1a740c580b20c4c67a819680330064046c7690171006600c861f002a03cc0028441054a006402c816d05e20984a8986a10e7a052c0a195a709d203c4275838703f6054c0a7857502d2041a00cc01501e60014152801501e600140d9865700b2005407980050d361a841358261244a03843f4816d27b611041c380df0e7a1cfc14281fb011a1b3400c80c502d2121c083c481055238342028e1281c31a8407087690945038635080e1002a03cc002826b020e048427387690969048600a80f301360e1c08280052c960c74136819704f6093a083c6a1002a03cc00284e9027e3fb2070c01501e6001420080df05f2036c01140c9800a052205ec015238e03ca02dcd29030e022a011c02300b60e1c02c83e900e633a405a40b9802a03cc057c0051ff1021e447800d271d01d600a80f30a1e224430f8471244a110a02dc01501e6026c002876904e5016600a81fe80af0054124404b800a0114025400f801e003401f855e803f03bc1f68205067a4a54394945b29662294138837d231a0c648e0840c802b00541c3801f00ae05b4082808704b1007e02b816d08e2187c08f8211038a03a474f401b810611bc097401580ae016400a801f00ea08ec08287512c2e1eac8c1801b03060c44161401b803607740e18f0b00b6107431693cc80eb07e400a823b020a047c02c83bf0ea25da43d5401f802a047c02c83bf047604140cf85df082e1cca00ac05903ba005400f8075090207547ad405982ea01cc02b8059015e106408f80b903f210e41fc82ee817308a417f815e815f015c03ac01f13b9016602b801b03ba016408281c30c1e0a1202cd71d003607741fd8059117224fc110405983f21c7c02c87f30872106c1ee4059a3660eda00fc01f023e0164a1d80c3017a0efc03a80b903f101d60578059010e0e1c05e943b003e00540c281f90662047c1df81d5019201d43b38e1680eb068403a846f1a0d0326198811f2ff502f64d78058817303d471b96a0815f04ac02c408780b2047c11b4059815e0b3a00fc11f002a01f402c801f08ea0e1c04180b9017a07e40518169029e114c00d84b1059e07541bd80f5010d02f600f811f08ea00544ee81d5023e007c23a80e08173047c00f8475070e01f40cc81e5094d021e959872f2e2e01e476283971d99007e02c807d023e0fec00a801f010e02e40ee950b30d6028c0b481cf0612006c27997f48173007c03e811f02ce0e1a043c01f00b201f408f8015010e059c22289dd015f5c740fc408780b2047c1a2808303ba007c02c807d002a277405181690036071c0e780870b6a20c4057847d25ae1cf4064408788e2187c0838ed4803f016408f83fb002a021c1c38083017202f4238861f003e59442d18d6525c2262cc47401f870e01f408f81b702424a9c00f81d0817b02e40ef808700fa03840aa80bd3049055600a898b03f503860b48386817b0e1c2f480591fda06dc0f6801b0b6a3c2c00d80e107f608240a78817043a4aa403b9347123a) (ReplayFast.packedGroup 6 0x27c0d380b2835f083c17e413ba4521262003c0a503a2001c0768012800f187c05280ab03a2001c074813b041e136cbca8339091e139c274848323f60b14a7f978707a60f141ed82410116159c3a381af12d504ee05e80ab012a027c64e8029041a149409d84df0112126a0e8c0ab0136126a0e7c029032a0b1426e41c1815612620d3c0ab012a02f428e81bd03ee10c402992f1041e1a2c0d341238e7e048a0dac577317e1cf42d18166832f0a8c7f282a305360a842a881970e7a1cfc0168fb91fa200047fa419785463fe20c2c0ab014a007c05580bd011a07340b2c2a31fd5048604d874881b303648764103864a285206cd0fb08e643e2068c1210246147405e84d91aca10c4029812502c901468828b42809b08bc026846d05a50136723846121dd00be06d802f01aa073c026803b03ee05cc6b281cc809b035404b861f022600bc2d480db02e6065c328873d0d86061496886af036a0704028804d05e20da406c8c9c80a3025c39e8185036a00bc0fb8173017a035496880db0b4e05b40cb80512866065416b86510d8618bc9db861f08f661ac19296470025014604b873d030a06d401781f702e602f42b8807901aa187c0ee834d03020ff4193801301b6073c2df96db0d26187c16486b708de03447e0822f04aa1f248ff86ed0766632443b402f812e014439f80db0406040c06a802f03990366bca842480a301441b7837480a3080c0fe81b503325b9cacb80d501b6040c05e85bf012e05cc35b81970aa2044c30f983d00a20a6c32893b705421cf436185710c5e12fc23d809f054603bc05b856d19162ff41f081d101b243520e8cfed03a2077e5d2987104550746298852d125a3d1479d80011e49014606d80d50406040c0e6820303fa036c08184c90ade1d1c0289522839f013c91541c58376433a059cd1f0a3a07dc0e2400981660022044c0890011073617180088397117400441c9871a00220e3c3f30011071624980088387125400441bda75200220dbd3ad001106ce4d7800883630c0c00441ab83c60022005c00b0011069e12580088347068c00441a1a53600220cdc38b0011065e565800882cb05940044193846a00220c5c3d70011061e11f8008830b13fc0044183912a00220bdc881001105d6144800882e7156c004416fa9f200220b6c5050011059ea2b800881f303e4004415f847200220aac2310011046608c800881db03b40044153938600220a3cded0011050e55b8008827f1804004413d920a002209cccbb001104d613f800882573514004412391ba0022090d8eb00110476a2c800882274abc004410fabe20022083d43900110416a7680088203514400440f3a9520022078d2ef001103ae96e800881c3223400440df86f2002206dd2d5001103569268008818b1b2400440bd8bc6002205cc5e5001102d62e680088163179c004409d8a1a002204dc7670011025e304800881231814004408d8c060022045c5ff001102162fe800880ef173c004407580ea4084202901080eb10dc1cd900e80e740841ef902480cf10dc225903080cb11848ab405d89f2002202dc37700110166288800880af137c99840518ca219643a340498ade0062017c33f0011009e4c180272e72385a013c1ed03ce3c12012d0011eba155c7fe4023a4524ce200fc46f002500662678064802b639c004c009011a0c4400f40098362023400f801501e6009c08284653086006400480b51342009200cc01501e6023400f8027020a037c73f846500b200240ee8019037a4844a2685a1004616d40398005076e0674a8188ab0f7e15cc3ad91fb27b603bc1c084a4804f01cc00c801f05920054013830b0b15009e03980090ea21eac8c195028047023401380230012005407981cd082e00bc3d5918723065744a818276805f007c013801501e6119408281cd00460064004802f033e0722017c01900121d440624027856e008e00c801f0012016400a80f306a60c4c6c48925174a0c7c01187e9061d008e02c80150032007c00481dd01e6102cc2183888033007c00c801501e6001412f96070046030c06f813d020a098c6714023803e0ff400a80f3000a130a00fc01501e6001412c4009870e002400c801501e6001405282af0046519ca08801e804700540798005014a00641578057257e007e00a80f3000a0064052801f00ae187c0e58471002a03cc2878026803f0054079809b002a1b3c00c80f3000a029415782ad003e094c028850308e21ba443b91f5057a0d940d8401f803e006400a80f3021e008a013c019002a03cc00290db1c8a11e4856401f80120054079838702da11c430f800507f60f2cafc92eb079a007c0b78027002a03cc1c38005028d009e00c801501e611a420380eb012227a409c8920803f005407983fb04fa0f2c73f90d70866035400f8c9d0179007e1fd801501e653f4afc800529a60f2c0b68019002a03cc00280a5004e02c415791fb026a1bfc137400980320054079800500120e1c00f87691ca2015c05282ad055e01d4028401f820a0054079857b02da005407981cd00b2007c0c192ed0585007e2e5801501e605b40e681b111460af2004c02f070e041400c801501e6001405282ad055e09c41298009004605b402c801f07d609dc20683dd1b920ef4a3b401f80b2477416182cd09520dca004c01501e6041402c801f0012)))) (q (q (ReplayFast.packedGroup 6 0x19c036407380e6408a03ac0d3028101962b280e701d501560b783be80731afc10c400d801a12dc1268031a86207ea006ce2b001a000c81f400d806200346f48dbb0caa13b2006c00d006234e401c84df202e024c03284830316015403f8075058e022c3a040659a72024c91284e909ce22444bf80870112029a02acd390126489427484df0316504c76b807f22ae3ad47ab90711dfa45947d9814d03da090c02a835f13b500e601c800d0602448201cc00d006234e401c8065031601fc8a7846101f900e60068031007201960438064814f41c477e9163212245947ab8159234e56c201cc5a5001a00c469c803900cb01948a7403980fe50c404c400d806234e472d8e7719421954233846b016a003444792a309be0352018cd390062396c6508e7307be39b401c8e7b012757fc05c84df0a8100e673983df1cda00046508d390072414c27293411c2a489471984df00ea25fc95d83bf1c0a117c094407589be4d040c58ed7034900e63778e7307be39b46508d39244a38cc03a852900723814044c0b909be4aea03ad2251c6639cc76b8e050a6200e2031c4df00c500c680b803107c60f9469c8ddf228e01d426f818b1dae364a03acddf1a7202e426f897f2576364a018c3e307ca00048a380751122423427484e71dee0e1c912915b08ea41b49ef87d10faa488c018878b0eea338416480e91d6101d61f283e3228e377c69c80bd00ea02d428e84f680eb489483694131d6213a476b8ef72bfe3d4c67080cb22b901b681e843b205d000605c800100b200140628328800301640028089012e05cc00080a702920b5c0ab80bd0e7a15d439781fa80030004098805900da025c0038089000a047c06f82a100ee043408584ef05ee2edc4ae8b690b162c3a000c059012e01b40448075017e055c150873f0aa23b7414d873d1df23b8477d80011dd101b602c8097019e0e1c22f83570176022403a873f0e7a03241508fc1012601b410340c980b2033c1c380bb01920b5c1918250819f016400280a5062a032205dc39b08c238841cd80751d9602941c383570127016404b8131000e022400282a101260bdc3de8be68113073406f4075800a3fb40778059000a052405d8075014a0e1c04481ef00b23ffa044c0591e2501d602c80ef017601d4044849f223d022602c80ef017601d4239903080eb022402c8074817703bc02c80cf01ae01d4044c04102b6029402c80050d024e1c15080bd011205bc34f818f032262ac919820d06865d0c2ba827908f602ec38f873d0e761ac413580fb07a20dc42df812703ae0f8411140d787be0e6c80a40cf814a0e1c067839b03de3c3a067c39b1ff501b602c80050292033c1ef839b014a0e1c036829b1e8607bc878406d814a0e1c036805900820a6c878828b1b7236dc0f4889101723e7c0b780dc819f016406480a500da0e1c14d828b112202e40b780d7019e010406c81e92b26010414580f308e6375c06e8fa881e701046d88f9b01bb15a491986cd016a05e206bc1ef01b1033e79f84731e99032602c80c8817f3bb477784031de102860e284632151024e02c80d28113048c09f40859a62112c693407b817e033c8ac84792251018e0448090809b348469884731a6900ce229925280570ce4247402989d248a48d8402380f213a40114007805200ac18b804d000e126439e81b5091500be2bb873d0931001e015806b005224e4026802f010a0c5ca228007006602b400884532706082c27180890a4e153439f84988067001c014802b127200bc04294450066194439f82a307321b0c68a86ad12ae0222019c02b009a0c5c24c4007805600cc18b8006806700ac026831700660a6c24c4033805e00ac035895b005202b4021861f062e013403d84d7002200cc645873d276e0f04031839d27c501ee1518498809b00bc0458029010a00ac18b873100a605f426f8007014201349a082c704160f541e78d1527c60a5c1ce404d80de4cdc0d6402f8056035418b81cd0052007c0b2802b8052007c30f81fb288e01ec01d86510e7a1cfc9db86c30d4607eca2380a701a601340b6803b017203544428077005e34b44269233070e0644015826119223f0414c8d2f012501ee0fd94470e62014c0458137028a01ec1638201070e05a41a8407b9a4232340018d3080bb0e3c1f28457204500a602c8185005202e40cb80df039a05cc39e857502ad00a604d8731030a065cc5d80df039a1944014810d017500a6398800501be567c9bb80ef0c3e03cc0cb80b900ba62ec0178387028616fc2b780790332035c35b8323029600a4c1e81910e8e0a8464580dd07c201ec5fe84a103bd050e8fe959f028506160cb81850515065e025933e830b4edc0d041798b7a35a40de84db02f100a61fe97012dee00a205dc6c324de3302049d14b2292422433c8092816702f405a8d4e814f029c05d80a70166395c2018e6082af00149c3886b0291034e05a80d481a362241dd804f040502ce053844908da445204ad90704b500b600380ab013e066c23493b503ee0342003c1850166065c0558095013e02f405281dd000e0b240ae81a700a6070426f80a10052083c914856703fa141c1a6825f01a600b40ab84731ece3f1446987c923fe400c1c283ae82af21b40ab40d39ff640547af802d070a034a0e0c1970381069e0c281970156022c24d40b38156) (q (ReplayFast.packedGroup 6 0x12600080132e3a3024b90804a808f105c0248155008d012600080132e3a30240248b4300420e1c02a967300970a1c6224047800200841c3835700a6004c041971d181201245a183ff041214a407c8107008e3114713819d12723d92024c0010a5200841c380130422058c024809d01060d5c713805b1e29012600080b90042105c1c381732bce12143d595f5077d0086000801301da2d0c0108b952c2e5c745eb8c090092057c1df972104263112024c001002600845ca80ed168631948808c2b082e17841fa85cb005606648df93110f72056c8c680490eae1c1425040218002004c0768b430b960fd4bb68c4508220164452918d0eae1c143ac86b90d7a22a43c080b1040a270402591fd18121b5c03080c50e4a140c61586eb0e12008415a80010d2602d4bb680ff002a0efc11685dd0e8e1fb43ff8aa10a2e328c444854680c3000400980ed1686172c1fa8059114a46343ab87050eb201846ed863e8097000400980ed1686172c1fa8059114a46343ab87050eb2018408780970c7e140c02596a30dae0464604405980025db450082f480972294454918d0f021d5c37587050d261d2a001c19f0005010603f95ff0e9500a61058029270900d605a80532545009e1d380ac803b22e400e4005816a48a409c40018002016400291ed01520002002c059000202e4062804b2462001425c80e103420434958400580b2012c05c80c524621954a088005055d006600180350082009c00c8386806b009c01a8387000640340f49046808340340f08f20805b00341c34027843608041c3400380823eac04e8fb100063ed40208fab1a163434239844b07ca3e847d281c71c2d000e0208fab0006131c9cd8fa11f6210147d28027005a4e1a001c0411f56027470b8d0b1a1a3ec400184551f423e9403f8087016a35e2020c503012d009e02c8fb1004e12f40208f0508423e62013cfb11c2e000c1f28fa11f6a50c40138386808f011c15884912ca500fe008803f035500f601e8499054603c201ec387000200cc24c829b05420efc22f8067074201a439e873b225241bc883913d211e458401e89e480d30dec1d08fa31f3a3e547b98f7d0e7600f49858cfd1f5d019e00083bf08be126414d82a1054607547c38001077e117c30a8fb9023642e485490790c9e0eb401e8094805301e40144063816a026202fd1fd17ed016eb369336809f4dd420c8e5105320b0201dc61f035203dc74f4037815600dc281803b00ea140c0dd80a0809350440ec4037815600ec01a802d0092430c86280370896011423590b70c3a05f2024c04f009200d402281c308d2147c912802d0076006415392bd0d19013e0248035008a070c234853b00761d1a024c03b091e139c274802d0076123c0be866711220e8c06783bf0e62013c86984730091013e85590dd1dca437c83d909d21b60e0c122805f060a0a043e886470d4a1c844eb4049a15642bc85a86df000e42b201dc0cf007600b41df403ba7363fb40558551270e00ec852855521661cf40c6403b815610142a89387006a031c08d81dd053612341508fb906b24fcc3e491ff075e0e0c860873d217d00de86190a7218a42642278f36806b07dc00c402b840200660558018804b2d0c4778afc803302940158053003201bc0168475112205f444783a30c52187405c83a10e8e07f4020932105f6009438e80b500c60312012c151001a05c41b6836b12520a9c0818339084a1a1c16f82e880330064012873d014a00d2012c0a5004a00d62bb848a804b006400380b900a602940ee849900ce023c234922508d6347c32f83bf08ea00d42448f59010a2a840fe802506f6049495d943501ca138401b81112e3500ae6ca9385016208f41e0802b00ee0574b284031801a00c2015d385016e02ac00c800d0162577c11e800701fe0efc015803186720a742a7402b8032001c0fe938500d202c4aef823d2eda05fc01591fb2b6e0a42015c55100561cf49c382908057003415392252a9a00ac1d18746803302bc01681fd077e02ac01d83a300620efc00c80ab00760e8c01281fd06f6027c0e481dd0d3e1cec150829b006a3d6443480b9111250d4080803d006e0654be68e9680330efc00c803b8e924e1c0bb4031893246a43a5401981560e8c0fe8aa111121264151818c801b044c04e800d01e20a8c00c400d80320034018849907460482018c0b9003204740a0401981e2003400284750062006400a809d0b4e16a405a803b01c611fc1018201029e013c41d819503b635ac46040198062026c090874b040608049da9341003100c60248031013606c425a4031822613040184049809212ec08940498d020034c5d8200801b57dc02481b100b6026c08980f101a2029c1518201017602f427384e90ade1d1494b829903f260f400681270f4a03d415940bd809203c415181b100b603440a240bb813653dc1e693e702ce168c08984d9034606cc078804900b6080c4948181017a1cec05d84e727a102f604d82e081771cec9e884e90d02030417581ce814f06c4000801280b702f408e4049805a0804101805b0362048476b804880b708040df805b017a02d428e81af0cd5016e2d3805b01a9017602e8e29207a11548124093805a080201cc61f043e00e4741408b883245f2044c187008224e4c82938480e702cc0a0406d9fd20ccc7f6406780e6) (ReplayFast.packedGroup 5 0x14c0468091070e4b1c007806b006602b40e5807300861b4c4fb804d0275003600186d7082a00345a183e9240a250c1ae88070b2e1a4c8c1805131c61d7a006c4150dae172c1fa800d2e8d003e05c8001070e014c04681fb258e01ac0568011008a00a424c82a300d900363d587b10f6a460c3c0889f0ebe1bac3ab871f08a1001600a801301720004006838700460824029800500aa117c016800f015a022400b806f00d6019400c8007018a00f4a1892bb09c25c6a016c023000a004c006838700aa117c0418e26800b0004009800d00a6082408280db006a02cc00284df0e7a0172011c0b90002004c0068039002a054c048808d004600b425e80ad00d600ba011c0b900260054046800d070e020c0a980530412028c0a28e1f00460d4201cc039002a004c000800d070e0154041845f008200fc5d24039817200540468013001a015422c8387007201060098001010608a40cf8e2700663d9201cc00100260154006838708b2146416e8083007200fe0448e268073000c5c680611729004e0008012805313a40144005800a4d92016c00f007d003600680ec804f172c19d40098002009a001c0b9013604040d880b90136051c0068009032259b40ba809b0006003490880188013026c004802d01460a8c22040098136010424c80010172048404d8147001a002402d9341258e00b2004c09b008201ea001c00d070e02e404d80030e6a1d14c02982f001202d40c186390a3a04e402b84e70c3e0f62004c0090136000c39a812105460a6c04540098172003404d81470006013c1134003800602e4000809b028e601407440038136601405c800100720024016809b028e0efc30f8063065a000c09340638002091c0008003077d00e605c8001005a106404d8147001a4ec40bd8175087a0efc132819307f20f1c01c82b9002636240d4400980ce026c04e813d026a01a40db812b0b4e00240068d8b0832026c9c3980500c6583437b86b3256238fa034c0010136003403881d3304610fc033832b195a1a84141896b2c19019e000800d00660022031c32b0506045a004c02d014602e400684530136051c1d8800924650186000801303ba154404e845f0106389c0198f6520024b1c7f6819f075a4cdc1518297053a2e0c03784991ac20622012c025230e47f402540598002004c04181f303ea056c1ab806316a5012e5a1840b2f5e2bf2012c19906ce2bf4012871f2a32024c59c819d070d012600085c703322d0c20583e906ce2c7c7a59067100e1c3c8c18b2d0f220efc024871f29d501261b380ff12ee580c2bb838716720d5c8fd9080808f00040238c6500920efc3f5815f1685))) (q (ReplayFast.packedGroup 4 0x2c1f3827510121eb4ba88c192e3a2e92004c00500ee00ac0cc8009000d002e009807715fa23e458f40098056066405a85bf07ce09d44038809230e1eb441a918d237e5d1c8d78ba5060e056c0b585330a561c142508b83282206e2003c04b07d2462413a400580060014007800716862c7c1f4827523fa201c57e9187004a163c8df8387033200aa003c001000a000c0078007004230241c385cb07ea47f45ca8417008e30ac0b0910131d204541118c65077e1c1438f801c800f02e40008005002a024400383e9002247f413a88071012461c004802b0332002c8df813280171eb4ba3815b03f60c9401b400980260fa413a880d0f3620243d6838701065d4400d80c3001600240008013019a030c099803b02be0422005c01300020fa413a880d0f360e1c00d80cd0186020c004813310c6002c15c4009864a0aec70e817f2e9a0022008c005001e102c1a79899176e20243d6918d2e8e00441c38161004e2fda008c005001e626440487ad2e8e056c0fd918d100e461c205834f176e00ac01b8199053a46fc013894100be2dda007c0b90002004c17f8015003e02440038003001a056c0fd800f00fa00dc0108339053a0fa404f8f4b101220343cd812f025a030c07a80312c2216bc5c1894115f9003e05c8001002a007c006815b03f6) (q (ReplayFast.packedGroup 3 0x47f45fe8a0118120efc36b875f0e3e4b5c00f800c800f0004002840b000e47f400483e704ea201c404918300160e1c07f976d077e516c3c88c008017004c2df83e70f5a08548c68d67016a01dc0ee86d3004e07aa004c001000e47f42058005016a16fc2d485a300ee01445a983e9163e62646b787050e1e01244a186d7100e202c0eb8b2d0bba460c040865d077e1d7c59c80ff0e3e0e1c96b83ab00b1001e002807700120e1c00580070172000420585a300ee48ec57e88072bea067c1df400b80260e1c005840b016a16fc2d485a700ee0f9c6b3827510121eb410a97510da607ac5d2832f237a3142005c013016a) (ReplayFast.packedGroup 1 0x6004c0008007000a02d42d18077004231945a183872202585caf3816318562f5c3d58115008e460c3828b950cba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39183 : (runProg 6 (evenMask 217) (s39183,get4 s39183 0) p39183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h63 h64 h80 h84 h92 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R u1 Z3 1)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4733,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1534 93),(R (R Z5523 u38 38) u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u108 108),(R (R Z6733 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z148,Z3847,(R (R Z7581 u92 92) u108 108),Z148⟩,⟨Z962,Z4884,Z962,Z962⟩,⟨Z1800,(R (R Z5802 u38 38) u102 102),Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4104,(R (R Z7711 u64 64) u92 92),(R u103 Z330 103)⟩,⟨Z1160,Z5067,Z1160,Z1160⟩,⟨(R u103 Z2029 103),Z6272,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2939 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z499,(R (R Z4387 u38 38) u102 102),Z499,Z499⟩,⟨Z1368,Z5237,Z1368,Z1368⟩,⟨Z2246,(R (R Z6452 u24 24) u92 92),Z2246,Z2246⟩,⟨Z3335,(R (R Z7332 u24 24) u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R (R Z7453 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z719 u80 80),Z4757,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),Z5567,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3880,(R (R Z7641 u24 24) u92 92),Z182⟩,⟨(R u84 Z1031 84),Z4930,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1830,Z6012,Z1830,Z1830⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z6943 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z354,Z4163,Z7743,Z354⟩,⟨Z1199,Z5108,Z1199,Z1199⟩,⟨(R u109 Z2116 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 Z3011 63),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z522,Z4450,Z522,Z522⟩,⟨(R Z1410 u92 92),Z5271,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2313 109),(R Z6516 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3412,(R Z7361 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u65 Z63 65)⟩,⟨Z776,Z4801,Z776,Z776⟩,⟨(R (R Z1657 u80 80) u92 92),Z5633,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2525 49),(R (R Z6822 u24 24) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z4006,(R (R Z7659 u24 24) u64 64),Z244⟩,⟨(R u93 Z1082 93),Z4974,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,(R (R Z6112 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u62 Z2752 62),(R Z7067 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z398,Z4226,(R Z7786 u64 64),Z398⟩,⟨(R u93 Z1281 93),Z5138,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,(R (R Z6340 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7250 u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z548,(R (R Z4517 u38 38) u102 102),Z548,Z548⟩,⟨(R u93 Z1484 93),Z5433,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6564,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3467,(R (R Z7403 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,Z7498,(R u1 Z101 1)⟩,⟨(R u84 Z921 84),(R (R Z4829 u38 38) u102 102),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1753,Z5711,Z1753,Z1753⟩,⟨(R u113 Z2557 113),(R Z6849 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z290,Z4071,(R Z7678 u24 24),Z290⟩,⟨Z1132,(R (R Z5012 u38 38) u102 102),Z1132,Z1132⟩,⟨(R u103 Z2006 103),Z6200,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u56 Z2843 56),(R Z7100 u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z471,(R (R Z4335 u38 38) u102 102),(R (R Z7831 u64 64) u108 108),Z471⟩,⟨Z1328,Z5209,Z1328,Z1328⟩,⟨Z2211,Z6384,Z2211,Z2211⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7298 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z568,Z4564,Z568,Z568⟩,⟨Z1500,Z5466,Z1500,Z1500⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6640 u108 108),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3528,(R (R Z7421 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R (R (R Z7441 u16 16) u80 80) u92 92),(R u1 Z15 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4738,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z5533 u38 38) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6764 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z164 u20 20),Z3855,(R Z7605 u108 108),(R Z164 u20 20)⟩,⟨(R u84 Z971 84),Z4909,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1818,Z5968,Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z334,Z4132,(R Z7718 u92 92),Z334⟩,⟨(R Z1170 u24 24),Z5090,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u56 Z2049 56),Z6288,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 Z2953 62),(R (R Z7189 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z503,Z4402,Z503,Z503⟩,⟨Z1376,Z5242,Z1376,Z1376⟩,⟨Z2253,(R (R Z6468 u24 24) u108 108),Z2253,Z2253⟩,⟨Z3352,(R Z7338 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R (R Z7458 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z724,Z4763,Z724,Z724⟩,⟨(R (R Z1627 u16 16) u24 24),Z5593,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2512 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3884,(R (R Z7645 u24 24) u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z1038 84),Z4954,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1834,(R Z6028 u64 64),Z1834,Z1834⟩,⟨(R u49 Z2694 49),(R Z6970 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4194,(R (R Z7753 u64 64) u108 108),(R (R Z374 u16 16) u24 24)⟩,⟨Z1230,Z5116,Z1230,Z1230⟩,⟨Z2136,(R (R Z6316 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u63 Z3018 63),(R Z7220 u108 108),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z530,Z4471,Z530,Z530⟩,⟨Z1416,(R (R Z5280 u38 38) u102 102),Z1416,Z1416⟩,⟨(R u109 Z2317 109),(R Z6526 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3434,Z7371,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R (R Z7475 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4806,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5657,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6830 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z258,(R (R Z4015 u38 38) u102 102),(R Z7663 u24 24),Z258⟩,⟨Z1095,(R (R Z4982 u38 38) u102 102),Z1095,Z1095⟩,⟨(R Z1865 u108 108),Z6148,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z7071 u16 16) u80 80) u92 92),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z404 u80 80),Z4313,(R Z7800 u108 108),(R Z404 u80 80)⟩,⟨(R u93 Z1293 93),Z5143,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u108 108),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7259,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z555,Z4525,Z555,Z555⟩,⟨(R u93 Z1488 93),Z5443,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),Z6580,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3493,(R (R Z7407 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R (R Z7511 u24 24) u64 64),(R u65 Z115 65)⟩,⟨Z926,(R (R Z4840 u38 38) u102 102),Z926,Z926⟩,⟨(R Z1760 u102 102),(R (R Z5720 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2576 49),(R Z6856 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4079,(R (R Z7686 u24 24) u64 64),(R Z297 u102 102)⟩,⟨Z1136,(R (R Z5023 u38 38) u102 102),Z1136,Z1136⟩,⟨(R u103 Z2010 103),Z6224,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7121 u92 92) u108 108),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z477,Z4346,(R Z7845 u64 64),Z477⟩,⟨Z1350,(R (R Z5213 u38 38) u102 102),Z1350,Z1350⟩,⟨Z2230,(R Z6400 u64 64),Z2230,Z2230⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R Z7302 u16 16) u80 80),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z575,(R (R Z4594 u38 38) u102 102),Z575,Z575⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5475 u38 38) u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6656,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3540,(R (R (R Z7425 u16 16) u24 24) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R (R Z7445 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z671,(R (R Z4742 u38 38) u102 102),Z671,Z671⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5542 u38 38) u102 102),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2493 49),Z6771,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z172,Z3868,Z7618,Z172⟩,⟨(R u84 Z1016 84),Z4914,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1822,Z5980,Z1822,Z1822⟩,⟨Z2626,(R (R Z6933 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u103 Z341 103),Z4142,(R (R Z7729 u64 64) u92 92),(R u103 Z341 103)⟩,⟨Z1180,Z5095,Z1180,Z1180⟩,⟨(R u103 Z2065 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2970 u60 60),(R (R Z7193 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z508,Z4430,Z508,Z508⟩,⟨Z1383,Z5253,Z1383,Z1383⟩,⟨(R Z2265 u60 60),(R Z6484 u24 24),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3375,(R Z7344 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3699,(R (R Z7462 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z4772,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5608 u38 38) u102 102),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3938 u38 38) u102 102),(R Z7649 u24 24),(R u1 Z195 1)⟩,⟨Z1042,Z4959,Z1042,Z1042⟩,⟨Z1838,Z6052,Z1838,Z1838⟩,⟨(R u113 Z2719 113),(R Z7017 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z380,Z4206,(R Z7769 u108 108),Z380⟩,⟨(R u84 Z1238 84),Z5121,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2152,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2152,Z2152⟩,⟨(R u124 Z3033 124),(R (R Z7227 u24 24) u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z539,(R (R Z4478 u38 38) u102 102),Z539,Z539⟩,⟨(R (R Z1438 u20 20) u60 60),Z5418,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),Z6540,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3455,(R (R Z7382 u64 64) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R (R Z7480 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4815,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5673 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z6838 u64 64) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4026,(R (R Z7668 u24 24) u108 108),(R Z270 u38 38)⟩,⟨Z1113,(R (R Z4993 u38 38) u102 102),Z1113,Z1113⟩,⟨(R Z1869 u108 108),(R (R Z6174 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4322,(R Z7811 u64 64),(R u65 Z440 65)⟩,⟨Z1310,Z5152,Z1310,Z1310⟩,⟨Z2189,Z6352,Z2189,Z2189⟩,⟨(R u62 Z3176 62),(R Z7272 u108 108),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z559,Z4530,Z559,Z559⟩,⟨(R u93 Z1492 93),Z5448,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z6596,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3500,(R (R (R Z7411 u16 16) u24 24) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,Z7552,(R u65 Z125 65)⟩,⟨Z936,(R (R Z4850 u38 38) u102 102),Z936,Z936⟩,⟨Z1765,(R (R Z5754 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R Z6863 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z302,Z4084,(R Z7691 u92 92),Z302⟩,⟨Z1140,Z5058,Z1140,Z1140⟩,⟨(R u103 Z2016 103),Z6238,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2902 49),(R Z7145 u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z488,Z4370,Z488,Z488⟩,⟨(R Z1355 u92 92),Z5222,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2236 u108 108),Z6416,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3321,Z7307,Z3321,Z3321⟩⟩,⟨⟨Z585,(R (R Z4599 u38 38) u102 102),Z585,Z585⟩,⟨(R u29 Z1508 29),Z5494,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2440,Z6673,Z2440,Z2440⟩,⟨Z3572,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R (R Z7449 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z696,Z4753,Z696,Z696⟩,⟨(R u93 Z1580 93),(R (R Z5552 u38 38) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2502 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3876,(R (R Z7635 u24 24) u92 92),(R u84 Z177 84)⟩,⟨(R u84 Z1022 84),Z4925,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1826,Z5996,Z1826,Z1826⟩,⟨(R u124 Z2662 124),(R (R Z6937 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4154 u38 38) u102 102),Z7736,(R u103 Z345 103)⟩,⟨Z1195,Z5103,Z1195,Z1195⟩,⟨(R u45 Z2084 45),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2987 124),(R (R Z7197 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z512,Z4442,Z512,Z512⟩,⟨Z1406,Z5262,Z1406,Z1406⟩,⟨(R u45 Z2301 45),(R Z6504 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3393,(R (R Z7352 u64 64) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R (R Z7466 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z771 u80 80),Z4777,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z5618 u38 38) u102 102),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2521 113),Z6813,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3990,(R (R Z7653 u24 24) u108 108),(R u65 Z226 65)⟩,⟨Z1065,Z4968,Z1065,Z1065⟩,⟨Z1848,Z6092,Z1848,Z1848⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7035 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z386,Z4212,(R Z7776 u108 108),Z386⟩,⟨(R Z1251 u120 120),(R (R Z5129 u38 38) u102 102),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2159,(R (R Z6330 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u124 Z3079 124),(R (R Z7231 u24 24) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z544,Z4490,Z544,Z544⟩,⟨(R u29 Z1473 29),Z5424,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z6548,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3462,(R (R (R Z7399 u16 16) u24 24) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R Z906 u20 20),Z4821,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1726,Z5688,Z1726,Z1726⟩,⟨(R u113 Z2553 113),Z6842,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z281,Z4051,(R (R (R Z7672 u24 24) u64 64) u108 108),Z281⟩,⟨(R Z1119 u24 24),(R (R Z5003 u38 38) u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6184,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2829 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z455,Z4330,(R (R Z7822 u64 64) u108 108),Z455⟩,⟨Z1321,Z5172,Z1321,Z1321⟩,⟨Z2199,Z6364,Z2199,Z2199⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7293 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z563,Z4536,Z563,Z563⟩,⟨(R u93 Z1496 93),Z5457,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6612,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3517,(R (R Z7415 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R (R Z7571 u24 24) u108 108),(R u65 Z129 65)⟩,⟨(R Z957 u20 20),Z4861,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1789,Z5769,Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R Z6873 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z317,(R (R Z4088 u38 38) u102 102),(R (R Z7705 u92 92) u108 108),Z317⟩,⟨Z1145,Z5062,Z1145,Z1145⟩,⟨(R u103 Z2025 103),(R Z6252 u92 92),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2927 113),(R Z7155 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,Z4382,Z495,Z495⟩,⟨(R Z1359 u92 92),Z5228,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2240 u108 108),Z6432,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3327,(R Z7320 u24 24),Z3327,Z3327⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4603 u38 38) u102 102),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1528 93),Z5515,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6696,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3585,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R (R (R Z7438 u16 16) u80 80) u92 92),(R u1 Z5 1)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4734,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1553,Z5525,Z1553,Z1553⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6749 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z159,Z3850,(R (R Z7587 u64 64) u92 92),Z159⟩,⟨(R u84 Z967 84),Z4906,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1808 103),Z5838,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2605 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z4122,(R (R Z7713 u92 92) u108 108),Z331⟩,⟨Z1161,Z5068,Z1161,Z1161⟩,⟨Z2030,Z6276,Z2030,Z2030⟩,⟨Z2942,(R Z7176 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z500,(R (R Z4388 u38 38) u102 102),Z500,Z500⟩,⟨Z1369,(R (R Z5238 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2247,(R Z6456 u24 24),Z2247,Z2247⟩,⟨Z3337,(R Z7333 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u65 Z30 65)⟩,⟨(R Z720 u80 80),Z4758,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1593 93),Z5572,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3881,(R (R (R Z7642 u24 24) u64 64) u92 92),(R u84 Z183 84)⟩,⟨(R u84 Z1034 84),Z4932,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1831,Z6016,Z1831,Z1831⟩,⟨Z2681,(R (R Z6944 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z357,Z4166,(R Z7747 u64 64),Z357⟩,⟨Z1200,Z5109,Z1200,Z1200⟩,⟨(R u109 Z2121 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 Z3012 63),Z7202,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z524,Z4452,Z524,Z524⟩,⟨(R Z1411 u92 92),Z5272,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2314 109),(R Z6520 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,(R Z7363 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,(R (R (R Z7471 u16 16) u80 80) u108 108),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4802,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5638,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2526 49),(R Z6823 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z4007,(R (R Z7660 u24 24) u108 108),Z247⟩,⟨(R u93 Z1083 93),Z4979,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1857,Z6116,Z1857,Z1857⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7068 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z400 u80 80),Z4227,(R Z7790 u64 64),(R Z400 u80 80)⟩,⟨(R u93 Z1286 93),(R (R Z5139 u38 38) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,(R (R Z6341 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7251,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z550,(R (R Z4518 u38 38) u102 102),Z550,Z550⟩,⟨(R u93 Z1485 93),(R (R Z5434 u38 38) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6568 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3488,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,Z7499,(R u1 Z102 1)⟩,⟨(R u84 Z922 84),Z4831,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1754,Z5712,Z1754,Z1754⟩,⟨(R u113 Z2558 113),Z6850,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z294,Z4074,(R (R Z7681 u24 24) u64 64),Z294⟩,⟨Z1133,Z5014,Z1133,Z1133⟩,⟨(R u103 Z2007 103),Z6204,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u56 Z2846 56),(R Z7106 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z472,(R (R Z4336 u38 38) u102 102),Z7833,Z472⟩,⟨Z1330,Z5210,Z1330,Z1330⟩,⟨Z2212,Z6388,Z2212,Z2212⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7299 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z569,Z4566,Z569,Z569⟩,⟨(R u29 Z1501 29),Z5467,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R Z6644 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3531,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4739,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5535,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6766,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3857,(R Z7611 u64 64),(R Z165 u20 20)⟩,⟨Z979,Z4910,Z979,Z979⟩,⟨Z1819,(R (R Z5969 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z6927,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4134,(R Z7719 u92 92),(R u103 Z335 103)⟩,⟨(R Z1171 u24 24),Z5091,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u56 Z2050 56),(R Z6290 u64 64),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u62 Z2963 62),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z504,Z4422,Z504,Z504⟩,⟨Z1380,Z5247,Z1380,Z1380⟩,⟨Z2255,(R Z6472 u24 24),Z2255,Z2255⟩,⟨Z3357,(R Z7339 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3665,(R (R Z7459 u16 16) u80 80),Z35⟩,⟨(R Z745 u16 16),Z4769,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5599 u38 38) u102 102),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3885,(R Z7646 u24 24),(R u84 Z187 84)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4955,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1835,Z6036,Z1835,Z1835⟩,⟨(R u113 Z2708 113),(R (R Z6975 u24 24) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4198,Z7754,(R (R Z377 u16 16) u24 24)⟩,⟨(R u84 Z1232 84),Z5117,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2146,(R (R Z6318 u16 16) u80 80),Z2146,Z2146⟩,⟨(R Z3023 u60 60),Z7224,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z531,Z4474,Z531,Z531⟩,⟨Z1419,Z5292,Z1419,Z1419⟩,⟨(R u109 Z2318 109),(R Z6528 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3451,(R Z7376 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R (R Z7477 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4808,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5658,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6831 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z259,(R (R Z4016 u38 38) u102 102),(R Z7664 u24 24),Z259⟩,⟨Z1101,Z4984,Z1101,Z1101⟩,⟨(R Z1866 u108 108),Z6152,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7072 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z405 u80 80),Z4314,(R Z7801 u108 108),(R Z405 u80 80)⟩,⟨Z1304,(R (R Z5148 u38 38) u102 102),Z1304,Z1304⟩,⟨(R Z2185 u108 108),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7265 u108 108),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z556,Z4526,Z556,Z556⟩,⟨(R u93 Z1489 93),Z5444,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6584,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3495,(R (R Z7408 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R (R Z7521 u64 64) u92 92),(R u65 Z116 65)⟩,⟨Z927,Z4842,Z927,Z927⟩,⟨(R Z1761 u102 102),Z5732,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2577 49),Z6857,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4080,(R (R Z7687 u24 24) u64 64),(R Z298 u102 102)⟩,⟨Z1137,(R (R Z5024 u38 38) u102 102),Z1137,Z1137⟩,⟨(R u103 Z2012 103),Z6228,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7127 u64 64) u92 92),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z478,Z4349,Z478,Z478⟩,⟨Z1352,Z5215,Z1352,Z1352⟩,⟨Z2231,(R Z6406 u92 92),Z2231,Z2231⟩,⟨Z3317,(R (R Z7304 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z579,(R (R Z4595 u38 38) u102 102),Z579,Z579⟩,⟨(R u29 Z1505 29),(R (R Z5476 u38 38) u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),Z6660,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3542,(R (R (R Z7426 u16 16) u24 24) u80 80),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u65 Z22 65)⟩,⟨(R Z693 u16 16),Z4744,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1567 29),Z5544,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),(R Z6772 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3873,(R Z7631 u64 64),(R u84 Z173 84)⟩,⟨(R u84 Z1018 84),Z4916,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1823,(R Z5984 u24 24),Z1823,Z1823⟩,⟨Z2628,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z342 103),Z4146,Z7733,(R u103 Z342 103)⟩,⟨Z1181,Z5096,Z1181,Z1181⟩,⟨Z2074,(R (R Z6300 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u124 Z2975 124),(R (R Z7194 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z509,Z4431,Z509,Z509⟩,⟨Z1386,Z5258,Z1386,Z1386⟩,⟨(R Z2266 u60 60),(R Z6488 u24 24),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3382,(R Z7345 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R (R Z7463 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z750,Z4773,Z750,Z750⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5610,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),Z6801,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3974,(R Z7650 u24 24),(R u1 Z200 1)⟩,⟨(R u29 Z1044 29),Z4960,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1840,(R Z6060 u92 92),Z1840,Z1840⟩,⟨(R u113 Z2720 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z382,Z4207,Z7770,Z382⟩,⟨(R u84 Z1239 84),Z5122,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2156,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2156,Z2156⟩,⟨(R u124 Z3034 124),(R Z7228 u24 24),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z541,(R (R Z4479 u38 38) u102 102),Z541,Z541⟩,⟨(R (R Z1439 u20 20) u60 60),Z5419,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),(R Z6542 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,Z7383,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R (R Z7481 u16 16) u80 80),Z88⟩,⟨Z883,Z4816,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5674 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6839,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4030,(R (R Z7669 u24 24) u108 108),(R Z272 u38 38)⟩,⟨Z1114,Z4996,Z1114,Z1114⟩,⟨(R Z1870 u108 108),(R (R Z6176 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R Z7076 u16 16) u80 80),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4325,Z7812,(R u65 Z441 65)⟩,⟨Z1311,(R (R Z5158 u38 38) u102 102),Z1311,Z1311⟩,⟨Z2192,(R Z6356 u24 24),Z2192,Z2192⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7273 u108 108),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z560,Z4531,Z560,Z560⟩,⟨(R u93 Z1493 93),Z5449,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6600 u64 64),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3503,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R (R Z7567 u24 24) u92 92),(R u65 Z126 65)⟩,⟨Z953,Z4852,Z953,Z953⟩,⟨(R Z1786 u39 39),(R (R Z5755 u38 38) u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6864 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z305,(R (R Z4085 u38 38) u102 102),(R Z7692 u92 92),Z305⟩,⟨Z1142,Z5059,Z1142,Z1142⟩,⟨(R u103 Z2021 103),Z6240,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2907 49),Z7149,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z489,Z4374,Z489,Z489⟩,⟨(R Z1356 u92 92),Z5223,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2237 u108 108),Z6420,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3323,(R Z7313 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4600 u38 38) u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5509,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2456 u64 64),Z6676,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3575,(R (R (R Z7430 u16 16) u24 24) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R (R Z7450 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z714,Z4754,Z714,Z714⟩,⟨(R u93 Z1581 93),(R (R Z5553 u38 38) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z178,Z3877,(R (R (R Z7636 u24 24) u92 92) u108 108),Z178⟩,⟨(R u84 Z1025 84),Z4926,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1827,Z6000,Z1827,Z1827⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4155 u38 38) u102 102),(R Z7740 u64 64),(R u103 Z346 103)⟩,⟨Z1196,Z5104,Z1196,Z1196⟩,⟨Z2107,(R (R (R Z6306 u16 16) u80 80) u92 92),Z2107,Z2107⟩,⟨(R u124 Z2988 124),(R (R Z7198 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z513,Z4443,Z513,Z513⟩,⟨(R Z1407 u92 92),Z5263,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2302 45),(R (R Z6508 u92 92) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3395,Z7354,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨(R Z772 u80 80),Z4779,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1654 u92 92),(R (R Z5619 u38 38) u102 102),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2522,(R Z6817 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3994,(R Z7654 u24 24),(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),Z4969,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,Z6096,Z1850,Z1850⟩,⟨(R u62 Z2743 62),(R (R Z7038 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z389,Z4215,(R Z7777 u108 108),Z389⟩,⟨Z1254,Z5131,Z1254,Z1254⟩,⟨Z2170,(R (R Z6332 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u124 Z3080 124),(R Z7238 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z545,Z4494,Z545,Z545⟩,⟨(R u29 Z1474 29),Z5425,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6552,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3463,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R Z7486 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z907 u20 20),Z4826,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1735 u38 38),Z5693,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2554 113),Z6843,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z284,Z4062,(R Z7673 u24 24),Z284⟩,⟨(R Z1121 u24 24),Z5005,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6188 u24 24),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2832 103),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z459,Z4332,(R Z7823 u108 108),Z459⟩,⟨Z1322,Z5173,Z1322,Z1322⟩,⟨Z2205,Z6366,Z2205,Z2205⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z564,(R (R Z4555 u38 38) u102 102),Z564,Z564⟩,⟨(R u93 Z1497 93),Z5458,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z6624,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3521,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R Z7572 u24 24),(R u65 Z130 65)⟩,⟨(R Z958 u20 20),(R (R Z4869 u38 38) u102 102),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1791 u39 39),Z5774,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2591 49),Z6875,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4094,(R Z7706 u92 92),(R Z323 u39 39)⟩,⟨Z1146,Z5063,Z1146,Z1146⟩,⟨(R u103 Z2026 103),Z6256,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2928 113),(R Z7156 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z496,Z4384,Z496,Z496⟩,⟨Z1360,Z5229,Z1360,Z1360⟩,⟨Z2241,Z6436,Z2241,Z2241⟩,⟨Z3328,Z7323,Z3328,Z3328⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4604 u38 38) u102 102),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1529 93),Z5516,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6704,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3589,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3613,(R (R (R Z7439 u16 16) u80 80) u92 92),(R u1 Z10 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4736,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1554 29),Z5526,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6759,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z162 u20 20),Z3852,(R Z7596 u64 64),(R Z162 u20 20)⟩,⟨(R u84 Z968 84),Z4907,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1809 103),(R Z5926 u108 108),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2612 113),Z6912,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z332,Z4124,(R (R Z7716 u92 92) u108 108),Z332⟩,⟨Z1167,Z5088,Z1167,Z1167⟩,⟨(R u56 Z2047 56),Z6280,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2946,(R Z7187 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z501,Z4394,Z501,Z501⟩,⟨Z1370,Z5240,Z1370,Z1370⟩,⟨Z2249,(R Z6460 u24 24),Z2249,Z2249⟩,⟨Z3339,(R Z7334 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R (R Z7455 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z721 u80 80),(R (R Z4759 u38 38) u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1604 u127 127),Z5588,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2510 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3882,(R Z7643 u24 24),(R u84 Z184 84)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4952,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1832,Z6020,Z1832,Z1832⟩,⟨(R u49 Z2682 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z360,Z4170,(R Z7748 u108 108),Z360⟩,⟨(R u84 Z1228 84),Z5110,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2122 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z3016 63),Z7205,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z525,Z4469,Z525,Z525⟩,⟨Z1412,(R (R Z5278 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R Z6522 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3427,(R Z7369 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R (R (R Z7472 u16 16) u80 80) u108 108),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4803,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1659,(R (R Z5654 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2527 49),(R Z6824 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z249,(R (R Z4013 u38 38) u102 102),(R Z7661 u24 24),Z249⟩,⟨(R u93 Z1088 93),Z4980,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1860,Z6120,Z1860,Z1860⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7069 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z401 u80 80),Z4230,(R Z7797 u108 108),(R Z401 u80 80)⟩,⟨(R u93 Z1287 93),Z5141,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R (R Z6342 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z7255,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z551,(R (R Z4519 u38 38) u102 102),Z551,Z551⟩,⟨(R u93 Z1486 93),Z5436,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z6572,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3489,(R (R Z7405 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3771,(R Z7500 u64 64),(R u1 Z103 1)⟩,⟨(R u84 Z923 84),Z4833,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1758,(R (R Z5718 u38 38) u102 102),Z1758,Z1758⟩,⟨Z2574,Z6851,Z2574,Z2574⟩⟩,⟨⟨(R Z295 u102 102),Z4075,(R Z7682 u24 24),(R Z295 u102 102)⟩,⟨Z1134,Z5015,Z1134,Z1134⟩,⟨(R u103 Z2008 103),(R Z6208 u108 108),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u56 Z2852 56),(R Z7112 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z475,Z4341,Z7834,Z475⟩,⟨Z1341,Z5211,Z1341,Z1341⟩,⟨Z2215,Z6392,Z2215,Z2215⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z573,Z4568,Z573,Z573⟩,⟨(R u29 Z1502 29),Z5468,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6648 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3536,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u92 92),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4740,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5536,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6769,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3861,(R Z7613 u108 108),(R Z166 u20 20)⟩,⟨Z980,Z4911,Z980,Z980⟩,⟨Z1820,(R (R Z5970 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2616 113),(R Z6931 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4136,(R (R Z7722 u64 64) u92 92),(R u103 Z336 103)⟩,⟨(R Z1172 u24 24),Z5092,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2061 103),(R Z6292 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u62 Z2964 62),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z506,Z4426,Z506,Z506⟩,⟨Z1381,(R (R Z5249 u38 38) u102 102),Z1381,Z1381⟩,⟨Z2257,(R Z6476 u24 24),Z2257,Z2257⟩,⟨Z3359,(R Z7341 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),Z4770,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5601,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z189,Z3886,(R Z7647 u24 24),Z189⟩,⟨(R (R u84 Z1040 84) u92 92),Z4956,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1836,(R (R Z6042 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u113 Z2713 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4202,(R Z7758 u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨(R u84 Z1233 84),(R (R Z5118 u38 38) u102 102),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2150,(R (R Z6320 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u124 Z3028 124),Z7225,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z534,Z4475,Z534,Z534⟩,⟨Z1425,Z5293,Z1425,Z1425⟩,⟨(R u109 Z2319 109),(R (R Z6530 u64 64) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3452,(R Z7378 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4813,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5663 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z6832 u92 92) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z261,Z4021,(R (R Z7666 u24 24) u64 64),Z261⟩,⟨Z1102,Z4986,Z1102,Z1102⟩,⟨Z1867,Z6170,Z1867,Z1867⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7073 u16 16) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4317,(R (R Z7802 u64 64) u108 108),(R u1 Z408 1)⟩,⟨Z1307,Z5150,Z1307,Z1307⟩,⟨(R Z2186 u108 108),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7266,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z557,Z4527,Z557,Z557⟩,⟨(R u93 Z1490 93),(R (R Z5445 u38 38) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z6588,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3496,(R (R Z7409 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R Z7547 u108 108),(R u65 Z117 65)⟩,⟨Z929,Z4844,Z929,Z929⟩,⟨Z1762,Z5733,Z1762,Z1762⟩,⟨(R u49 Z2578 49),Z6858,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z299 u102 102),Z4081,(R Z7689 u92 92),(R Z299 u102 102)⟩,⟨Z1138,Z5037,Z1138,Z1138⟩,⟨(R u103 Z2013 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7130 u108 108),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z483,Z4350,Z483,Z483⟩,⟨Z1353,Z5216,Z1353,Z1353⟩,⟨Z2232,(R Z6408 u92 92),Z2232,Z2232⟩,⟨Z3318,(R (R Z7305 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z580,(R (R Z4596 u38 38) u102 102),Z580,Z580⟩,⟨(R u29 Z1506 29),Z5488,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6664,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3559,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R (R Z7447 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z694 u16 16),Z4745,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5545,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2496 49),Z6774,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3874,(R (R Z7633 u24 24) u92 92),(R u84 Z175 84)⟩,⟨(R u84 Z1019 84),Z4923,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1824,(R Z5988 u92 92),Z1824,Z1824⟩,⟨(R u56 Z2634 56),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z343,Z4148,(R Z7734 u108 108),Z343⟩,⟨Z1183,Z5097,Z1183,Z1183⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z6302 u16 16) u24 24) u80 80),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z2976 124),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z510,(R (R Z4434 u38 38) u102 102),Z510,Z510⟩,⟨Z1400,(R (R Z5259 u38 38) u102 102),Z1400,Z1400⟩,⟨(R Z2268 u60 60),(R Z6496 u92 92),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3385,(R (R Z7346 u92 92) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R (R Z7464 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z767,Z4774,Z767,Z767⟩,⟨Z1641,Z5611,Z1641,Z1641⟩,⟨(R u113 Z2518 113),(R Z6805 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3978,(R (R Z7651 u24 24) u64 64),(R u1 Z207 1)⟩,⟨(R u29 Z1056 29),Z4961,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1845,Z6080,Z1845,Z1845⟩,⟨Z2731,Z7022,Z2731,Z2731⟩⟩,⟨⟨Z383,Z4210,Z7771,Z383⟩,⟨Z1241,Z5127,Z1241,Z1241⟩,⟨Z2157,(R (R Z6326 u16 16) u80 80),Z2157,Z2157⟩,⟨(R u124 Z3035 124),(R Z7229 u24 24),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z542,Z4486,Z542,Z542⟩,⟨(R u29 Z1468 29),Z5421,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),(R Z6544 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3458,(R Z7387 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨(R Z904 u20 20),(R (R Z4817 u38 38) u102 102),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5675 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6840,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z275,Z4032,(R (R Z7670 u24 24) u108 108),Z275⟩,⟨(R Z1117 u24 24),Z4997,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1871,Z6180,Z1871,Z1871⟩,⟨(R u56 Z2794 56),(R (R Z7077 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4326,(R Z7816 u64 64),(R u65 Z446 65)⟩,⟨Z1316,(R (R Z5159 u38 38) u102 102),Z1316,Z1316⟩,⟨Z2197,(R Z6358 u92 92),Z2197,Z2197⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7277 u64 64) u108 108),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z561,Z4532,Z561,Z561⟩,⟨(R u93 Z1494 93),Z5454,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R Z6604 u108 108),Z2382,Z2382⟩,⟨Z3505,(R (R Z7413 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R Z7568 u24 24),(R u65 Z127 65)⟩,⟨Z954,Z4854,Z954,Z954⟩,⟨(R Z1787 u39 39),(R (R Z5756 u38 38) u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2588 49),(R (R Z6868 u64 64) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z308,(R (R Z4086 u38 38) u102 102),(R (R Z7698 u92 92) u108 108),Z308⟩,⟨Z1143,Z5060,Z1143,Z1143⟩,⟨(R u103 Z2022 103),Z6244,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2913 49),Z7150,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z491,Z4377,Z491,Z491⟩,⟨(R Z1357 u92 92),Z5225,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2238 u108 108),(R Z6424 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3324,Z7317,Z3324,Z3324⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4601 u38 38) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5510,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6680,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3581,(R (R (R Z7431 u16 16) u24 24) u80 80),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R (R Z7451 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z715,Z4755,Z715,Z715⟩,⟨(R u93 Z1582 93),(R (R Z5554 u38 38) u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3878,(R (R Z7637 u24 24) u92 92),(R u84 Z179 84)⟩,⟨(R u84 Z1027 84),Z4927,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1828,(R Z6004 u108 108),Z1828,Z1828⟩,⟨(R u124 Z2668 124),(R (R Z6940 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z347,(R (R Z4156 u38 38) u102 102),(R Z7741 u108 108),Z347⟩,⟨Z1197,Z5105,Z1197,Z1197⟩,⟨(R u109 Z2110 109),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2997 u126 126),(R (R Z7199 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z518,Z4446,Z518,Z518⟩,⟨(R Z1408 u92 92),(R (R Z5268 u38 38) u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2305 45),(R Z6512 u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3397,(R Z7355 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u1 Z45 1)⟩,⟨(R Z773 u80 80),Z4799,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z5620 u38 38) u102 102),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2523 49),(R Z6819 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3998,(R Z7655 u24 24),(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),(R (R Z4970 u38 38) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,Z6104,Z1851,Z1851⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7053 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z392,(R (R Z4219 u38 38) u102 102),(R (R Z7781 u64 64) u108 108),Z392⟩,⟨(R u29 Z1255 29),Z5132,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2171,(R (R Z6336 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u124 Z3083 124),Z7248,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z546,Z4514,Z546,Z546⟩,⟨(R u29 Z1477 29),Z5426,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),Z6556,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3464,(R (R Z7401 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z908,Z4827,Z908,Z908⟩,⟨Z1736,(R (R Z5708 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u113 Z2555 113),(R Z6847 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,Z4066,(R Z7674 u24 24),Z285⟩,⟨Z1122,Z5006,Z1122,Z1122⟩,⟨(R u109 Z1917 109),(R Z6190 u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7088 u108 108),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z465,(R (R Z4333 u38 38) u102 102),(R Z7824 u108 108),Z465⟩,⟨Z1323,Z5178,Z1323,Z1323⟩,⟨Z2209,Z6368,Z2209,Z2209⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7296 u16 16) u80 80) u92 92),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z565,(R (R Z4556 u38 38) u102 102),Z565,Z565⟩,⟨(R u93 Z1498 93),Z5459,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6632 u108 108),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3524,(R (R Z7418 u16 16) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3842,(R Z7576 u24 24),Z141⟩,⟨(R Z959 u20 20),(R (R Z4870 u38 38) u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1796 103),(R (R Z5796 u38 38) u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2602 113),(R Z6877 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z4095,(R Z7707 u92 92),Z328⟩,⟨Z1147,(R (R Z5064 u38 38) u102 102),Z1147,Z1147⟩,⟨(R u103 Z2027 103),Z6260,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2933 113),Z7158,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z497,(R (R Z4385 u38 38) u102 102),Z497,Z497⟩,⟨Z1362,Z5230,Z1362,Z1362⟩,⟨Z2243,Z6440,Z2243,Z2243⟩,⟨Z3331,(R Z7325 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4651,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1531 93),Z5521,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2469,(R Z6708 u64 64),Z2469,Z2469⟩,⟨Z3591,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3614,(R (R (R Z7440 u16 16) u80 80) u92 92),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4737,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),Z5527,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2485 u80 80),(R Z6763 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z163,Z3854,(R Z7604 u64 64),Z163⟩,⟨(R u84 Z970 84),Z4908,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1815,Z5960,Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R Z6916 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4130,(R (R (R Z7717 u64 64) u92 92) u108 108),(R u103 Z333 103)⟩,⟨(R Z1169 u24 24),Z5089,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2048,Z6284,Z2048,Z2048⟩,⟨(R u62 Z2952 62),(R (R Z7188 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z502,Z4398,Z502,Z502⟩,⟨Z1375,Z5241,Z1375,Z1375⟩,⟨Z2251,(R Z6464 u24 24),Z2251,Z2251⟩,⟨Z3351,(R (R Z7336 u24 24) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3652,(R (R Z7456 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z722,Z4761,Z722,Z722⟩,⟨Z1606,(R (R Z5589 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z185,Z3883,(R Z7644 u24 24),Z185⟩,⟨(R (R u84 Z1037 84) u92 92),Z4953,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1833,Z6024,Z1833,Z1833⟩,⟨(R u49 Z2688 49),(R Z6958 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z366,Z4172,(R Z7749 u108 108),Z366⟩,⟨Z1229,Z5115,Z1229,Z1229⟩,⟨Z2133,(R (R Z6314 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u63 Z3017 63),Z7217,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z529,Z4470,Z529,Z529⟩,⟨Z1414,(R (R Z5279 u38 38) u102 102),Z1414,Z1414⟩,⟨(R u109 Z2316 109),(R Z6524 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3430,(R Z7370 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3730,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4804 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5656,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6829 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z255,(R (R Z4014 u38 38) u102 102),(R Z7662 u24 24),Z255⟩,⟨Z1091,Z4981,Z1091,Z1091⟩,⟨Z1863,(R Z6144 u108 108),Z1863,Z1863⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R (R Z7070 u16 16) u24 24) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z402,Z4234,(R Z7798 u108 108),Z402⟩,⟨(R u93 Z1292 93),Z5142,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),(R (R Z6344 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7258 u108 108),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z554,(R (R Z4520 u38 38) u102 102),Z554,Z554⟩,⟨(R u93 Z1487 93),Z5438,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6576 u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3491,(R (R Z7406 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R (R Z7505 u24 24) u108 108),(R u1 Z104 1)⟩,⟨(R u84 Z924 84),Z4838,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1759 u102 102),(R (R Z5719 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2575,(R Z6855 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z296 u102 102),Z4078,(R (R Z7684 u24 24) u64 64),(R Z296 u102 102)⟩,⟨Z1135,(R (R Z5022 u38 38) u102 102),Z1135,Z1135⟩,⟨(R u103 Z2009 103),Z6220,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7120 u92 92),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z476,Z4345,Z7843,Z476⟩,⟨Z1343,Z5212,Z1343,Z1343⟩,⟨Z2229,Z6396,Z2229,Z2229⟩,⟨(R u124 Z3309 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z574,Z4569,Z574,Z574⟩,⟨(R u29 Z1503 29),(R (R Z5474 u38 38) u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2412 109),(R (R Z6652 u64 64) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3538,(R (R (R Z7424 u16 16) u24 24) u80 80),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R (R Z7444 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4741,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z5537,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),Z6770,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3866,(R (R Z7617 u64 64) u108 108),(R Z167 u20 20)⟩,⟨Z988,(R (R Z4912 u38 38) u102 102),Z988,Z988⟩,⟨Z1821,Z5976,Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z340,Z4138,(R Z7723 u92 92),Z340⟩,⟨(R Z1173 u24 24),(R (R Z5093 u38 38) u102 102),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2063 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u62 Z2965 62),(R (R Z7192 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z507,Z4428,Z507,Z507⟩,⟨Z1382,Z5251,Z1382,Z1382⟩,⟨Z2260,(R Z6480 u24 24),Z2260,Z2260⟩,⟨Z3372,(R (R Z7342 u24 24) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),Z4771,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5603,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3919,(R Z7648 u24 24),Z194⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R Z4957 u38 38) u102 102),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1837,(R (R Z6044 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R Z6987 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4203,(R Z7762 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨Z1235,Z5120,Z1235,Z1235⟩,⟨Z2151,(R (R (R Z6321 u16 16) u80 80) u108 108),Z2151,Z2151⟩,⟨(R u124 Z3029 124),(R Z7226 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z536,Z4476,Z536,Z536⟩,⟨(R (R Z1437 u20 20) u60 60),Z5298,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2320 109),Z6536,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3454,(R Z7380 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R (R Z7479 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4814,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5665,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6834 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z264,Z4022,(R (R Z7667 u24 24) u108 108),Z264⟩,⟨Z1105,Z4991,Z1105,Z1105⟩,⟨(R Z1868 u108 108),Z6172,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2787,(R (R Z7074 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4318,Z7803,(R u65 Z434 65)⟩,⟨Z1309,Z5151,Z1309,Z1309⟩,⟨(R Z2188 u108 108),Z6350,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7271 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z558,Z4528,Z558,Z558⟩,⟨(R u93 Z1491 93),Z5447,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z6592,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3498,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3797,(R (R Z7551 u64 64) u108 108),(R u65 Z118 65)⟩,⟨Z934,Z4849,Z934,Z934⟩,⟨(R Z1763 u102 102),Z5738,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2579 49),(R Z6862 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z4083,(R (R Z7690 u92 92) u108 108),Z300⟩,⟨Z1139,Z5042,Z1139,Z1139⟩,⟨(R u103 Z2015 103),(R (R Z6236 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2895 49),(R Z7138 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z486,Z4351,Z486,Z486⟩,⟨(R Z1354 u92 92),Z5217,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2235,Z6412,Z2235,Z2235⟩,⟨Z3320,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z581,(R (R Z4597 u38 38) u102 102),Z581,Z581⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5489,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2435,Z6668,Z2435,Z2435⟩,⟨Z3566,(R (R (R Z7428 u16 16) u24 24) u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R (R Z7448 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z695 u16 16),Z4751,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5546,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2497 49),(R Z6778 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z176,Z3875,(R (R Z7634 u24 24) u92 92),Z176⟩,⟨(R u84 Z1021 84),Z4924,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1825,Z5992,Z1825,Z1825⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6936 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z4152,Z7735,(R u103 Z344 103)⟩,⟨Z1193,Z5102,Z1193,Z1193⟩,⟨Z2083,(R (R (R Z6304 u16 16) u24 24) u80 80),Z2083,Z2083⟩,⟨(R u124 Z2986 124),(R (R Z7196 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z511,(R (R Z4435 u38 38) u102 102),Z511,Z511⟩,⟨Z1402,Z5261,Z1402,Z1402⟩,⟨(R u45 Z2297 45),(R Z6500 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3392,(R Z7348 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R (R Z7465 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z769,(R (R Z4775 u38 38) u102 102),Z769,Z769⟩,⟨Z1647,Z5612,Z1647,Z1647⟩,⟨(R u113 Z2519 113),Z6809,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3989,(R Z7652 u24 24),(R u65 Z221 65)⟩,⟨(R u29 Z1057 29),Z4966,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1847,Z6084,Z1847,Z1847⟩,⟨Z2734,(R Z7030 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z385,Z4211,(R Z7775 u64 64),Z385⟩,⟨(R u84 Z1244 84),Z5128,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2158,(R (R Z6328 u16 16) u80 80),Z2158,Z2158⟩,⟨(R Z3051 u127 127),(R Z7230 u24 24),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z543,Z4487,Z543,Z543⟩,⟨(R u29 Z1470 29),(R (R Z5422 u38 38) u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6546,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,(R (R Z7398 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R (R Z7484 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z905 u20 20),Z4819,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1712,Z5687,Z1712,Z1712⟩,⟨(R u113 Z2552 113),(R Z6841 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z276,Z4050,(R (R Z7671 u24 24) u108 108),Z276⟩,⟨(R Z1118 u24 24),Z5002,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6182,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7078 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4327,(R Z7818 u108 108),(R u65 Z447 65)⟩,⟨Z1317,(R (R Z5160 u38 38) u102 102),Z1317,Z1317⟩,⟨Z2198,(R Z6360 u92 92),Z2198,Z2198⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7278,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z562,Z4534,Z562,Z562⟩,⟨(R u93 Z1495 93),(R (R Z5455 u38 38) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z6608,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3506,(R (R Z7414 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R Z7569 u24 24),(R u65 Z128 65)⟩,⟨Z955,(R (R Z4859 u38 38) u102 102),Z955,Z955⟩,⟨(R Z1788 u39 39),Z5768,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2589 49),Z6869,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z314,(R (R Z4087 u38 38) u102 102),(R (R Z7704 u64 64) u92 92),Z314⟩,⟨Z1144,Z5061,Z1144,Z1144⟩,⟨(R u103 Z2024 103),(R Z6250 u92 92),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2921 113),(R Z7153 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z492,Z4378,Z492,Z492⟩,⟨Z1358,(R (R Z5226 u38 38) u102 102),Z1358,Z1358⟩,⟨(R Z2239 u108 108),Z6428,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3325,Z7318,Z3325,Z3325⟩⟩,⟨⟨Z593,(R (R Z4602 u38 38) u102 102),Z593,Z593⟩,⟨(R u93 Z1527 93),(R (R Z5512 u38 38) u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6692,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3582,(R (R (R Z7432 u16 16) u24 24) u80 80),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R Z718 u80 80),Z4756,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),Z5566,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3879,(R (R Z7638 u24 24) u92 92),(R u84 Z181 84)⟩,⟨(R u84 Z1028 84),(R (R Z4928 u38 38) u102 102),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1829,Z6008,Z1829,Z1829⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6941 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z353,Z4162,Z7742,Z353⟩,⟨Z1198,(R (R Z5106 u38 38) u102 102),Z1198,Z1198⟩,⟨(R u109 Z2115 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,(R (R Z7200 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z519,Z4449,Z519,Z519⟩,⟨(R Z1409 u92 92),Z5270,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6513 u92 92),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3399,Z7356,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u65 Z62 65)⟩,⟨(R Z774 u80 80),Z4800,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1656 u80 80),Z5632,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2524 49),(R Z6820 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4002,(R Z7658 u24 24),(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),Z4972,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,(R (R Z6110 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7056 u24 24),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z395,(R (R Z4220 u38 38) u102 102),Z7782,Z395⟩,⟨Z1278,Z5133,Z1278,Z1278⟩,⟨Z2172,(R (R Z6338 u16 16) u80 80),Z2172,Z2172⟩,⟨(R u124 Z3089 124),Z7249,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z547,Z4515,Z547,Z547⟩,⟨(R (R u29 Z1483 29) u61 61),Z5432,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2329,Z6560,Z2329,Z2329⟩,⟨Z3465,(R (R Z7402 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨(R u84 Z920 84),Z4828,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1752,Z5710,Z1752,Z1752⟩,⟨(R u113 Z2556 113),Z6848,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z287,Z4070,(R Z7676 u24 24),Z287⟩,⟨Z1124,Z5007,Z1124,Z1124⟩,⟨(R u103 Z2004 103),(R Z6192 u92 92),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u56 Z2841 56),Z7099,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z466,(R (R Z4334 u38 38) u102 102),(R (R Z7826 u64 64) u108 108),Z466⟩,⟨Z1327,Z5208,Z1327,Z1327⟩,⟨Z2210,(R Z6376 u108 108),Z2210,Z2210⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7297 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z567,Z4563,Z567,Z567⟩,⟨(R u93 Z1499 93),(R (R Z5464 u38 38) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),(R Z6636 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3527,(R (R Z7419 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z146,Z3843,(R (R Z7577 u24 24) u64 64),Z146⟩,⟨(R Z960 u20 20),(R (R Z4871 u38 38) u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1798 103),(R (R Z5797 u38 38) u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2603 113),(R Z6882 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z329,Z4099,(R Z7708 u92 92),Z329⟩,⟨Z1148,Z5066,Z1148,Z1148⟩,⟨(R u103 Z2028 103),(R Z6268 u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2934 113),(R Z7169 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z498,(R (R Z4386 u38 38) u102 102),Z498,Z498⟩,⟨Z1363,Z5236,Z1363,Z1363⟩,⟨Z2244,Z6444,Z2244,Z2244⟩,⟨Z3333,(R Z7331 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4656,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1532 93),Z5522,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2475,(R (R Z6716 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3594,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39183 ok39183)
