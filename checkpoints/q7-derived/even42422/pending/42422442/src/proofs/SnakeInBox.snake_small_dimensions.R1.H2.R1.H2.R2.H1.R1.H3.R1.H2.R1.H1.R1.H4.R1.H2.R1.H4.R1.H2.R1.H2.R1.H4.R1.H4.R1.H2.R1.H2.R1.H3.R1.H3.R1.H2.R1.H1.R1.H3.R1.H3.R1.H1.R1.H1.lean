import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s28203 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 89620801110044) (lf 90117) (lf 90117)) (node (lf 1062952877763674276) (lf 1117024657037197340) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62127843434573) (lf 747672307484549128) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 1071934784022446094) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7453250302387237781643) (lf 12214362166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 7822230229749414133804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769429) (lf 16845832248) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 127554355527716) (lf 2039929) (lf 2039929))) (node (node (lf 2080563219) (lf 116553869918224) (lf 2080563219) (lf 2080563219)) (node (lf 2056347) (lf 105565196386356) (lf 2056347) (lf 2056347)) (node (lf 827459) (lf 8559964864919107715080) (lf 827459) (lf 827459)) (lf 3375377)) (node (node (lf 319523) (lf 16912449552) (lf 319523) (lf 319523)) (node (lf 15503909063) (lf 7896161338824648720460) (lf 15503909063) (lf 15503909063)) (node (lf 16712016101) (lf 738667310608580620) (lf 16712016101) (lf 16712016101)) (lf 3211601))) (node (node (node (lf 7158066364012550996100) (lf 138549404860444) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131404458745999) (lf 8855220868584682405918) (lf 131404458745999) (lf 131404458745999)) (node (lf 16175079633) (lf 16845471756) (lf 16175079633) (lf 16175079633)) (node (lf 2007157) (lf 9932832788) (lf 2007157) (lf 2007157))) (node (node (lf 43431850270727) (lf 13691543628) (lf 43431850270727) (lf 43431850270727)) (node (lf 9076653869361651826838) (lf 1080958476085739564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 16846323828) (lf 1810587) (lf 1810587)) (node (lf 136905775554793) (lf 127554489745446) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 963870386419851410) (lf 1080958476085461008) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058221) (lf 9298167918430513791028) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 101164197019656) (lf 1990819) (lf 1990819)) (lf 3522845)) (node (node (lf 1026919682161262724) (lf 864786790262095900) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1044949476048404616) (lf 1117009263874179150) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 68726792429613) (lf 8560117989505461846028) (lf 68726792429613) (lf 68726792429613)) (lf 3408225))) (node (node (node (lf 11074183301) (lf 878300894926897196) (lf 11074183301) (lf 11074183301)) (node (lf 8929043885775664726162) (lf 9297978755151535980574) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 10403086356) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028053) (lf 9003083046053221351444) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 783713206178758790) (lf 1135023662652096579) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 991289) (lf 136350985551916) (lf 991289) (lf 991289)) (node (lf 6241820749) (lf 5239505895649074839560) (lf 6241820749) (lf 6241820749)) (node (lf 114852565098911132447113276) (lf 135253218738246) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1261056277933637652) (lf 954863182198259728) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1581121) (lf 8855401025763917086774) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 1071931485487562760) (lf 16443547845) (lf 16443547845)) (lf 3391797)) (node (node (lf 3825524745) (lf 1008906378532012060) (lf 3825524745) (lf 3825524745)) (node (lf 100344237589254090412032012) (lf 9150548947436481200212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 5534689832924518449166) (lf 130307497500845) (lf 130307497500845)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 864790095440904244) (lf 11208351879) (lf 11208351879)) (node (lf 103916265447573) (lf 9150539910550412492830) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 1044920335768289302) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440148023) (lf 882787996242837526) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14161207443) (lf 16107044931) (lf 14161207443) (lf 14161207443)) (node (lf 417835) (lf 117659421818926) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 5534689829625983565832) (lf 6510338079) (lf 6510338079)) (node (lf 1729450434685173856) (lf 1107986671322464312) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 10551816850382935736334) (lf 117653516173328) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11953940561512599404548) (lf 9150539929242110165056) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257831) (lf 8781316788803793485836) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 15772000427) (lf 131948912164892) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 9150666042126304673878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131957436268718) (lf 8560036925811680657422) (lf 131957436268718) (lf 131957436268718)) (lf 107213926793232)))) (node (node (node (node (lf 1138821) (lf 98966985670684) (lf 1138821) (lf 1138821)) (node (lf 1062952877763625100) (lf 16643981340) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843434513) (lf 1130512367248523272) (lf 62127843434513) (lf 62127843434513)) (node (lf 1085498367919587536) (lf 82473304375316) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 42333143965709) (lf 12886237248) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015777091751) (lf 8264961094718503436332) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900407449987498068) (lf 16845946950) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8121147497) (lf 135250937036836) (lf 8121147497) (lf 8121147497))) (node (node (lf 3691175943) (lf 138546786828304) (lf 3691175943) (lf 3691175943)) (node (lf 4362575917) (lf 112162266251316) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 9076473698983914684424) (lf 1925349) (lf 1925349)) (lf 3490065)) (node (node (lf 1466531) (lf 819741997224149020) (lf 1466531) (lf 1466531)) (node (lf 14027382981) (lf 116561923440716) (lf 14027382981) (lf 14027382981)) (node (lf 16040960235) (lf 91268860657676) (lf 16040960235) (lf 16040960235)) (lf 3539285))) (node (node (node (lf 1409392645) (lf 548892) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260750) (lf 810734799580200990) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933395) (lf 76974069055500) (lf 5704933395) (lf 5704933395)) (node (lf 66528305913909) (lf 828743701202665492) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 43433863667727) (lf 117653516173379) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655861) (lf 9150539918246993887276) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 138001058037816) (lf 1826971) (lf 1826971)) (node (lf 136905708437736) (lf 8560118003799113007142) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1543675913) (lf 810743593928343568) (lf 1543675913) (lf 1543675913)) (node (lf 4362592311) (lf 136351522422836) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 127552476479496) (lf 7047258181) (lf 7047258181)) (lf 3473695)) (node (node (lf 6912663591) (lf 1135002771930857500) (lf 6912663591) (lf 6912663591)) (node (lf 5302231115) (lf 1117010363385823310) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873069) (lf 891789697939456012) (lf 132507057873069) (lf 132507057873069)) (lf 3539297))) (node (node (node (lf 1105927) (lf 954870334929666092) (lf 1105927) (lf 1105927)) (node (lf 64325255864357) (lf 918821190637289502) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 1130504671472320532) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641074869) (lf 8781388851895389683734) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 44531361882121) (lf 14228676692) (lf 44531361882121) (lf 44531361882121)) (node (lf 136902151184565) (lf 8264961095818015064110) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241755165) (lf 6789032397843495747592) (lf 6241755165) (lf 6241755165)) (node (lf 1139548160517701820) (lf 130855843250256) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 253979) (lf 105558351282192) (lf 253979) (lf 253979)) (node (lf 106115624304824) (lf 9298167919530025418806) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 639588118806249484) (lf 7449944167) (lf 7449944167)) (lf 3359031)) (node (node (lf 7046897701) (lf 954868679756480540) (lf 7046897701) (lf 7046897701)) (node (lf 100344827939109294114897932) (lf 9150593983432754987092) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855504637150434525356) (lf 8781316789903305113614) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3219847))) (node (node (node (lf 13356032135) (lf 963869287243235380) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025301) (lf 9150548917749667250206) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 11007123492) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775538359) (lf 9076734915458884042774) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3557007381) (lf 16643981379) (lf 3557007381) (lf 3557007381)) (node (lf 1548459) (lf 9298239972726016966702) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 6789068426640514777096) (lf 15101321431) (lf 15101321431)) (node (lf 3219847) (lf 1062957271447437380) (lf 3219847) (lf 3219847))) (node (node (lf 10671546511) (lf 638992) (lf 10671546511) (lf 10671546511)) (node (lf 15369609413) (lf 9298122889031309770816) (lf 15369609413) (lf 15369609413)) (node (lf 16577781959) (lf 82472767504396) (lf 16577781959) (lf 16577781959)) (lf 3211591)) (node (node (lf 1417261) (lf 963886874261880860) (lf 1417261) (lf 1417261)) (node (lf 61028331806795) (lf 9150666047623862812768) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129856946281) (lf 9530179598) (lf 62129856946281) (lf 62129856946281)) (lf 5235040272)))) (node (node (node (node (lf 1138823) (lf 112155286855708) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 8855211861385427648542) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192721) (lf 1071941932593037320) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 9002749779680795328532) (lf 1990771) (lf 1990771))) (node (node (lf 112711552835717) (lf 954875282128011340) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669479) (lf 105564659515436) (lf 135802102669479) (lf 135802102669479)) (node (lf 778323) (lf 2056280) (lf 778323) (lf 778323)) (node (lf 8121131097) (lf 882795692824231972) (lf 8121131097) (lf 8121131097))) (node (node (lf 118208171532435) (lf 819741997224149008) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 12080234548) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 738665111585325064) (lf 1925351) (lf 1925351)) (lf 3424537)) (node (node (lf 3557072901) (lf 10603446300) (lf 3557072901) (lf 3557072901)) (node (lf 14027382921) (lf 9150593979034708475980) (lf 14027382921) (lf 14027382921)) (node (lf 16040943787) (lf 114358605185036) (lf 16040943787) (lf 16040943787)) (lf 3211609))) (node (node (node (lf 4630814725) (lf 819744752982736926) (lf 4630814725) (lf 4630814725)) (node (lf 3691421747) (lf 9297969747952281223198) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 698139315632504846) (lf 14430134419) (lf 14430134419)) (node (lf 112434528969722038816768052) (lf 7674728321559367811092) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 81605370723245044590043142) (lf 138546787237955) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8120639543) (lf 8855446056262632734764) (lf 8120639543) (lf 8120639543)) (node (lf 2056395) (lf 1130533262130511942) (lf 2056395) (lf 2056395)) (node (lf 136905708339384) (lf 127555697705016) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5972877321) (lf 918833285130780688) (lf 5972877321) (lf 5972877321)) (node (lf 4228309023) (lf 8265060179407863906358) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 135249057988616) (lf 6778560549) (lf 6778560549)) (lf 3424553)) (node (node (lf 819750800901554310) (lf 954862082686615580) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 15033172046) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 936825694213242892) (lf 139104396091621) (lf 139104396091621)) (lf 3178857))) (node (node (node (lf 4764852231) (lf 1116999921515298860) (lf 4764852231) (lf 4764852231)) (node (lf 93091568025198314593337364) (lf 9298077834343338311710) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 1044920335634071572) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134705544077493) (lf 114359276273686) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1225023080250851336) (lf 14362001475) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 136352328261812) (lf 954858784151945262) (lf 136352328261812) (lf 136352328261812)) (node (lf 16980386013) (lf 5534662808028219293704) (lf 16980386013) (lf 16980386013)) (node (lf 8389599297) (lf 129757942218856) (lf 8389599297) (lf 8389599297))) (node (node (lf 1269899) (lf 12885426192) (lf 1269899) (lf 1269899)) (node (lf 680003) (lf 138550679928886) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 81373255860236) (lf 7986864231) (lf 7986864231)) (lf 3506491)) (node (node (lf 1333122668064718856) (lf 112155421147164) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 130306155323589) (lf 9298239993616737894484) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 7305586271203111387150) (lf 1957999) (lf 1957999)) (lf 3473789))) (node (node (node (lf 9195012228) (lf 12080930868) (lf 9195012228) (lf 9195012228)) (node (lf 9002857885867424759972) (lf 9298239963929923944478) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108003719927611542) (lf 16845684774) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805995245751) (lf 7231871364596804927524) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117110136283283) (lf 16913031292) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 138550143057966) (lf 1564843) (lf 1564843)) (node (lf 6510338137) (lf 9002677715489687502856) (lf 6510338137) (lf 6510338137)) (node (lf 3482023) (lf 1062963868517204048) (lf 3482023) (lf 3482023))) (node (node (lf 15101075615) (lf 14362001424) (lf 15101075615) (lf 15101075615)) (node (lf 117111747289221) (lf 9298239982621621616704) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 8559964867118130970636) (lf 1908841) (lf 1908841)) (lf 3391821)) (node (node (lf 11068532865973856059404) (lf 1135023662652096540) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 52232238784527) (lf 138553498501216) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129856913489) (lf 7674674275065304383502) (lf 62129856913489) (lf 62129856913489)) (lf 131948912074768)))) (node (node (node (node (lf 1204363) (lf 117658683621404) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 7527055295275178770462) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078755344) (lf 698139315498287116) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16443662515) (lf 9076545763175022510100) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828891447050372) (lf 1080976073842098252) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010591510958326464662) (lf 8265060173910305767468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 16846258284) (lf 1827037) (lf 1827037)) (node (lf 8121032793) (lf 101166210285606) (lf 8121032793) (lf 8121032793))) (node (node (lf 118209782210711) (lf 10603446288) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 9298113875234985246772) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 6789149491433807593480) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 125905692565637) (lf 1080958476085461020) (lf 125905692565637) (lf 125905692565637)) (node (lf 15637979273) (lf 9298276018015710412876) (lf 15637979273) (lf 15637979273)) (node (lf 68726792478765) (lf 134149814779916) (lf 68726792478765) (lf 68726792478765)) (lf 3473755))) (node (node (node (lf 13221568645) (lf 1134993975838007326) (lf 13221568645) (lf 13221568645)) (node (lf 12148170899) (lf 7822239229252087496734) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1071941932995690510) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576213) (lf 1071938082557329428) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86871016292486) (lf 963886874261880899) (lf 86871016292486) (lf 86871016292486)) (node (lf 466997) (lf 9150666019036560490540) (lf 466997) (lf 466997)) (node (lf 6510321749) (lf 127553751547992) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 114362363281476) (lf 2056435) (lf 2056435))) (node (node (lf 5973155861) (lf 1116991671687872528) (lf 5973155861) (lf 5973155861)) (node (lf 12953575583) (lf 1008906378532208694) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 8781478916191355863048) (lf 15638241445) (lf 15638241445)) (lf 3457325)) (node (node (lf 8486322024707295297670) (lf 1116991671687872540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 1135043453861691470) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 1044912086343942156) (lf 139104396091565) (lf 139104396091565)) (lf 3482023))) (node (node (node (lf 10134560903) (lf 11543273516) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025331) (lf 1008893184392675358) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 16845553686) (lf 1761367) (lf 1761367)) (node (lf 9150688575524852891828) (lf 7674674279463350894614) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10134659219) (lf 15033172035) (lf 10134659219) (lf 10134659219)) (node (lf 1007677) (lf 1116988373153202222) (lf 1007677) (lf 1007677)) (node (lf 1135030266232471756) (lf 6789041405042750504968) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8121098337) (lf 8707746009480191049784) (lf 8121098337) (lf 8121098337))) (node (node (lf 10478164998020038606868) (lf 1080976068271767568) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1728707) (lf 1080969471202017344) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 7674512144379207122956) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 3154468875) (lf 1117004865827602460) (lf 3154468875) (lf 3154468875)) (node (lf 121509793800333) (lf 138552693194836) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058031) (lf 6125057700878335901710) (lf 132507192058031) (lf 132507192058031)) (lf 3211649))) (node (node (node (lf 11476770955) (lf 954863187500105782) (lf 11476770955) (lf 11476770955)) (node (lf 31339772698647) (lf 138549069316126) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 1130531060959739942) (lf 66526426882133) (lf 66526426882133)) (node (lf 1117028513516011702) (lf 107763145932836) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 116560313360530) (lf 100059182235664) (lf 116560313360530) (lf 116560313360530)) (node (lf 1466523) (lf 864790089736650804) (lf 1466523) (lf 1466523)) (node (lf 15101305041) (lf 7231799291609604079624) (lf 15101305041) (lf 15101305041)) (node (lf 3358987) (lf 1108019656671527000) (lf 3358987) (lf 3358987))) (node (node (lf 15033958558) (lf 1135039055815114768) (lf 15033958558) (lf 15033958558)) (node (lf 12027664488512300269574) (lf 138551351017536) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145191) (lf 6125057699778824273932) (lf 16175145191) (lf 16175145191)) (lf 3539277)) (node (node (lf 130303739125925) (lf 1080987063388209180) (lf 130303739125925) (lf 130303739125925)) (node (lf 100948774286038799349235726) (lf 138555109113976) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194641) (lf 9076689875064563744782) (lf 7584194641) (lf 7584194641)) (lf 138551552344080))))) (node (node (node (node (node (lf 90119) (lf 86865915133980) (lf 90119) (lf 90119)) (node (lf 1062944631225090188) (lf 1135039055815114780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523155985) (lf 10402988040) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057856721) (lf 1098956382189322254) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1155085) (lf 954868685058244672) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 7896017206044386557996) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 13154607172) (lf 6510288981) (lf 6510288981)) (node (lf 8121147509) (lf 129753378816036) (lf 8121147509) (lf 8121147509))) (node (node (lf 3691175955) (lf 123151744991248) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150015983770) (lf 7822338320538517733428) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942147) (lf 8707538817509052563464) (lf 942147) (lf 942147)) (lf 3408145)) (node (node (lf 1351843) (lf 774706000279355420) (lf 1351843) (lf 1351843)) (node (lf 14430036103) (lf 8265096220299510841420) (lf 14430036103) (lf 14430036103)) (node (lf 16712081641) (lf 8707601870102859120652) (lf 16712081641) (lf 16712081641)) (lf 3244369))) (node (node (node (lf 1089541) (lf 138546787147804) (lf 1089541) (lf 1089541)) (node (lf 855780147877691534) (lf 9150368773764572102686) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131956429430988) (lf 828747552983023628) (lf 131956429430988) (lf 131956429430988)) (node (lf 68727329415221) (lf 134150351650836) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 25840603766799) (lf 13690830915) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653868811560468630) (lf 11543363628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 16510050422) (lf 1827027) (lf 1827027)) (node (lf 136905775554745) (lf 129753513033766) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 963870385950048390) (lf 1116987273641295888) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 123157382692916) (lf 16980091061) (lf 16980091061)) (node (lf 8929278100447367282850) (lf 108860778528776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007)) (node (node (lf 8412526040113556504708) (lf 95662746484764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127556637982856) (lf 1135023662652096590) (lf 127556637982856) (lf 127556637982856)) (node (lf 68726792233005) (lf 8707691942095406694412) (lf 68726792233005) (lf 68726792233005)) (lf 3440993))) (node (node (node (lf 13221666949) (lf 918828892922937388) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 100066161770526) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 16845537300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028021) (lf 90170020102166) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9346855575561) (lf 1135023667417153620) (lf 9346855575561) (lf 9346855575561)) (node (lf 106115288719541) (lf 138550008840236) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369941) (lf 5460866824533992112136) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703836) (lf 13959364688) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1261056277933637640) (lf 1008906378532012048) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1441187619047702584) (lf 9150548930943806783542) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 5460875833932270125068) (lf 16443547813) (lf 16443547813)) (lf 3424565)) (node (node (lf 7046897703) (lf 1135007169977434140) (lf 7046897703) (lf 7046897703)) (node (lf 100344827885064449117683724) (lf 9298122900026426048596) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 81373390077966) (lf 139104127393965) (lf 139104127393965)) (lf 3277175))) (node (node (node (lf 13355835527) (lf 918841538447507508) (lf 13355835527) (lf 13355835527)) (node (lf 134702859493557) (lf 9298113863140357341214) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 1098963531296833558) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798705064518622167126) (lf 9076680872263355498518) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 14161436819) (lf 16107724912) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558540946620442) (lf 9150593962542034059310) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054863) (lf 6051198663690790535176) (lf 6376054863) (lf 6376054863)) (node (lf 1729450434685173824) (lf 891820484265033796) (lf 1729450434685173824) (lf 1729450434685173824))) (node (node (lf 10551960965571011592206) (lf 131948912164880) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953940565910645915652) (lf 9298113881832055013440) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577847527) (lf 9002677717688710758412) (lf 16577847527) (lf 16577847527)) (lf 3260741)) (node (node (lf 11745452171) (lf 136347495546908) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 131955757547606) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957436235950) (lf 101164599672846) (lf 131957436235950) (lf 131957436235950)) (lf 98966985670672)))) (node (node (node (node (lf 1204357) (lf 107214463729692) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 16912449564) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1130517864806744072) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990160) (lf 6789077440436839301140) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 42334217707533) (lf 12885450816) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015777091735) (lf 100067101294636) (lf 105015777091735) (lf 105015777091735)) (node (lf 778333) (lf 13959913552) (lf 778333) (lf 778333)) (node (lf 8121147481) (lf 828752497295687716) (lf 8121147481) (lf 8121147481))) (node (node (lf 5838921751) (lf 229392) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 1008905279020580916) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 6125057697579801018376) (lf 1990885) (lf 1990885)) (lf 3522833)) (node (node (lf 1351717) (lf 918821190502694940) (lf 1351717) (lf 1351717)) (node (lf 15637995717) (lf 9150548943038434689100) (lf 15637995717) (lf 15637995717)) (node (lf 15906726091) (lf 747674509863337996) (lf 15906726091) (lf 15906726091)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 1597468) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664227982) (lf 7822230222052832739358) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 137998105247756) (lf 14430150867) (lf 14430150867)) (node (lf 68727329300533) (lf 8707691946493453205524) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 81605370651179753903570950) (lf 131948912164931) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3825655861) (lf 9298113870836938735660) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 1130538758749208632) (lf 1728715) (lf 1728715)) (node (lf 1121531563521933496) (lf 8781478932684030279718) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825393685) (lf 1116988373152940048) (lf 3825393685) (lf 3825393685)) (node (lf 4362592303) (lf 138550545711156) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 129751499767816) (lf 7315693637) (lf 7315693637)) (lf 3522847)) (node (node (lf 30239724199943) (lf 11677319196) (lf 30239724199943) (lf 30239724199943)) (node (lf 15772262603) (lf 14362001486) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 8560181039900245147660) (lf 139104127639757) (lf 139104127639757)) (lf 3195235))) (node (node (node (lf 2617319431) (lf 1008900885470511148) (lf 2617319431) (lf 2617319431)) (node (lf 64324987297813) (lf 7896125284738862252062) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 1130512368053829652) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 91269531746326) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1224988445433233416) (lf 1135024764781297750) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105565532897460) (lf 105564793733166) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369885) (lf 630578720528236552) (lf 8389369885) (lf 8389369885)) (node (lf 9335178535360133824700) (lf 135253889826896) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221195) (lf 954868679756480528) (lf 221195) (lf 221195)) (node (lf 565315) (lf 123157516910646) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 5534689831825006821388) (lf 7986815079) (lf 7986815079)) (lf 3424567)) (node (node (lf 7046733833) (lf 1080969471201902620) (lf 7046733833) (lf 7046733833)) (node (lf 130306155323595) (lf 9298167936022699835476) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368015970476) (lf 9002677718788222386190) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 1008905279020367907) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915996881045) (lf 117658348077086) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951430) (lf 16845668388) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775440087) (lf 1107967979624792086) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 5704491029) (lf 16644595832) (lf 5704491029) (lf 5704491029)) (node (lf 1548443) (lf 131953073193006) (lf 1548443) (lf 1548443)) (node (lf 15101321375) (lf 7674512142180183867400) (lf 15101321375) (lf 15101321375)) (node (lf 3293443) (lf 1107993268392230980) (lf 3293443) (lf 3293443))) (node (node (lf 12819095703) (lf 1117009263874179088) (lf 12819095703) (lf 12819095703)) (node (lf 13758931077) (lf 117660629778496) (lf 13758931077) (lf 13758931077)) (node (lf 16577781927) (lf 6789077436038792790028) (lf 16577781927) (lf 16577781927)) (lf 3227975)) (node (node (lf 59926403915789) (lf 1008922871206674460) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523139599) (lf 131956428636256) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211053) (lf 127552879132686) (lf 7584211053) (lf 7584211053)) (lf 13086867472)))) (node (node (node (node (lf 1204359) (lf 112163272884252) (lf 1204359) (lf 1204359)) (node (lf 11142112669538808283150) (lf 9150359766565317345310) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12396644407632502292496) (lf 1098963530357309448) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986913395) (lf 9076536755975767752724) (lf 7986913395) (lf 7986913395))) (node (node (lf 94567463469188) (lf 1008918479804039244) (lf 94567463469188) (lf 94567463469188)) (node (lf 135802102669463) (lf 918828887218683948) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 15570526312) (lf 778315) (lf 778315)) (node (lf 8121131065) (lf 9076680879959936892964) (lf 8121131065) (lf 8121131065))) (node (node (lf 118209782145171) (lf 918821190502694928) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 7896161325630509187124) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 8560027915313891016712) (lf 1990887) (lf 1990887)) (lf 3473689)) (node (node (lf 88255274414894044026257412) (lf 918828887084204060) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15637995657) (lf 9298167931624653324364) (lf 15637995657) (lf 15637995657)) (node (lf 15772246187) (lf 9395961868) (lf 15772246187) (lf 15772246187)) (lf 3277145))) (node (node (node (lf 9463472261) (lf 918821190502998046) (lf 9463472261) (lf 9463472261)) (node (lf 3691405331) (lf 98966650126366) (lf 3691405331) (lf 3691405331)) (node (lf 8929188018558074372242) (lf 10403037198) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 936830092259754004) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 96217938911371) (lf 1335374) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362543157) (lf 9150593961442522431532) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 1071965573368102982) (lf 1663131) (lf 1663131)) (node (lf 136905574121656) (lf 129754720993336) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 5973155863) (lf 98961281417232) (lf 5973155863) (lf 5973155863)) (node (lf 4228243487) (lf 112162400469046) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 7674674271766769500168) (lf 15906709733) (lf 15906709733)) (lf 3457321)) (node (node (lf 1035927981531652258) (lf 963869282075574300) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388921925) (lf 1117024657037197390) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823949) (lf 8707800028486463782924) (lf 132507057823949) (lf 132507057823949)) (lf 3211625))) (node (node (node (lf 4764917767) (lf 1135001675037114412) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593222676) (lf 112160789856286) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098995421161226388) (lf 1130531059751780372) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040563618513108) (lf 10067050518) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1225023080250834952) (lf 14362894422) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 516157) (lf 963865983540903982) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 6051171642093026263048) (lf 14832804045) (lf 14832804045)) (node (lf 8389533793) (lf 130857453863016) (lf 8389533793) (lf 8389533793))) (node (node (lf 33537050976269) (lf 112155421147152) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 918839882334961728) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 6789068428839538032652) (lf 7449927751) (lf 7449927751)) (lf 3350935)) (node (node (lf 1333122668064702472) (lf 954875276826345500) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 114912724033677) (lf 131955623329876) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856700463) (lf 675618015336906766) (lf 62129856700463) (lf 62129856700463)) (lf 3506557))) (node (node (node (lf 1006739467) (lf 12080144436) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 131951999451166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553853078) (lf 1130504672680280102) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135805189939383) (lf 747687704002871332) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117110136283269) (lf 86863432089616) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564827) (lf 819754093462863924) (lf 1564827) (lf 1564827)) (node (lf 6510288977) (lf 6124994647185017716744) (lf 6510288977) (lf 6510288977)) (node (lf 3514795) (lf 1107999865461997648) (lf 3514795) (lf 3514795))) (node (node (lf 1573022) (lf 1080987063388209168) (lf 1573022) (lf 1573022)) (node (lf 8412670172895966150788) (lf 131954281152576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121098345) (lf 8707538819708075819020) (lf 8121098345) (lf 8121098345)) (lf 3440973)) (node (node (lf 90673421238057828838834188) (lf 14227767324) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028331806735) (lf 9298276037806919712880) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584211025) (lf 828740402667782158) (lf 7584211025) (lf 7584211025)) (lf 131954482479120)))) (node (node (node (node (lf 1335435) (lf 117653516083228) (lf 1335435) (lf 1335435)) (node (lf 131403384971407) (lf 7822203200455068467230) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101206733) (lf 738675560435449868) (lf 15101206733) (lf 15101206733)) (node (lf 16577880243) (lf 101165002326036) (lf 16577880243) (lf 16577880243))) (node (node (lf 112161729912964) (lf 1117004870861127756) (lf 112161729912964) (lf 112161729912964)) (node (lf 9076653869361651925158) (lf 9150503889449974857772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 15973179502) (lf 1810643) (lf 1810643)) (node (lf 8121032761) (lf 107763280150566) (lf 8121032761) (lf 8121032761))) (node (node (lf 118209782145159) (lf 810742494416699408) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559221) (lf 116560312827956) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 747672310840082440) (lf 1925315) (lf 1925315)) (lf 3440925)) (node (node (lf 810742502000967812) (lf 1116987273641295900) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15638077577) (lf 136353133035596) (lf 15638077577) (lf 15638077577)) (node (lf 68727060930637) (lf 7231952416195958210572) (lf 68727060930637) (lf 68727060930637)) (lf 3539291))) (node (node (node (lf 10000375941) (lf 10940039198) (lf 10000375941) (lf 10000375941)) (node (lf 16308936883) (lf 7896026205547059920926) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 698140415546802196) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576181) (lf 1098959680724205588) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95667109314694) (lf 963886881576763476) (lf 95667109314694) (lf 95667109314694)) (node (lf 8120639541) (lf 9298239971626505338924) (lf 8120639541) (lf 8120639541)) (node (lf 6510321741) (lf 138004547862616) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 13154058308) (lf 2056427) (lf 2056427))) (node (node (lf 5973155849) (lf 1135006070465789968) (lf 5973155849) (lf 5973155849)) (node (lf 12819292335) (lf 1135007169977630774) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 7674737322161552801800) (lf 16443613413) (lf 16443613413)) (lf 3506477)) (node (node (lf 3825524773) (lf 1135006070465789980) (lf 3825524773) (lf 3825524773)) (node (lf 59928820162573) (lf 16643981390) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 1062926485121859596) (lf 132507057627309) (lf 132507057627309)) (lf 3195253))) (node (node (node (lf 11208302727) (lf 13087637548) (lf 11208302727) (lf 11208302727)) (node (lf 99517816152213) (lf 1080950779504345118) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587207) (lf 828747553654112278) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298262528114529304756) (lf 828744800714293270) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12013707411) (lf 15033983072) (lf 12013707411) (lf 12013707411)) (node (lf 516147) (lf 11677581358) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 639585919782993928) (lf 1826911) (lf 1826911)) (node (lf 8121098305) (lf 936849883469054008) (lf 8121098305) (lf 8121098305))) (node (node (lf 10478164998020038606860) (lf 1117004865827602448) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 1116998268757852224) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 666609716570521612) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 7181033515) (lf 1135019264605519900) (lf 7181033515) (lf 7181033515)) (node (lf 130305886822541) (lf 9150593984532266614870) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436268774) (lf 90169483231246) (lf 131957436268774) (lf 131957436268774)) (lf 3244417))) (node (node (node (lf 11476787339) (lf 1116992774085738550) (lf 11476787339) (lf 11476787339)) (node (lf 30239992635415) (lf 8264925065921484406828) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 1130537658029604902) (lf 5973401685) (lf 5973401685)) (node (lf 9150697582724241866934) (lf 108862657576996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 954862087049461892) (lf 105557411463184) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056371) (lf 7822284277342989189172) (lf 2056371) (lf 2056371)) (node (lf 123709958095056) (lf 7305586267904576503816) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162383) (lf 9076897090125446414440) (lf 3162383) (lf 3162383))) (node (node (lf 15033958558) (lf 16107044880) (lf 15033958558) (lf 15033958558)) (node (lf 12027736546106338197510) (lf 1008918473160114252) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 90169349013516) (lf 16712016103) (lf 16712016103)) (lf 3359055)) (node (node (lf 130303739125901) (lf 1117015860944044060) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465358) (lf 1130484879457419272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584161873) (lf 936826793724870670) (lf 7584161873) (lf 7584161873)) (lf 1335312))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94568939094044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 16107044892) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62128917192783) (lf 16845438984) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587536) (lf 1107963581578280974) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15944059559941) (lf 963875884313002048) (lf 15944059559941) (lf 15944059559941)) (node (lf 101717107957911) (lf 8264952087519248678956) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901717) (lf 16845930564) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393817) (lf 130852890460196) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3691241495) (lf 131948911755280) (lf 3691241495) (lf 3691241495)) (node (lf 1548349) (lf 8265060178308352278580) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 8781325793804024987656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440913)) (node (node (lf 1368227) (lf 783713199668314140) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 9150539935839179931724) (lf 15503777927) (lf 15503777927)) (node (lf 1117024664621465828) (lf 9002749775282748817420) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391829))) (node (node (node (lf 2483101701) (lf 138551552344092) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260774) (lf 95668115193886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 1130517865075179532) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 135249863294996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43432789811215) (lf 13691805772) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515577) (lf 8265096202707324796972) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 16846340214) (lf 1827019) (lf 1827019)) (node (lf 136905775456441) (lf 134151559610406) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963870386419851398) (lf 1135001672419213328) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091053) (lf 9150666023434607001652) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 114358336749576) (lf 7315726437) (lf 7315726437)) (lf 3408159)) (node (node (lf 1368103) (lf 963865983540641820) (lf 1368103) (lf 1368103)) (node (lf 127557309087880) (lf 14227767374) (lf 127557309087880) (lf 127557309087880)) (node (lf 139104396091627) (lf 882782498684698636) (lf 139104396091627) (lf 139104396091627)) (lf 3473761))) (node (node (node (lf 13221798021) (lf 918841537910636588) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412517) (lf 8855301933377975222302) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726246480931749908) (lf 828747553519894548) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641205973) (lf 7231862349700968775702) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44531361898509) (lf 14228414548) (lf 44531361898509) (lf 44531361898509)) (node (lf 136901614297269) (lf 8264952088618760306734) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241820701) (lf 5534653800828964536328) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054703804) (lf 127557308317776) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1261056277933621256) (lf 1135007169977434128) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953575609) (lf 117659958689846) (lf 12953575609) (lf 12953575609)) (node (lf 15369543845) (lf 5534662810227242549260) (lf 15369543845) (lf 15369543845)) (lf 3506485)) (node (node (lf 7046750217) (lf 12214255644) (lf 7046750217) (lf 7046750217)) (node (lf 100344827939109294114947084) (lf 117661971955796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167116) (lf 6789068429939049660430) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 98966985883700) (lf 11208417415) (lf 11208417415)) (node (lf 101716973625493) (lf 116558836432926) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 747687700647411739) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113038991888536552793096246) (lf 7674737329858134196246) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7748434236364146507923) (lf 1135043456478969976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 123156980039726) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 6124985639985762959368) (lf 6376054815) (lf 6376054815)) (node (lf 14167657960940944228416) (lf 9076689904751377694788) (lf 14167657960940944228416) (lf 14167657960940944228416))) (node (node (lf 10551960982613777399830) (lf 136347495546896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115943859833552900) (lf 116561118134336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 6051207673089068548108) (lf 16040911047) (lf 16040911047)) (lf 3293509)) (node (node (lf 15772016811) (lf 138546787237916) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 136353804124246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 108861181181966) (lf 131407344877742) (lf 131407344877742)) (lf 112155286855696)))) (node (node (node (node (lf 1335429) (lf 100066497314844) (lf 1335429) (lf 1335429)) (node (lf 25841409253391) (lf 7527046288075924013086) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395921) (lf 137997836812296) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507124957392) (lf 675621313871790100) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 42334217805837) (lf 13087801408) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505339063) (lf 8855301941074556616748) (lf 135802505339063) (lf 135802505339063)) (node (lf 761939) (lf 16846028880) (lf 761939) (lf 761939)) (node (lf 66528440295513) (lf 8560118002699601379364) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 47832447049751) (lf 774706000279355408) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389140541) (lf 1080962874132250676) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 90169080578056) (lf 1876163) (lf 1876163)) (lf 3375385)) (node (node (lf 3557138469) (lf 86866653331484) (lf 3557138469) (lf 3557138469)) (node (lf 13356277897) (lf 117661435084876) (lf 13356277897) (lf 13356277897)) (node (lf 15906726059) (lf 101164465455116) (lf 15906726059) (lf 15906726059)) (lf 3408215))) (node (node (node (lf 4630618117) (lf 774708756708950046) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959233624260750) (lf 7896017198347805163550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 1130531059214909452) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 8781478922788425629716) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81605370723237347941498886) (lf 131954482479182) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4362543159) (lf 116559775957036) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 1130512371275055172) (lf 2056403) (lf 2056403)) (node (lf 136905708437688) (lf 114361557975096) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5972877333) (lf 11677319184) (lf 5972877333) (lf 5972877333)) (node (lf 4362592287) (lf 9150449851752004452406) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 130851011411976) (lf 7852564549) (lf 7852564549)) (lf 3309861)) (node (node (lf 100617059360903) (lf 864790088797028380) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980235) (lf 1080987063388209230) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 8781541968785162420236) (lf 139104127639725) (lf 139104127639725)) (lf 3309923))) (node (node (node (lf 4764803079) (lf 1080958479508570156) (lf 4764803079) (lf 4764803079)) (node (lf 93089501971846011145191444) (lf 8855355976573503766558) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364932) (lf 85222083985428) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461493) (lf 101165136543766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10035389073414974177288) (lf 14362001443) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 136351858475188) (lf 918829986730311726) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101305045) (lf 8707493781512778776584) (lf 15101305045) (lf 15101305045)) (node (lf 8389599345) (lf 15570108504) (lf 8389599345) (lf 8389599345))) (node (node (lf 1302683) (lf 1116998268757737488) (lf 1302683) (lf 1302683)) (node (lf 581699) (lf 131953610063926) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 6051198665889813790732) (lf 7047274567) (lf 7047274567)) (lf 3359035)) (node (node (lf 7046897673) (lf 1116998268757737500) (lf 7046897673) (lf 7046897673)) (node (lf 130305886871749) (lf 123159530176596) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 82472901722126) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3416479))) (node (node (node (lf 1122313) (lf 1008905279020490804) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 123155906297886) (lf 134702322458773) (lf 134702322458773)) (node (lf 999917328870719638) (lf 90170356072484) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775440055) (lf 91270471270436) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5704687637) (lf 16912769148) (lf 5704687637) (lf 5704687637)) (node (lf 2056381) (lf 9298276001523035996206) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 666607517547266056) (lf 14967038111) (lf 14967038111)) (node (lf 3326211) (lf 936857580050448454) (lf 3326211) (lf 3326211))) (node (node (lf 12819095695) (lf 1135023662652096528) (lf 12819095695) (lf 12819095695)) (node (lf 14295801989) (lf 123158187999296) (lf 14295801989) (lf 14295801989)) (node (lf 15503777959) (lf 7305586270103599759372) (lf 15503777959) (lf 15503777959)) (lf 3260743)) (node (node (lf 11068316684945203691532) (lf 1080980466318344220) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 61028331806791) (lf 9298276029010826690656) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856946257) (lf 130851414065166) (lf 62129856946257) (lf 62129856946257)) (lf 116559171977232)))) (node (node (node (node (lf 1335431) (lf 5235040284) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594852366) (lf 9297933719155262193694) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716465226540220432) (lf 698136016963354636) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16577896691) (lf 91269397528596) (lf 16577896691) (lf 16577896691))) (node (node (lf 112159649513604) (lf 1080976071694614604) (lf 112159649513604) (lf 112159649513604)) (node (lf 135802505322647) (lf 7822338316140471222316) (lf 135802505322647) (lf 135802505322647)) (node (lf 680011) (lf 16846225512) (lf 680011) (lf 680011)) (node (lf 66528306077785) (lf 1071946878650351652) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 100615985488007) (lf 954849988058529808) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094009373) (lf 8265096207105371308084) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 8781388844198808289288) (lf 1892547) (lf 1892547)) (lf 3490073)) (node (node (lf 99517413499013) (lf 963864884028997660) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638077637) (lf 123158993305676) (lf 15638077637) (lf 15638077637)) (node (lf 9224444023324234301610) (lf 127552744914956) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 963859941058854942) (lf 10000343173) (lf 10000343173)) (node (lf 7717969971) (lf 7527091324072197799966) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 1130512367651176462) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 8707800032884510294036) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 96217938911367) (lf 639043) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362543157) (lf 9298167914032467279916) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 1130537660177088582) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 130854232637496) (lf 1024123) (lf 1024123))) (node (node (lf 3825377289) (lf 954862082686615568) (lf 3825377289) (lf 3825377289)) (node (lf 12953575607) (lf 954863182198456374) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 828737104132898824) (lf 16443580645) (lf 16443580645)) (lf 3391789)) (node (node (lf 1035923583015338118) (lf 1008905279020367900) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 1135039055815114830) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823917) (lf 9002947933666353479692) (lf 132507057823917) (lf 132507057823917)) (lf 3228009))) (node (node (node (lf 4765048839) (lf 1135014320024813612) (lf 4765048839) (lf 4765048839)) (node (lf 101716973740197) (lf 954849988058923038) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 738675561106538518) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513076) (lf 127553416003606) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1204243) (lf 15033172003) (lf 1204243) (lf 1204243)) (node (lf 499763) (lf 1008901980485697582) (lf 499763) (lf 499763)) (node (lf 16980353237) (lf 6124958618387998687240) (lf 16980353237) (lf 16980353237)) (node (lf 8389533761) (lf 130857722298476) (lf 8389533761) (lf 8389533761))) (node (node (lf 10478020865789331144716) (lf 954875276826345488) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630403) (lf 9150503900445091135552) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 7231790286609372577804) (lf 7449927719) (lf 7449927719)) (lf 3408193)) (node (node (lf 1400875) (lf 963882476215304220) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 9298276022413756923988) (lf 130306155323533) (lf 130306155323533)) (node (lf 61030076637231) (lf 8781325797102559870990) (lf 61030076637231) (lf 61030076637231)) (lf 3539325))) (node (node (node (lf 80396297311661228071944203) (lf 13087703092) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9002857884217955877012) (lf 9298275992726942973982) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1130512369261789222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1117028513516142806) (lf 8560036937906308562980) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 98966046916740) (lf 95660598853648) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056383) (lf 8264961099116549947444) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 82472499068936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 1099005860212703320) (lf 3547567) (lf 3547567))) (node (node (lf 1835166) (lf 15033171984) (lf 1835166) (lf 1835166)) (node (lf 1630279) (lf 9298276011418640646208) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 8781325796003048243212) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457357)) (node (node (lf 11068532865973856010252) (lf 1117010363385823260) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 61028197523471) (lf 136355548954736) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584194665) (lf 9002839848374808018958) (lf 7584194665) (lf 7584194665)) (lf 138549404860432)))) (node (node (node (node (lf 1597579) (lf 131954482479132) (lf 1597579) (lf 1597579)) (node (lf 131404458746023) (lf 7895990176750040891422) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948557) (lf 1130493675819008012) (lf 16174948557) (lf 16174948557)) (node (lf 16309182643) (lf 108861583835156) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 1135019267223158860) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 112161729380396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 16846274670) (lf 1810635) (lf 1810635)) (node (lf 8120901689) (lf 114360350015526) (lf 8120901689) (lf 8120901689))) (node (node (lf 819742003734659206) (lf 918828887084204048) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 117659824472116) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 8560036922513145774088) (lf 1925283) (lf 1925283)) (lf 3473693)) (node (node (lf 1026919682631049378) (lf 11543085084) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127557309087940) (lf 138552156323916) (lf 127557309087940) (lf 127557309087940)) (node (lf 68727060930605) (lf 7674674273965792755724) (lf 68727060930605) (lf 68727060930605)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 10603749406) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 8855256897381701435422) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 738675560972320788) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 1107966880113164308) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 95668115988618) (lf 1117009268907638868) (lf 95668115988618) (lf 95668115988618)) (node (lf 532537) (lf 131952938975276) (lf 532537) (lf 532537)) (node (lf 8389402717) (lf 1130534364192292972) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 114362497499206) (lf 2072701) (lf 2072701))) (node (node (lf 1261038683465875464) (lf 12080021520) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12819292319) (lf 12214452278) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 936823495189987336) (lf 15906676933) (lf 15906676933)) (lf 3522861)) (node (node (lf 2617548809) (lf 12080021532) (lf 2617548809) (lf 2617548809)) (node (lf 59928551661581) (lf 16912449614) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 1071933684510818316) (lf 139104127590605) (lf 139104127590605)) (lf 3277173))) (node (node (node (lf 13355786375) (lf 11678277678) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573461) (lf 1116979577060179998) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 1130504671606538262) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298276040562678857908) (lf 8707691947592964833302) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14161191059) (lf 1135039058432458864) (lf 14161191059) (lf 14161191059)) (node (lf 516139) (lf 8265096203806836424750) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 8559928836122088685576) (lf 6510338135) (lf 6510338135)) (node (lf 8120967233) (lf 8707800052675719594040) (lf 8120967233) (lf 8120967233))) (node (node (lf 85837127663780156267462668) (lf 1135019264605519888) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940565911115702338) (lf 12885540928) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577798375) (lf 8559955859918876213260) (lf 16577798375) (lf 16577798375)) (lf 3178821)) (node (node (lf 11745468587) (lf 13690830876) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 9298167937122211463254) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080995317913796782) (lf 8560027918612425900046) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 10938974224))) (node (node (node (lf 13624270987) (lf 1135007172595253302) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 95669054717996) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 12348489755) (lf 6510288983) (lf 6510288983)) (node (lf 1117028512710705334) (lf 114360215797796) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 116560313360516) (lf 112155286536208) (lf 116560313360516) (lf 116560313360516)) (node (lf 1400987) (lf 9150449850652492824628) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 7674521149379438624776) (lf 843877) (lf 843877)) (lf 3211535)) (node (node (lf 1835200) (lf 1135043453861691408) (lf 1835200) (lf 1835200)) (node (lf 12027736550504384708614) (lf 1080976068271784012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803301) (lf 6789140486433576091660) (lf 136905372803301) (lf 136905372803301)) (lf 3457359)) (node (node (lf 130303739076749) (lf 1135030259721961500) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 675614712708382728) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 8781587005880947834894) (lf 132507192107241) (lf 132507192107241)) (lf 548880))))) (node (node (node (node (node (lf 1106053) (lf 107213926793244) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 1135043453861691420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412305) (lf 1130504670667014152) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507124990184) (lf 8781695092272004923406) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 24740957921293) (lf 1135012670153392192) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802102669491) (lf 98967589650476) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120967257) (lf 13288824902) (lf 8120967257) (lf 8120967257)) (node (lf 66528440393785) (lf 134151425392676) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5838725143) (lf 136347495137296) (lf 5838725143) (lf 5838725143)) (node (lf 4362575925) (lf 9150503893848021368884) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 9002686722688942260232) (lf 1892581) (lf 1892581)) (lf 3457297)) (node (node (lf 1400995) (lf 810734797835190300) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 9298113888429124780108) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 9076536751577721241612) (lf 1925227) (lf 1925227)) (lf 3424597))) (node (node (node (lf 4630585349) (lf 1335324) (lf 4630585349) (lf 4630585349)) (node (lf 1071952929991475342) (lf 6715425577628246376478) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 76971719745548) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867061) (lf 7674674278363839266836) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 43433863553039) (lf 117658683621454) (lf 43433863553039) (lf 43433863553039)) (node (lf 35737953558581) (lf 8855392013067104190508) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 101165472350264) (lf 2056415) (lf 2056415)) (node (lf 136905641238713) (lf 828753596807315494) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7896026205551422750854) (lf 11543085072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 131953475846196) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 9127526408) (lf 7852597349) (lf 7852597349)) (lf 3440927)) (node (node (lf 3691372583) (lf 1008901980485435420) (lf 3691372583) (lf 3691372583)) (node (lf 127557309071496) (lf 1008923970718318670) (lf 127557309071496) (lf 127557309071496)) (node (lf 132507057873101) (lf 7674737324360576057356) (lf 132507057873101) (lf 132507057873101)) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 954857689941966892) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339638464533) (lf 105563719991326) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400518164) (lf 828743703551475732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641205941) (lf 7305649325995941199894) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 44531361898505) (lf 14227767363) (lf 44531361898505) (lf 44531361898505)) (node (lf 136902151184567) (lf 98967723868206) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369933) (lf 76974940848136) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054572732) (lf 129756331606096) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 237595) (lf 12214255632) (lf 237595) (lf 237595)) (node (lf 12953559225) (lf 8855446061760190873654) (lf 12953559225) (lf 12953559225)) (node (lf 9003074085041038983332) (lf 78074720927756) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522869)) (node (node (lf 3825508361) (lf 105558351282204) (lf 3825508361) (lf 3825508361)) (node (lf 100344827939107644646129676) (lf 8855446078252865290324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167084) (lf 666610816082149390) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3187075))) (node (node (node (lf 13355901063) (lf 954862087988478004) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025317) (lf 8855401012569777553438) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 747687708499165220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775538391) (lf 936831191771381782) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1220629) (lf 16644333688) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 9150666020136072118318) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 81372987424776) (lf 6375989279) (lf 6375989279)) (node (lf 3195139) (lf 936856480538820676) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777399822) (lf 138546787237904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14295867589) (lf 9150548936441364922432) (lf 14295867589) (lf 14295867589)) (node (lf 16040911015) (lf 6124994649384040972300) (lf 16040911015) (lf 16040911015)) (lf 3162439)) (node (node (lf 8633859947400709554314) (lf 639004) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898083468) (lf 138552827412566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 114358739402766) (lf 1974385) (lf 1974385)) (lf 112163272884240)))) (node (node (node (node (lf 1597573) (lf 105564055535644) (lf 1597573) (lf 1597573)) (node (lf 61026049810447) (lf 7895981169550786134046) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843418129) (lf 1044920334828765192) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506990739664) (lf 90169885884436) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 112711552835723) (lf 112155421147203) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107859607) (lf 9150449846254446313516) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 1269848) (lf 761931) (lf 761931)) (node (lf 8121131113) (lf 8781478931584518651940) (lf 8121131113) (lf 8121131113))) (node (node (lf 100615985488019) (lf 810734797835190288) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 1135006070466002996) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 6789140484234552836104) (lf 1876131) (lf 1876131)) (lf 3408153)) (node (node (lf 3020201989) (lf 963857187447488540) (lf 3020201989) (lf 3020201989)) (node (lf 15638077639) (lf 8855446073854818779212) (lf 15638077639) (lf 15638077639)) (node (lf 16040943819) (lf 108861046964236) (lf 16040943819) (lf 16040943819)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 810737553727979550) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 9150395795362336374814) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 1071941932861472780) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187077582389300) (lf 9002839851673342902292) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 81605370723245044590043146) (lf 136352529055822) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 466999) (lf 117659287601196) (lf 466999) (lf 466999)) (node (lf 1728667) (lf 138001997561926) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933496) (lf 12348751928) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825393673) (lf 819754091852234768) (lf 3825393673) (lf 3825393673)) (node (lf 4228309039) (lf 7896125297933001785398) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 134149546344456) (lf 7852564517) (lf 7852564517)) (lf 3408169)) (node (node (lf 127005875364007) (lf 918833285130780700) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053954476615417994) (lf 1117015860944044110) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 9076689873965052117004) (lf 130307900154029) (lf 130307900154029)) (lf 3342691))) (node (node (node (lf 1543626759) (lf 1116987276527599660) (lf 1543626759) (lf 1543626759)) (node (lf 93091568025198314593337380) (lf 9150503881753393463326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990909030104334484) (lf 137998642118676) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664330421) (lf 108861718052886) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1225023080250851340) (lf 14362632278) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 136352328261814) (lf 112161863598126) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 5460875831733246869512) (lf 15101305037) (lf 15101305037)) (node (lf 8389599329) (lf 16509747288) (lf 8389599329) (lf 8389599329))) (node (node (lf 1269907) (lf 1135012667535654928) (lf 1269907) (lf 1269907)) (node (lf 614467) (lf 136351656640566) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 6124985642184786214924) (lf 7047274535) (lf 7047274535)) (lf 3391803)) (node (node (lf 1333096278577676296) (lf 12885426204) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 112713566560397) (lf 9150666041026793046100) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007367613317292) (lf 6789077437138304417806) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3441021))) (node (node (node (lf 139273) (lf 1135006073083625524) (lf 139273) (lf 139273)) (node (lf 6936804533563976614036) (lf 9150666011339979096094) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951382) (lf 11141341222) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775308983) (lf 6789149506826970382372) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46732801187861) (lf 16912449603) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 136351119769646) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 8781316786604770230280) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 9076734941847163109446) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140077751713934) (lf 14227767312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 9150666030031676768320) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266164902) (lf 675616915825278988) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375437)) (node (node (lf 11068532857727317475340) (lf 1117009263874179100) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523106831) (lf 136354475212896) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211049) (lf 134149948997646) (lf 7584211049) (lf 7584211049)) (lf 117658683621392)))) (node (node (node (node (lf 1597575) (lf 116559171977244) (lf 1597575) (lf 1597575)) (node (lf 96218744414351) (lf 94568603549726) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078771728) (lf 1130481581190922252) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16443662547) (lf 6789149498030877360148) (lf 16443662547) (lf 16443662547))) (node (node (lf 112161729912970) (lf 1080976068271767619) (lf 112161729912970) (lf 112161729912970)) (node (lf 135801968320663) (lf 7896125292435443646508) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 15838961772) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528305946681) (lf 1107975676206186532) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 118208171532423) (lf 1116979577059786768) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107757) (lf 8855392017465150701620) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 91268592222216) (lf 1892515) (lf 1892515)) (lf 3375389)) (node (node (lf 125906229502117) (lf 1008900880973791260) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027366537) (lf 131955086458956) (lf 14027366537) (lf 14027366537)) (node (lf 1941613) (lf 129751768203276) (lf 1941613) (lf 1941613)) (lf 3391835))) (node (node (node (lf 11074084997) (lf 1080971123556745246) (lf 11074084997) (lf 11074084997)) (node (lf 12282405043) (lf 819741998834958366) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 1130533258372415502) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641320629) (lf 9002947938064399990804) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 783713206178758790) (lf 1597518) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 66524816023605) (lf 123156845821996) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 1130538759688732742) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 134152767569976) (lf 2072827) (lf 2072827))) (node (node (lf 5972860937) (lf 1008905279020367888) (lf 5972860937) (lf 5972860937)) (node (lf 12953575599) (lf 963870381587415094) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 8560117987306438590472) (lf 15638241477) (lf 15638241477)) (lf 3440941)) (node (node (lf 1035927981061849222) (lf 1080962874132037660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162629) (lf 16107044942) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 9076734909961325903884) (lf 139104396091597) (lf 139104396091597)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 11544059948) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740181) (lf 963857187447881758) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653250196) (lf 10403102742) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040563618382004) (lf 135249997512726) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1543675923) (lf 15033720928) (lf 1543675923) (lf 1543675923)) (node (lf 499755) (lf 1080959575597367342) (lf 499755) (lf 499755)) (node (lf 16980353229) (lf 78074452492296) (lf 16980353229) (lf 16980353229)) (node (lf 8389402689) (lf 7674728341350577111096) (lf 8389402689) (lf 8389402689))) (node (node (lf 10478164980977407000588) (lf 1008918473160097808) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663171) (lf 112163071557696) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 7305577262904345001996) (lf 7986798663) (lf 7986798663)) (lf 3440961)) (node (node (lf 3154485291) (lf 1008918473160097820) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629957) (lf 136353669906516) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192090799) (lf 9076473702282449567758) (lf 132507192090799) (lf 132507192090799)) (lf 3383707))) (node (node (node (lf 9597722763) (lf 864791194952532022) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 136350046027806) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 91269867700262) (lf 53332287348821) (lf 53332287348821)) (node (lf 1117028513516142774) (lf 101166076067876) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 116558232961156) (lf 98959536390160) (lf 116558232961156) (lf 116558232961156)) (node (lf 1466539) (lf 9297978767246163886132) (lf 1466539) (lf 1466539)) (node (lf 15101321425) (lf 6789077433839769534472) (lf 15101321425) (lf 15101321425)) (node (lf 3383707) (lf 1108013059601662040) (lf 3383707) (lf 3383707))) (node (node (lf 15033958558) (lf 1117024657037197328) (lf 15033958558) (lf 15033958558)) (node (lf 12027736550504854511682) (lf 136352327729216) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803303) (lf 9076473701182937939980) (lf 136905372803303) (lf 136905372803303)) (lf 3490125)) (node (node (lf 95119232770189) (lf 14362001436) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 138554572243056) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 891790797451083790) (lf 62129722695761) (lf 62129722695761)) (lf 138546787147792)))) (node (node (node (node (lf 1335443) (lf 136352529055772) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 8264925058224903012382) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353741) (lf 10403020812) (lf 132506252353741) (lf 132506252353741)) (node (lf 9224480056519836713138) (lf 114359142055956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 43431850270731) (lf 1135019264605519939) (lf 43431850270731) (lf 43431850270731)) (node (lf 9076626847213796245654) (lf 1008900880974069804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 16375832692) (lf 2056413) (lf 2056413)) (node (lf 66527500640313) (lf 11140792358) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963857191810515078) (lf 1008900880973791248) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980123837) (lf 9150593965840568942644) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 8781397851398063046664) (lf 1990851) (lf 1990851)) (lf 3490077)) (node (node (lf 1026915284114751620) (lf 810743593928343580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114362498449544) (lf 1080980466318344270) (lf 114362498449544) (lf 114362498449544)) (node (lf 62129722466349) (lf 828739303156154380) (lf 62129722466349) (lf 62129722466349)) (lf 3375457))) (node (node (node (lf 13221601413) (lf 810742501865848876) (lf 13221601413) (lf 13221601413)) (node (lf 16308953267) (lf 9150404802561591132190) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 747682760227078164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028069) (lf 9076843000750429503508) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 95668115988614) (lf 1135023665269669972) (lf 95668115988614) (lf 95668115988614)) (node (lf 8120705081) (lf 9298276000423524368428) (lf 8120705081) (lf 8120705081)) (node (lf 6510321693) (lf 1130537662727225452) (lf 6510321693) (lf 6510321693)) (node (lf 8389566573) (lf 13288276038) (lf 8389566573) (lf 8389566573))) (node (node (lf 1261056275651919880) (lf 864791188308672528) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819226783) (lf 8265096208204882935862) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 9076734907762302648328) (lf 15906676901) (lf 15906676901)) (lf 3359023)) (node (node (lf 7046750245) (lf 100060793061404) (lf 7046750245) (lf 7046750245)) (node (lf 100344827939109294114947140) (lf 8265105231896812109908) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 1107962482066653196) (lf 139104127590573) (lf 139104127590573)) (lf 3211639))) (node (node (node (lf 10134610055) (lf 819754099167117364) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447589) (lf 10603839518) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 85222218203158) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 7305793441184017317910) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 16107462768) (lf 12013723795) (lf 12013723795)) (node (lf 1007679) (lf 116559910174766) (lf 1007679) (lf 1007679)) (node (lf 6510338127) (lf 8781289765007005958152) (lf 6510338127) (lf 6510338127)) (node (lf 7584096321) (lf 1071957873766629432) (lf 7584096321) (lf 7584096321))) (node (node (lf 1302559) (lf 13690830864) (lf 1302559) (lf 1302559)) (node (lf 11953868503918561476612) (lf 8855392024062220468288) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638257863) (lf 8707529812508821061644) (lf 15638257863) (lf 15638257863)) (lf 3195205)) (node (node (lf 11611234443) (lf 123151745400860) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 123159664394326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080995317913796782) (lf 91268994875406) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 94568939094032))) (node (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855654) (lf 7527082324569524437036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901719) (lf 12349300792) (lf 8120901719) (lf 8120901719)) (node (lf 1112522164304265398) (lf 11006574628) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237015) (lf 5234720784) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 9298023803242437673012) (lf 2056363) (lf 2056363)) (node (lf 942181) (lf 675614716802023432) (lf 942181) (lf 942181)) (lf 3244303)) (node (node (lf 303139) (lf 16643981328) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 13690847308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175145189) (lf 7231862344203410636812) (lf 16175145189) (lf 16175145189)) (lf 3178833)) (node (node (lf 846771849111306380) (lf 15033171996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412365) (lf 675614719150833672) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192107217) (lf 1044913185855569934) (lf 132507192107217) (lf 132507192107217)) (lf 1597456))))))
set_option maxRecDepth 524288 in
private def p28203 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c21b9c35306e5165635d85948d8f1adc36346c58d6e1b12361c6b70d8509060c4824088670d64219419b8306066a0b7c14d02dd1b2e35b86ca852f019414b4fe380ca3f8a7a0c0691e811e3e215846a8df71bec3ae420985261e3a101c20305d20822820c05d00e140fe03980ac854300bc150503d81ea40ee00c8092a07316242e2503780b240d6038903380720e7214ac29502d705ac08e4f97806a3c2602c8070843b0cec78441b780b606147cb8567043208740db5031806a40be02d8070a05b016c7f6417b867e05ea0dbc1b720570a0c181502980ae01c400480baa04f0164091800b00e13d4e30a867e852f061414b8f529eef01647bb4f159e2a01c2812c6e70ed10a460c282910ad606ca7f6c1851fd91e163e687849feb1a8c7fa42a1869614a415050238e320d0a80ec34d20390d8e1a58362a0430c8c18141b980ca061414b81b88cc70614331501f899a13ea80ec45f06f9198e1478662a037018c7a24fe19fc21e127fac6150a823fd27f6c56b1fd940660348f428f8f1afc5f946fb8f8e1bea80bc169023d1d363eb874d05c540561908274a027185433a501187ea401c807c55307ea0dea22bc1850cc5114e229849b08ad13fe27f8664a01b0c740ff500b8cde11c2804c37b200f02b4802c6ff0ed5400e2ae8584a00300d40384261806601c212bc26104ae0c0a7ffc68b17c93ff628a851700410f661ec83cf09693fee01d80949ff301347eb4ff78c320c0a7fac44b1fe709a432c4ff18a6616127f7c5890b913fb614881b68bbf17f42ad85de9fd7185433b4fe98e121c927f3c1e506053f960138fca9fc715847bd4fe18f9a3f7e3d084f49fbb15847edc185036d3f6601d809a9faf0d342ab845d06f93f5625283dc9fa7158c33f8fd18a3217927e7c7670f613f3628c86529f970d2c296843706c511ce0b4812088e311c425184729f9310ac2374fc78c2a150429142a188720d8a14fc29f05de0a823e4c6530476173a37fc7c10dfd1efe005800702391eae003811e8f1f1854351867a8cc701a43c741258a0a198c3d587c90f7d0486092801302413f161598fc09f87060c01e819a9f830b0415e8afc8cbb036407a46578c5a189c4f745cf8cba142c32b45cb8b9e14242e54fbf8836133c1f347d18fa21ce63dc873896c7189c3148b628e7b1d6c39e41a38a8a068a7dec07701253eee06c811e8bbb14242ee4fb98812029c2e98dfc96f71024208840f16f53ede04589d69d8f097407a467d8b12173233cc6790a2619f22f4cec71d9217a476241b98ad606e27a5c3371e953ed61a984cd099e0dca3a5c7c50e953ece100820903be02527d8c07701293ebe0a880949f5b10b430f4fab8ed21eee3e487ba9f5301dc05c4fa784ae03d27d2c18703be00827d1c0150a453e862ac837b869a0dea7cfc34d00aa0df23dec7b70f793e7611b83029f37010c07b4f99830a159c2914f978ace016c0da496d92da24ec312893492db189c314896c9f2b1d9c3bf4f7580263dd27c9c1dd04451f3e3e787878f8a1e1a7c8c55b0b090d861a5836086ef0d341bb47678f8e1d9a7c7c4a109660f7a7c5c6b91f153e361a5852906c13e2e30b84b49f13193c363409b81b203da04bc0970012026a7c3c4d306ce0f7a7c2c149066204140b24f8382920ccc05481668ddf160c20e860e8793192c31c852287870f0c24783c888cf119c37787269f032fac3668bee9eff2db45f586d517e11b2626b86c881fb1adc36386c90c2a14ec29140f981f2002c07e46e9830600dc2a1826703411b9e00286e90dcd0e1e03383869efb1e8c388c7c50e210e1e1aa84690ad20e1a7bdc185051e06da7bcc5350b093dde0b4811f1eeb006405c4f73847e0c0a7b8c6490d5d3dbe11b829a9337248c4ec808b13353db606c81229ed70d4c0c1804500410f5e29e83d706e51d963ce87649ed305a405e4f6781b60c0a7abc1691ead02060a880809ecb022404589988f271edc3c94f6380fa02e27b0c5650ada08927afcac10d9e2b0a7aec33706913d6e1fc8f598de21ca27abc0b9003204727aac5890bb53d4e2b581b69ea306140dc4f4f81be04727a6c0d902393d2e0ee82289e93134c2274f478ad23d161aa83869e870d542b683869e8306142b681b89e7f133c20d83de9e7b0c741a4477b8fae1dea79dc6150ca51d1e26783de8deb1bd43a347db8f821f6a79cc4d106463cde35b86c88ebf1f243af478f8ada06da3c5c7d70f151df638487a08de31bc43be47358f9a1cd2377c6ef0f1d3cd63b2879d0e593cce18e8f188f231d7c3e487909e631d0c3e2871a9e5f1d7c3e487b29e5b05340a880b89e571d0c3e287ce9e53158c2ed4f2783ba0892792c5070ced3c8e28985190bb53c8628385090bb53c7e38f87d29e3b158c33b4f1b830e06241814f1983ba081278bc3ad09693c5600480b89e271bc438380ce8e331d54384c7cd0e311bce37987088e831f343a04f1186ae0d6425a4f0f862e132c7804f0d884e119a785c2550ded3c2611b86f783ba0c8418145e3828e132c0ac45e18dee1e2c23340bf8bc214442f140bd817a004405f47598dea1d6239fc7d70e7d3c1e06c80209e0b10ac22847cb8f9a1f2a781c05701711c8e3eb87228e3f1bcc38f4f01828e021c0ad8eff819e2a6e38c87cd0e05248e77f8a9b0112248a77fc087011a256a77ec3ab07b9) (q (ReplayFast.packedGroup 6 0x41a61d784b4a0cf1c2438750658a7a41760ff904d83c217126c1c5190b8933366668d83038e368a822c7070e513c1e02f8f06a07f037401050218cb2194c11b90209f1b10f47c640ab80c202aa812c5190cb13c060208f00a03b0c0c807c619048108762a28045043940262a2804506e5401e120850b0341142628c85090cb109b6020826d1b09401613381a09f970f147abc7750ea13c0629c8e9784ca068274ac53106c11f3629887cc9d270eac2ca4e91846e0a72724c16900be3ea2723c56d03693916277817c9b0f00dc0cf4d858a8606826bfc49908dd30761908f18983714e40cf47c188720d8a3dbc0371e111ec6019879c8df700dc101421d9fb606d40d0821d033d18262a281a081af15140cf402981ae01cc014834d204a013a1f3c03703350f8602b83ad806e01c2105c3e1093a0f9a06ac5bb0c1102ae10f87b680a70cf414e40018002376a027c0532039000e31985228003035402d8e7d04c23b1c06a87c100b609842b081b504160e641c98e7d1c8a0fbc02880030156013c0008d8100e60ee40168f568003016c2b081b5041609841f7804f00a21bec1d68d65183630741bc87690ed61d7c37f80ad025a00046a68fcb1b0a04cc6be86a704d206dc1a382d08df701441f78073005a02b472386ff08be1dac1bc404f80a21ec4027900506f102ae0018e4500a239f41f780d50f82016c1308561036a082c74883ef00a239243b586ff015a01cc82e40039c8a014473e83ef01aa1f0402d82610ac206d410583991fc60a5c0018d811d2e01cc2ab9008800701441f78d7f0df63eec0af800301561bfc016876b1fae361a37dcf0100a20fbc039802d015a1bec37f84390ed63f5c7094d7f80a235fc7498073200e3f5a748ce951d223602780cd7d02723532748d00f00e6401a722c7c1072639ea3d8ce9108be39120fdc1fb0f0316343d846fb80e60ee437d477f866a0d2220ac02d077210543c0877f0ebe1d9c78050358be23a127d0c23704dd3d0e1ce8039205d39c62b581b4809f39146bf804f207d02c60f28522815f14ec35940038162000c05747c181aa016c3e090349c930144807837908be39224b0c44b06e51f5e28885c48f83035402d8f428f6301e40f345f785423cbc2ba40d59bb60354736435d8c92113206ac5f70732419473e90450ed21d7c06a8e7f1cf2390c3d88ec7025a04cc01982611c1e39dc0088013012a03d407b83b104d210d4743852d06b91ec68328e7d01aa390c73f845f07de25822fbd0651cfa41143b387b10ab23a0406a8e43038639dc3e08ec7006609840088e7f1d020dd473e839d0fae17dc74183db01291f0673f90651cfa3a041ba80d51c86070c73b839d0f821f5e34686951d123a1c7fa8e708f8300e422f90450ece1ec43b687930ab20fbc2fb8e830a7a13cc7d084890762413206ad0450ed2060402883ef069a01648218ec70fae35ec0af80731f76047c70780d50f8141967368e7d1cf60e4c02e838d04c239fc02e8e811cf235ec2a786991d021f143af87b30a5215d42f890491d09418e7908f90a0c3156c29985fd0b09417e0198261002202527d0cfa11f2a104a82ec3ad12c1416e29a855d0d42161282cc4eb09f53e263b387b11f11415e0af905589de05d2829c5290ae92cde52b8105166d4146791867ea09f1344361504d886a0dca2fbc5250bee15d2825c0591f7541262b28f44a08f057c0b9503d84d211327e3c74f0e2d3f1634e8e769f4f133422746fb815a1bec1af4e479c8e39146b283ef00a201cc1dc8f579eae02b23e2c02d0f893e3629683629f1317ec2ba4e719cfe04b47074d799cfe118474447b9894613ea3c1c55d0d42404a3b0c7b91ced1bf63c1876089fb1cac24b43ad9aca117c6c04081875a0202055c3ef00a21f5c05582970ac206d410580b10dfa1bfc3af876b06f613f42ab8e931b0e1f361dc8360815701441f78d791ce21f3403980ab1eaf1bf437f875f0ed63c061b084fd06f53b1e0628d7a8faf0144822876b0dfe02ac0398d7a8f9b35e41dc8e708f8b0ee47c647c38d66185435847c180521b9a3dcce81038639b23dbc56703691ebe18a8f008f5b00ec81e47a780be3d5a3cec05700e11e6e1a98fc68f330d047e240db81b63e9a3bbc0db1d8d1d6e35b8f8882b3051c0ac4161829205820b3c14902cd1b0635a86c0832705fc0c9415b828e056a0aec14702b905560a3815482af051c0ab435d86960d721afc34b06bd0d961a5836482cb05240b241638292058a1bec34d06f90de61a6837886ff0d341bf472b8eb61caa390c75b0e411c2e3ad870a8ea71e9c3bb47158f4e1c52376c7530dd900163ce80048eeb1ee43ba47338f721cca383c7b90e0d1d0e3e287428e631f1439846f98f9a1be2375c7cd0dd51dc63e687708e9f1f5c3a740758fae01d23a4c7d70e911e5e3db87c28f071f043c145058f5e14123cac7ad0a09125e3cd84968ea31e6424b474f8f2a125a37cc797092d0b8e3a882e28dd71d3c17140758df201d2002c6eb00091bb63768004a08b156402a83ef06f5403e028900ea087016413041a38306068a7d6c6b91f593e8602a8fa08d931adc3644f8389ce3e0a1ebc35307ad3dee0328f7a81cb053c072461f8d72187a0f3c18703cd06d60c281b4836706140d943af86ae0eba0d0c183034106760c1819c833f060c0cf41b1830a) (ReplayFast.packedGroup 6 0x30f661e812d18da06fc65c4c3d98a206fc61e437f86fe31da890c03501ed40162a19004a23f0dd41d1493192360234498511d85fa0bac0a88095012e00f4100511b829e05440c28069004144661dc8952a20f3f8c2b084a9095e01a488351178cc601a42b69106a22b019414781b0a227306c4d251118aea3cbc3e2510f92ea254436e897ea21b089405e4cb387e60fbc6594e4780d2391a885c755068544264918906943b05340b949a598de07146494993829a05d2373c015002e156c87f43b5876a1d3a1bfc12d187d0216015804905fa12a417984af029a307c4c98c330186300c02c805b00ba315c6378223190e323c23681810ab2117c0428101943a029c52b4085869a01cc05280a306fe26943b48101010a1b9a4c9c05700be264c60151079fda11bc7a247cf81da1f3a2efc5890bbd44160a7815106a600e4010510389f605d2880c6330c3d05de27d814d02ed05e627d834902f143fe29982f9095e162483085230d4e1a9430f50fd8c661b1a87dc6a70b0943e62b285da9ffb14642e64f6b80861972449c5891f3100ae01587cd85d60bcc0a6834902e51d9e1a98355074500ae0158c93029e05343b3811f023a0a3c1498c6f112612bc254846b06aa053c0a8802103063ff23b3cc8f029e054462b87670f9a0d4c7b58021030a31ba3e6c7cd207b053c25084af01ee40f407a4f6b8056324c0a781511ed63ff60df8c688ecf1d9c6474893837e0714634803718051d9e62b8767006a1f360968c408ecf315c0988c028ebb07340e58c7f1d2e31a21f2cc69037e31ba060c071074100ae60f84b3029e12840a880c1005600841a98c8307ca322c1ef83b9191e322c25484a109f613cc44943e582a2053c060802b00420d941f285330c0616141cd8c03191e10f409d8c7e887b323c1aa8c8706a6320c25484a1095e1a9c3528c9f089a328c235843708ba22ea015c02b191d049e32086c6805710f4601802b0726321a015c43d1806307c0c18c690056049c3ae839919061f341cd8c8a824f061463780550ab2060c634814f029a1d9c0278fd706fa315c6518459024e0a4c0dd8c7e887b060c6348185037a31ba1b2c14f02a23ff2060c3e5183e0d9421e80c11805201e16381728183180c060838f190e3cb40268c3300e6030c7aa8c3305fa0bcc64d8229202206d41088c6e81830bf4179855b0ac2157c64d8c6f044a321c0258807018230cc7c7c0730422404221ec43d1906307c6458f8f0772322c64784a9094213ec2798b94952b157c1cf4365887a0d9464748458a2217321b2cc83006e31a4298803518820bac17e81ff183e12842578439089e0e6c6458f8f07720d944e9808712a910f60228039008631a4601843d1881201e0a8814d0186211221ec1c7037a31fc6378fe318ae04b464743e5900e0f9464180391806010c21e43e5983e325c40383e503d631a4295c0370082300c21ecc41026e323a1f2c4a109660d6c1f28c1f192e0ef440382eb05fa081429580370082300c620843d026a31fa21ec43d1882099c54a8a7e887b31041ad84a1095e327c22a843c8a571284259835b07ca307c64b83bd0a56201c17582fd040a31a41b28c03008e43e46018c69038e31fa87cc14d037a31bc85b899398ae04c4647436598d2264c0118035188203a40c9872d0eca0d940758992952b03a44c9443d887a2a52060c151029a0302422c0c11865201e17582fd040a12cc0a784a102a2325c60f884518d2201c1f190f907c9201e63481eb029e054440383bb077a322c64190f986a600840c28c6f072e43de0de8c02908b307c64b82eb05fa0814259814f094205440c18f6b00420f9464183bd108a204c04387e6900f053c0a88843108a00823f0c845100e02243f050f5820e058a3adc4d506461d6a10ec56d00d208720cec267033943ce046815a8b4f169c2d98522a1e30d641aa846ca1df0ffc25d808d02b641b486f50ed8a7a14ec22650eb89da19bc08c846ea1d31aec2c784b4a1cf12fc83e50e581e6192422950e38222045c01050e183c608a286fc4bb215543762d885a50a45436e31d864d0a45436603780d2a1af13745b550d58a26141c32c50d3874e0e7c2af8f448f5312fc868470b8e161ea216bc57907020e720fac4ab094a11ba0f7c1f505ae07ba868c315010e056a7f7c5ff1fdd1f3e261862d0d821f3c86650cf8b160eba866c42708f6110a24ac5190cb50ece24a83b3088108ae3108442844f08ac1788226a197165c79b50c98b6e0f72863c4270e9d43162688f36a18715ac0d950c18c5a094285fc31f1e6d42f624d846ea17701840d850b98d8e3cdc812c53b204a172285bc28f00ca3d3285ac53f033942ce39d871f02b942c62408442a15f075c0f850ad85b60942855c3a9078942a632186c6a14f124422150a5800a1e52851c5b50b52148a84bc325212d428611b8272a13f12941f1509d864a426e26886c6a1331d2c393509789a2420a84ac5670365424e0308228a12306f4750508f8e421e22846c1ff211714fc0d05089885611b2843c3a907f5421603080209b07142c6c150838b723cda828c56320a142062b18674a0ff165c1e2507d81d20562795cf2b04a141ee24983c4a0f3168c501424582160a020f9c24503e541de7ab83bea0eb41b41e0507381de0572838d067027941be1e2906d8eea1c72835c5430339))) (q (q (ReplayFast.packedGroup 6 0xd040be46f7867e1bda83ec5b520f93c3623d8f0ca30319bc08c829ca2ff0414140517d800e06c27a0d0c31e8206c40328470a2eb039c8ba517b84ce08028bcc32322d145de2dc8c56a2eb020c0aa5173a04605528b8c5630cfd45be204916e975b100c5d6516fa23202948a44f119e2203f259fcadd034e2cfa8b6c6db17d53bfe0448efea2d7102406751698b6e1b228b3c5bb0401459618588d2a2c70cb488c5161870611c276bc3bd1dad457e24c909ea2bb1aec0f08302a2b30c840cb864704e143ce8798ab6a2933c4c39450a5819e1756379873a87d329ec86289a68473456454442358666059a119c14f04721bda0d5c0b5229101d66f190bb1d310096053832f03ae0c5c35a81470996021c3d790c50e2e1c7439f874d0e0e1ce41098215046608d406581f103da15540d585d507d2168401280752149456e39c871ca2b343144e040d5883a035275bceb30d7e3ada8abc0650369455623d8bc8a237134c88d50ff898e168c87f515383ba44f28a8c5890401453e0418c32a29b0da4892514b85ee0ba417e80b0a29302cc010423b8476187a8a3c27104e601040cf5145898e132c4eb5143847200828a0c3210dee3c6c11d8522a27f449400380391e8a0e9289ec225226608a289dc1e3045944e601f83a681633c6c0588302983700f460d51379672029c564513580c23fb2899c0611fb544c62c1860ca25f08ec181512d93d6234c5c15107847609d256ac3031e3607842914a598642441a50fca5915aa029450f4a598146029c52c512ba06e0e92894c0391e11449e01f8372a24b0e9c1ce805d1e89448e02d81b09e170774190806b1e1607fa88dc36707b9446605284e702cd44360ca8202a20f0804882c2550605081e12a8206a207029c20180d0a1ff022c87dc4032155424e2d190929d27078474950f78e12234a0b0c10502c143d619e8302a1e743144ff50ef8da22fba86fc10d09ca0592862c4cb21a142c6334866d0a45424e04581f08ea71d4c39d4053846e014a83ec32120f942162019010a0fb065c81ec1dd0401405e03780d0a023022c86c448f8bae176429143b3891e0eca801c31521dd3ffe25c90b09f47158487d47cf86261f3a7c7c3ff21bd3e3627290f48f830c4483e414b80be405a017c02f0f8101d60a580749d2b0c5464d4c578646315a619c319186532e60188e94833b150c0ce4cb3805e3e32653c53903411d762a0875c99470d5488d40d7808a035a64fc31f2189068e02281a2993713248794c938992408c8794c8f898603ac18c8158991719a433685a6990f133c20f84fa99070c241a14c7f898a4342469c4c911a531de324845088cf119c0b24c6f82ce41140684c6d89ca041c0b24c578c861b1261ec225045201dc8424c338996056a60fc45d1ba528fe2648089019e1c0438187230ee241ec0b349618b861b22469c08902b51f362738f5b02c51d7602189608dcf00c429883628b0f335c6f581c51bbd15466ed8ddf037a335a297c107021628fa092c14f02a2049221ec58921f10dfe0308fa885f3005c7d141798b8a02442e3417781da03ac47b4125830600f4010406b992e00a60358029134a05dc0bf802b00ca04920bbcc93039631a2014c029180504960358c571926072c634853f02fe00ac003875d02523102035c7cd00d605dc299812502fe00ac00381a1095212bc3528a1d058619e41c1846c80d705dc0358ca282ef00a4092817f180600ac032806700be10f43738c9b005601240428c6f183e30cc10880732022321a035cc57024a05fc015802905fa0bcc0a681770abe15842ad910d00d505de092817f0056001c60d85330342005c014818309520be4257846f02f23c0437382670c3e148c2d48585058a0b24297817700c60dfc13e8c8708c62d120bbc02b09521284035838f02ed14be17e82f300c208a40d941798a6604940bf802b000e068400b80291806060c17e82f305f212bc14e8179087a01840d982290b12148c31b861e887b31bc0e08c7e82f30bcc254853305d612840a685850c0605e20bfc03d187904960148c030052314463481c718fe10f409282fd05e60a448498fec824b12a421e8c9b1fc6315c0bf8561030a14cc17c84af1946441c6368551190e11d464f861f069a118c309852f0d06049221ec561030a418421e90fe824b049446985870a4531b66518fe318ae12a425786a7191e11bc2308ffe98a331bc87b8c68987b14fc0fe819e805300a425484a1029a0e6c88143e598b631140968ca68053324c01483e518de070c63f43e580b60f92014c02907ca016462b43e584c200aa0c0c6a5200500a60148033000e00aa014cc3d00523144038805b07ca1b9c299805d00b6015c0a8818118da1a942ae85851f5e16ec0494c51987a31dc882818518a131de02d8c5098db12a407f84af08ea0bcc17e8223191630cc6438c6f1936328c659821108c62b4a628c39907cb0f946494c3d80520bf4179853f0dd206840cf826503fa00ac02b805b044630f46288c6d0b7602fa636c4a1095e11448044c518056015c02d8c3300ba00ac0248085183e321c6378f8f193530f60fe8181896612841ef802b00ae01740428c8b1866307c6418c8707de4462014c39700e20e6c1c8804900ae016c81e837f187a14fc0cf81fd005231440968cb8805306042a78c33183e323c64380291881) (ReplayFast.packedGroup 6 0x2b740378ab70eb6264c1a282c306461adc59f84d70d921b1c2d582590606079c3c08009002201ec0d880712356069c5a54b3f812e2cfc7dbc0871f6d2cfe6639123239a36246a881a7167e03ac4e04add934e29ec56e806f01d631fc83391dea42327fc0758bcc9e4b18547928652848b1984122520f886212d2906c72724171c440a05181867a4602904c33d0535481e0338122a1df43bc5b647d1862e07c43e886c0a1eb08dc87a476589ca11ec3b25205898e166c360514784e214fc8a3512d8e4e2b96388813c842b27fc0be802f240a2b9419182150eb61b14363859709ae44b455b5205805e29ec0438ae5064608543ad86c515ba165c63f871d0e7207bc0c5827105de0d22896c315010e075c8969203a2b607c2572cae513fd47ce156834295cb2b940be51c780be0472572cbf115ca0c6c10a831923e6021c0eb90c50e3a1ce40f6818b04e208dc8e35201858201bc0a251c7828e1ad418c91f3010e075c86287170e3a1ce40f6818b04e208bc3a6832f238d47fe01f8fbca3fb13b40b751fb8b061aca8b6d16d16d9085610a817ca3f3001c7de4447898a03ac2428446842b347410a833906360d228fbc4d307b947d60438c7f0e3a1c1c03780caa3270b040a14d1d93fe47cc8c98bf1010e01bc8cd4a6d89da04640b74a1f8ad219da10ad1f315ca193c18d8d1d143e29b44ff80a303ae0c540438beb179a131463f87af0e2e1c7439f8739042a17b40f84a1f93fe45a468e81d7062a021c89687170e3a1cfc383873903da287c10981bd019544b618a8c7f225947ce0178ab6a3e315ac33b51efa2b607b28f6c1c91d41470639091c0a3d7021c8cd4d1d866629b24fecab5010e27f268cc9ff010e2ada685cd191a16072468e51e98d62194a8f3c4a30932113a8f2c4ad093e113a8f1c71d0e7207ba8f0c71d010e075c39c81eca3bf2b745718485028945b68b68beea3bb12448edc7850885476620180a7019d00be017817c88cf198421384e508cd475654d80d2a30f419c0a25137898a461a848d1371d0242446945137a26e07140e58e6ca3970cc463751b1898a0c2c8c3c0eb02b145ee02b805b04452fa60618d208e5b2fa45e389f9056212140bdc4c5028a419c0ab402f82f6472c396802e9d371adc1908a590402128413386ca8e5b077419b86b7064225848bd85970b723c2c0ba833705863a6c3968567230d1cb60ee8223016a1cb274dc1dd066e08947a580610e5b0984211806f17d62dec692402f8e5a02fc8e5832102f6258439682c3005e42ec0d891230022001c04a8423174f01bc8d8402fa3964754190899302f6258439682c30d6e07a41218e9b237a05d4572806f23b22e9c003802f169547668e28b4a974f01c402b8ba7168e2ce42118fb8a37b0c8412a91bc9d3705ec19091cb12c20b0c0f482430d8a45ec572826703be080c7d98033000e3a6a89bcd0d037e345a74dc0bb0aa23a6c89b472da3960b0c0bd8321048616e48b491bf0d8a45ec31d8267030e077c0f082031f6600cc00780070a4606c40f491d90ab602ec2c3872d226d47662bc9196a3af03ac86651d5868a472a8bdc32122f61b128e9c5150a36176a8c7c321032a463a8e8c06f19b233240628d32a39f2f2407589faa39b400401a801301ed472e19091c982ea0ce41a451bf864219342df86c4a37315842c24eb58366425489185611a5a3ad40e68ed2a36f00440d851978b72181a837c55d232e19da51fc40f147d175e044815682f7175c837833702f546be18c88d29c97392c39345e38632178a837c17d0bae0d142eb833520de06940d990bb2246158419a8339143e46ba31bc42f0cce18dc11d506f8bae0cd419c8b4b20de29b457281a70146377a837c5d7067202f23b2c42708cd175e2eb918316d9175e0ba87650bae46dc16182c917e2461c2b385611f02181c30685970b760ff48a28bb113fe2e541d48319011241bc4695187829a07747bd91331fb644f40b780172372461c253858914b1461e8c38f988baf175c0ba51b9800e00441908197040207fc2e080948baf1d940a68f2717e246dc1648f8111b6235c2eb4765a30646e43b28b6d0586448c0d88065237e2d2c536806f020a33d28dfc1b100ca42ec891816f09da2d2c5ef806f021633d2725c71102851d968c18b6d23720b0c3b28e4b16962b9403781a7238a015c50f8dde9c970b0c5a58ae5174f01bc0d391c500b2015c725816f1bbe042c27680a7174d1d965f891b90eca05d274dc06f005d1d9616191bf169607a4121872d80de2b94017c1a7238a39b480080711c2a008c01c8e9b0a62064c3968765005e3a7a8e3c06f226e466a8e2c1a71a2d470e300839ea3831f5436051bf829a0c840ca826704aa01c40378c05237646f60fc8302a37734bc35f8d2aa37305f48dbc321069146d660291b39902073464a51b199ae331c0628d24a35f335c03a81cd1bd546b602c811ca357345c6ef80c31b1146a66408c71038230128d3c7091865469617b81fea34703448d0c7070e25464e8c98ae4a33f015c0388009016d46763df8f08a33730cc54d80caa333423c86651978a161612838c31920e2178a12dc25b060546563a48716a327029c5d8519180b2048a8c7c03303fd463602d8e70a31708a411185672313016c7ed45d7a0fa175c2ec848f230f1ae48a051859b26349c0618de8a307)) (q (ReplayFast.packedGroup 6 0xd400980fa8e0b44b40b246f38cde047a0e9c70503de1cdc39d87310de6074c2fd90d88e0b17d42fc81d30e0a436291ac31f21330cd484c523384623eda918c31f024d48be18382509e573cac912522d8cce48ae217846aa453199c33590a285f710c407282fb096945fe07690cc8e971c9c3a5917ea44f075c18786eaa2ff08c4155917ea44b0c4c36052238a263f4211cc23904a148862ea81f0a4331d04128521785560942908c66f0d5943f619290fca4170c9418151f983fe16248fac53f0b893ede1888fb71b41478600c801301750a061558280a39f18a45e54f319e621f028e5c303031608bc8e0c31101d2083e10787c0a37700ec07a4075862236847988074a33718742188240a27716e439686c4a26708fc14d4f538d623d4c359512f8032002c04a50f380320252126c2ab049927ae07689ea92c30c944b050df840a07842f250c186720b341a45099858e0d22093c4d5024d0fee1d4840307f53ede07789fa9f03006c00680929e93132487d4f038b2e42fa64dcf3102a916f618f86c68007135c36486c70b5616f40014a6d8abe148a4cbc6410d851f4600380ba8e8b027438ac33d14d90b8e857915b19350b860528f8c849f482c38d42398e2a1d120f6c6210d550096012800505c6009400287d103da01bc4cb82b9031a08e20f6c0250fa20fa438d87430e3a1ce418982b9156e0634043824f05c207b275ac53f168d31f60ee8f1917d308045e3c03d194d1c1639887049693072c7584b47806e068259fc06f14f703a483849fd8a6a161428986548e3f14e410142e396420ae44fe42399a420f9c73b4025804a0cd479e4025804a05f203ac0ef2181009659f8005063a01d459f831d000a00944da89c1132e0aa40c68e7720d642d475b4025967e0c7401282e9060a0b9400282e30e3e2a2411c818d010e1c7439c81ed05c22d1c5f4471f967e0b941748025063a0b8c00282a900de3484074886d1c350fa626587c0849f063453d86bf049d0b8e0028a85010e2f1c6c68fc31f6e39dc00380331a3a34840e581bd1d623a642b09132804b05f459f8005063a009403acb2116920aa44fe4025967e0c740028025136a269c4e08997065e0aa40eb8c7d05c5009659f831d178e051c182802500ea2b24544871f047101d61f4832f00e9368618884c501de05624fecb21156a27f40c68d8d1f8639da6cac03501e9361619890de9907141c32a40df81be09025f4c31317d2431253dc08723c64312304c0450c110fa60028ac514f6269c1f48231062606345f4c0e9041f1c6c3a1824c80eb069c17180751d32083c75a486da00200d400980f490d7043427282812132059238fc18d23c100960028b2110d621b44da8af5004a2b12171c3130d6a08c4171871f21e52f1e0028b46804b2a140128b0a968f0abc15c8af4967f47240be4ab181121e524fdcf3104a11f4e3e9871f0f8127e6005801300e11f460028b228c8b1914291479589960c648e08c328e5b0814100864d807a36121eac01b001a02521b8c35906a611320f3cd8d17d2378a002c00502f900be69285fb1a51001601780050eb60c8c0f386c709ae1e520f3c02f000a1d6c0f3806f06e1079e8978005064619340f3802f0fa20b0c04b8781007e1b241ea872d08ae3e8c1d0472da25e0b24002802f0fa21e0455841e7805e1f4489782c3000a079c19b83231f6e1cb459f86c68e5b00bc0f3912f066e0b0c7db87d1059200143ad872d0c9a09a44fc857313f63e8c68c8d9493f727ec89787d105920014558c64d04ce2f1c7c8909093f700bc89782c3000a1d6c0f383371f6e01b41b8cd1906e127e64fd91cf1aa11cb65588b4713f2021c3964bc783ce089c04e80050eb600bc55b8bcd23ea27fa5d6cd9f0d3236825c7c00701ed2dee139804104e12cfe26b8b3f084636445bd8bad171d2ec6830843d07411cb64fc806f178e03ac39648d5a3f23ea23e8c005064645a43ad802f0f2b025c59f806f06e3331c8e692111aa103ce1b880f31e911c6638c8c828b4314542b1913b004116661c083a488531c1c86c43f1813a47f21f5cf8117e1001690c800505860b1456e4005800a05f20d4c4e7014a10248e5418f844a089c0f18f02800b2fc490c8345000a0bdc0f3802f1a3201bc4ff90f323361c7404e87071a3a088c069800700b60ff47db8ba6800b2fc490c834705920d144c982a500090286215809f86ce3d22002c02f156e0c5c68c806f242e3c6c18181d521e61c7439c81f10b2e1afc04f88db0009027e8dd87811b3100167c0802f1a320c5c35a81e70c42235446c8b4b13fe43cc0a384cb23361c5c38e87d10e0e1ccc39c8bb10b2e16642d080d303da028404f83fd07d60fc40c7860b0c1e1d3c2b8853503a2123c0d486110c7a1e545e684290009485e90b8c04a43f061c0c28224a43b3acc73b81eb1b190dfe114837f0449486e02b8fa8a43344bc0be4fe78d763f9a90bc78118414856215921389a60d9c22651df814a10248a490e0822b14cc2c285110b8d043e08a810f004146ae68e8065044544be0f390ef86363d72870c33122313ef635c912e9a3b34741144fb79f7a024c00881e321c234761118ab38ace3f6a4fdcab3010e27ea5dfc32321512cfe7db899701122a6256ed0ef17e11e0613080330022024a10ac485177d079e0be802f042a0a941648d1d0eb6) (ReplayFast.packedGroup 6 0x22ee17c860e8ff30fbc5bf437585f2183c64285e706ea32542a685ed8a5244421bac2f907ba14fc02483750ff217b40e28c948ff31a0463c868f0d3631ec7018c728bdb32546388c0503861a3c64086e91941105602883ef018a10521bac6b9114a224a024cc9d05f20f7464283ed009217b464c86bb0d6e47d2024c2f907ba32143fc88bb190a05fc02483b91841012664282f9192a14a41ba83a111860d843af8048918705fc0168c2080930fb42a9876906f601241d648bb85f20f7464286050ff30fb435d86b9030614e43fc853907da1aec35b85790b8a32642f6c3b70bda2df23fcc8b70a451a5e13391e50cb50be617c837507461a5c1368c430d2e1ba4640813919211a5e6508c91095a127c2268375094e1a5c07f845f08da321421b8bc48d2f1edc62c44b1806e09944fc80fa86e3010474b42f98a721a5c17c87f9095a127c22684a706ea197c2358c85192212c465042f9894e0dd4256865f08d614e435d86b9093e060c2bd852305f200740078ca706e23214648845d117610e421b8c4304da328234bcbc10d2e01b465286a511860a5c8d448c398ba04ec64846978a72127c25681830ff2113464288c3194a1aec35c84a70d6e157433b86750a4616148788603052632ec34b8cbe9187165c256849f0a721fe422686bb0d72129c35b8183194a157433b86750a4643c41498c9119421a5e21b88bd11861a5c75b47f98d721adc13691e50ca51f9e3fc859b0fcd2f061cd8c04896310dc342845d17810f76258849f07be05fc1ee5293992a29b60c1853914d9496e35d86b906aa496a2f8c5f119394a462b58674a51f1ae450f4e038d721adc1338e0280e73dd40a5404b8096030c1fa807294db1aec35c835514d9313e09d8135189d317662e8131195132ae346869f19554a3635d86b903060d4c2a2852298eb15342a78c74a5170b247ae495d92ba25e42d1895892bb167c2ce895c8a5b10dc2968630a51303ac1279136a50f16ec30550a986461344854464d820a3e14155920c8423099c32640ad87560f8a039c073042202b2942c66f02393e7e2ac8f9e832704bc73340318062064a85ac18d216912ae255849d08994a0e19980a309c231ba940c4e9211149fe26687b9089949f6269844c971f004c5c7527b82ae1df427a4fd5899e3f5427d5279863e1b127f0c4b909ba3f848665277899a3c12103c32105ee081a93ac5e31fd20592939c7c11fd231b2938c5b7132d494e18f916891fb12fc25c890124a623f44829271120e48c436f88faa4e312fc47e86d9120923f625f92530972240447e85b7132e241c25b90bf0dba23ea937c57b0739056618881588baf13242eb4f7f864a3dfa8a2c4bd22893e8e29a8fa2a1cf0c4487350e585fa01ac2cb82eb040942e626890b8987b487c61e503f8cde11aa1b8c64906e243941ae903f08a549b600c80f6a4d70c9c18152699a4a06f474e52678a820dca932c4e11231498e1968c6ca4c301947dd4235814608d292fcac3235e267292ec011000e024a92dc56d0a4514f61ed853ca4b30a5c23540dd81ba03da92bd0911a1e32546029255838a31c203dc07b0605494e25e84bf121123f625f84bb11f943d60a690f4a4a312fc3d74fcd8a763f342e651278a6a14e41385105939e2d5c04489509dc3120c4f94bc3890611f45e1427d9cb63b8413e8ea6a1db19847354ffd897e12ec25c89d299270c546494ed79cfe3a7c0de8d269d53142c7fe49838112260a746c50f0a3a17326c3c53f1b0d2116283884493b712f425f84bb13b539d687685cc95ab0c8456a4e6f897a12fc25c89f09a6f3b5c76e4d138e123a5229ec53d224d262e04580871315343e12f91049a17344c69b8d0f037e072c6854d379a2607340e18d0a9a1f343c0e28e6e9a27344c69b81bb038e342a69bcea9037a34da689ce8d1cea0704689524f85ee0ba413a4ea1a49e3a6475081cd1a2d493e9278d2903863482927c1c503823ac28a1cf1b22860c0a5c3c4bd097612e45c3524da48e349c09a8e20a497394c69381291c41492623e848709062f02923ceaf1a4204dc70d51e39be634d40618d9e8c8b18d4322451f8a3e143432c499789aa265a85ac08d0b3e478c74a42e3811a167c1714fc381ae42d47e1820a9e071284781806aa48b13541e486c68bbb3e442ad85dca48711fc083920d18d949063148fb6a39f14ec24a85c485070c0c14182229c97041c725474b86621d2a701c5430ca91cee39d91cf16411cee313873a9beb37d4349869d1c0537d66f986911be948fe22f8de49e2b015c78a47d180121f4291cc009000e02e251fc333014628fa839c24106053dfe2df863f0d89346673f86991d012fae30d824090d70cc44354bcd89aa3cda5b6c31116d92e5610b82a296db131483943eb9e12390a012c175000a2c8c0128b6d060e34645f589ff07d63dfa012cd1917d6001459189ff062200941f5c96124722e52012c02507d60a944ff8bf109960014591831106720b1c5a580e9167e1f0411880ff02161c6c8e0807517be1d0c0c58bcd09da10ac128816f08de11b431086a5226a018c8489001071a114a68cc00516462adc5f58d1903a7063403782b903a548f604491d511a548ee0518c6ea473022420788d3085310a438e49eb81d227aa91bc67308e144b62768fc88e77189458a4737a0d642d43624731a002)))) (q (q (q (ReplayFast.packedGroup 6 0x1354865451b8052236c44d802911b620ac41287e707fa48c428d88c9090612fc43a451b904a315c28d8bbe904b1f9c1fe802911b61ffc42d882510aa22be25f88ae90b700a446d87ff0fce0ff425e882b10b622be86880870851207e1618e908ec31d8440f81bb23d922962c186b0913723ac36c88e290a349a473e42ed85da0bfc02481fe903f3a640df8eb0803b007401488da8767109c07583b30e9d180644d881f10a2400c45740c1863a0b248e4401d818222943ff840d0c02003c00e882b012a02246c848998636226243ac8b7105621d426f8c4e86af232424183568ecf120c1ac4601a3a618046064357902622943ff88b71056232426f8c7a86ab01c43b34353831a35ea060d1d3083a474c1aa8017001e0d4c1ab88f111d6160c0604c9d81463732640c8eb11e31b3c478451b8a36143464085c89933137c27a4c9581d6175a171c31505c5324602482ff05da0802644c31f0691059e8a48166990b167c8014c8189ae171a63dc08906b131e609a8e0c98eb12fc6274c438636310a3f5c0e91c110fd61fa840508221faa639d13701d6461a5e6cd130f41147e1928c2d0b722f3428f4863864a3cda420c3411c891df624184f50efa44da405c86310823a544054c5d8de21e9427a4c5381da1932627c4f50efa439a625c33324e5310e16483489873042c9444c37855e063411891c0986b03a40a04813897e12ec4094c2f866648ea616c3250b721b12610c32521050d5e26b8356982f368484784428ecf160c3b34c15a4c6041c9064c11880242aa604c4d517c316e485f48ad8b7240f244cc2c30efd20de18d8836911b135c5df4837846e0b0c139481d846e0b0c3f9c33505311dee2c1860e87f70fec3bd87168d2f168c80143f58fe6101c456435981d649ea014c69700510d5e1ab8353219100a61fa87e709a20d6417580291e6d0d6635b835887eb30341fa87e786aa0d4c604839e87eb146c28683f5083617121fac51b0a2a176c00b800f07ea0d640a68f2d192e106c7d7839b0fce1fcc44c8837103a02245f08c148fcf003c7d780171e5a1f9c2f58c2f1872030c60843f5883622dc28d85150bb6238c1aa8017003a23c4452859b196232f41fa86d5186e22340b880b8981b0d4c1aa83a31813005c0078070980f01bc6614bfb89d211aa5f0c0a5115914962928ebe978313a42364b9f866e3e4a536c4d1118713a427d48bb88c635ba3fcc8e30da623c21acc35706b213e427b84b48f8f0c6c945469786aa005c0078353084201c41cf463188b61d3a309c08920e917de26f88b68be31c6c3c384408b7b00cc89c45259d9e118c729443b8a9614a434685f685130a2481543f38b12163411442f58a0e14442e4421da3863e4206ac4d10b790116022804919460872024c0d5191a17c4024843b07e60bd41368524896319ac235404988760fcc02482f504da0e54258443b87e6012430482f504ce09b4624843b0be30e5c0244525839a04e45fd44b18272314a21dc137180d0fce024860905ea099c654826d072e313c60643dd8d1e0fca17ac04901ae0bd42a28371093e12b422883dc87e717d43e343dda0120f4c17f82ed07a2081217ac049072a0e5c8da40d587e6012494682f501aa15ac29242f9870211aa06ac2f901aa012430483f30ae20bd47b8928d07ba15c41fe84a7095a32442f88cab0a4a15b4235860d17c10f7617a83f300924a342b3852485f30f7425842f581aa0bd40248545093e12b437482f887bb0bd41c6804881ab01242a2843b0d760d4c35c8f99193a0bd406a83ed07b903561f980490a8a402421d86bb06a61ae47cc85f101ae15c406a8bb689633224652845d192110ee02490090a8a0bd41c683f30ae2035c25885f101aa32246388c9d1922070c1f68c81173e1ba41b88ca10876310a258cc9100921514946856307e612c43188c4306e21492258c0490a8a0bd41c6928d0ac60fcc2b8860904861ae435b8613096118c6024854505ea0fcc2b886b90d6e10ec65086138dd247a2292cc81038631c2258cca10a4e1a546448c71194a01543098fd71f5618c21f9c2f500920e6464a42f587e60bd49498c8885eb0fcc64481830092151492d857105e90fce35d804906a61ae42a284b11f324a342b083fd0c1a325464e85f107e512c62588c05192a46a47808c43026e3242258c57100920bd617a860887e70fb45db43dd80920e3402283f307b90f8632486b2860311b433c42f986e2114217ac2ff06020bd492b91b480930f84036804914da0be41fe83a687c301246028375806e410217cc2f90093012464442f9a526323425883750bea15c402482f919120e448da42f985f21a5c1ba85250092302465a83e10ebe1ecc65786950aea152c63a902d196d12c60248c890ff212c492a47f98ae246ca34bc6b90d6e150c13686968963129c256911687c30124656849f095a1ba465a8cb318961134258437580920dd464443dd8f3a30d21baca6d192a060c1ba925b0a7e32621bacc71038a0be61c88c048093012417c8c8c8093321417c83dd0d761ae40c1804906ea14e42ad852307c232641db88a487c31aec35b85fd0b890dd6642837507720f840bf8c2087c332141ba83b719310dd664a837500920f8435d82ff05ea176c05f856704450dd602482f907ba0dd445d817f185a1fe460b83e1815631c40e283e11809) (ReplayFast.packedGroup 6 0x7c006820d01ea05c40c2801503121bac08f87dd04fa200441a83d510620b1c3f943d582161faa13ec7fb003e00540b886eb023e145c006801b01723d14038827d068a0d1c163887f020a0f5420d80950056316478d43d5873e2e9c1b383d48fdf1084898427d801a005400f8171023e01c413e818503121fca13ec517030a148433f887f020a0aac13e8e0b026e33da3eec01f002a1bac08f800d00361f8c4178869020e02e443280a51ba6370409b807119a11bae26684e908561bac27d8389089d1bae2748015003e4224942878e87a327ec2f142798c420942106c20d11da05cc13c888909d60a6e46284cd10861fb213cc20d0a1e003400f8521086a196c07d832702e609e414d87ef103221c400680150c5a0f4437587dc903321bc65d88210fea232c188847b101f01bc639480d88f630e214dc20d064e05cc13c829b101a18b4438480d841a0c9c0b9827910de32ec410887d062246c41949022853721c443f8cb7104d09e621a8861101e221c14d84c50c5a1c6c3c390cd110a1fbc43b8279101308c403a47ef830a062419e81190cde0a8a3f6c6d511bd1bae037807119e10f466d087090eaa0c4415a8fb705b60d0a193c0eb01da2022106c871001a007c07a83d102be0c9c37587ef01d21adc0c3818907ca1fb44068c1902e60c7c1818335068a083443c480d810e0224423896111211fbe188815f0d6e061c0c480ef0fde31340b9831f06060cd41a2820d10fd1fbe1f2815f09a21adc89b847b0e2e1c8c0b9831f193e1fbc27484fb0a3a143c0c381830836108442f47ef82be061c00a818900361fbc05c88a7014a4464618926a864f13443208451064e1ee2375c3d102be007c00680f510e2134428e850f030e060c1f2880d102e03b4375847b103213a427d81730836108418f8c9f10bf07fc2e4480da46205ca375c6b7030e06246268173063e0c0c19a8345041a20321e8c8270dd61fea193c3d1064d1bae00f800d01ea1bac438432789a2190422883270946210e21084fa8dd71bac1f281870306217c043808910860c940ff485f801a005403883e501d2301a375c3e509a2258437584eb105b106c27d43d1932e19041e884528dd720b407480871aa10f96006801b012625841ea43278a3a143c0938997064a1722179c4d1190e107c2db909e8537203c6d08882848f03540b9420d84de21c44138187048e062400f800d04de03d415780e918920c0c188814704620054179829b064e061470b8c47067e05b442e8dc5041a1bac88542f385e60ce444442f3802a007c14dc11d1c16041441d427985560ab44304247801a005400f814d04de03d414d811d05e6091c417810518b630ec09c8c5e848f007c00a814d053604741f281850306217c1238c5504f2319a42fcc3f04f230ea179c01f002a053414d811d001a09bc07a880d10be03a46228c3b0266313214dc2f3029a061400a801f03120a6a137c00d003e06240c1827104de192407b4cbd909e201641f862710a51bce41f80e910090a6e14c86f3053532ee43782b5110d0a061188280996f0a9c9194cb58802421a4aec55f203524860458089133924764ae891d1242166c492482b845220ac1114cb3995e3472658c229243e06aa657c011000e0252656c24f0bc5119e23c846699571ad426186f887f70fec4694ca99c42382422f8e1c994b0ea420187070eea1bc406683c107f201b41ad911e8a6b14d479d4ca38e160342650c6290885322e218811108dd3206270823498db021c90187a8980b43346028c6c98f7121415f928898e311447b5844c987b134427484fb0c82147c1c4908882cb48340b24c1786461b1a606c4c501de305a3b2c1070ec930163c3872680ef1534829400f80ee00ec0074ad581ae361c10548f1864a43f47bf8f370b5a148a475c5631e6e162407e48e38b121594291415b81962a6c0ad48db8b061aa2464c0a50752100c3e6478f89d21e3a007c00f1e0d22f60078ad4916f003c8a1489b801e4912322c00f0c89043e007810e9127003c9144003801e000a0d5c00f035521d600791408163003c058485b801e452a42ac00f187921260078c8a9057003c4494825801e428a247c00f091d207e00790b09027003c871480b801e43722d3c00f0b4d1ffe00790da8ff3003c7d247e7801e3e621e4c00f079103f600780fc8a47003c2914021801e00823f0c2c51edd1eae738829d03610c0625384ad251e0c0224fc6b9093e1adc25686550b9e150422746018ac246222fbc04918e231ac0de8c048a3f10ac226451b81d6055a28ac18d03dd0496007812500550fd600587aa86af2d5c36e8b9a86ab0d541ab8db1076e36921abc3bb077a3b9a1aacef11b760ee4774402989062ab2007c02902fa0fd400783550052236c3fc889b246225841ab43f5801e00a41fa88da8a1b0cd440f401d85863dba00bc3371e4d003e007850d0a36147c16481a1002e01c428a8355063a426400e8f510b06424228fc355063a00a48e4401d86aa0c7484c801d0a2a0cdc8a9451b8052236c64083550052003c2dc925324f2147c18e8fb304ce47221aac35510550d6686c870b09e90d5628d8017001e0d5401488250a36494c18f86010052236c3f383fd104a146c92988130bee1ffc27a87a10e1243443f08c4f06b2202c3ad88488bef17dc46d460191b6121c24188bd0c02)) (q (ReplayFast.packedGroup 6 0x5ba433c6cf16ed21960ee82e7047a080478c803d003521860ee872c84270cbc0d3821285031f048ca82808e771cec58f8bc90c5a2fb242fc6a70aba0a4c7f5485d807643cc07b485b8b763cca42bc08b03ae4294290475383ae43fc3a9852090a70b2491880f88383070469a81bd1d1507060dd81c11a21213e73981c71d4d003629d858b0041000e0068002904f0034413400f801a003a424c00d11c5209600688ea903f00344784813801a226a322c00d0c89043e006810e9017003444945a1801a16820d5c00d03551a4e00686928fff0034424479b801a2092247c00d091d1bae006881e8b4f00344094523801a202a1e4c00d0b4d061600687fe830700343cd40fd801a0f2205bc00d01f9008600685228037003401040159fee1b1a006c00d0dd6006c0c1801504c2061405b831d06920cd4157887e8dd71bac00d484d825a04e4726484b825a04dc67a418789d23d120c1c1870306403405b48479d1e34e40de8eaa85670acc649432789d2321a00dc32700362222193c32711ad1fee2668842801b00343fd4327864e22220c2c1850306171a41fc0d70082114a41dc45724b1000e18f8002906b18342c4860e8a8b15141b848318cd208fc14e482f894a128c7c39175013d209e26a8641132e16c42d286c70d520b9c2bb8fad0a45208626383a9092d2066643881789d605ca402c41b23ed1fd600580070245082e101860904151fce71481291a690836203820c88cf0cc4233451b898a146a37bc14d0ded1fb626688c28fd713b464547df863a3d7200ec3350039147e266851e8fbb00ec32e40318a6200c2282c2f10a091e6629c8b468eaf061492d47198b5e3a4a379c04918d51a4e35b8f1085070cec14145a18ad61682315c31f2171091615882448c4701248de4521862e424a28bc0491a1d141617f885a87cb08fc30f429f8d6e482a14cc3251159007e0448298801b003400f420d814e4942006c00d0a0a05d20b6c31111a5007e0be800d801a22241f28516801b083400683230f320034191829f212e0d041f2820d0306209c42b8871010e06341688d7c801b0d041f2820d0d6e287478d8341001a00540b98071067a05b400f82cf03cd0a7e106829e8a3b3bfc8b2420da152083228bc18703060c7c0ff80b68a0b053435b87dc853f237c36d88e685333204051914884df03a4656418981d20ae483840998c56188c282401f857e0ab443d401b8d2623b4106801f04de0c8442b820d003e09bc190829909d2209c006801b0daa237c64388a101323a342d1808d057a368a00fc693041a0b140c4865f0532209c185829f09961b5400f88df0c421924353851d0e421f5436085970842183a0c4c1890532209c28b8693041a0b1400f864904d21a9c0c28183118a03ac71f8e19037e384a28bc1890d260a7e152882706160834162887d06520a7c1a143d5a17a13ea14fc20d053213a441387550eae1c2438883d50856192493b846f01ce03fc09e806f0fe9062614c88270d26083416286a311da007e15284e9001a007c3f6887f190e0ca414f88a101ee324c0c4885687ab46c445f429f899a108446141898312060c80a429b884e303214cc2bd0d2608344138517030a005400f852103120a7c32f867f058a09bc1728321053203fc08f88ed119e215c1ea829b09c622ca1eac0870ff50a6e46784eb18661c5c3c58f0d05350a7e349820d053e209c1ea832111da0834467887f02161bcc838806f0ff51bce0c4818301ce03ac13a864911890f56349820d053e209c476887f10ae1fec194871921890a7e0c282c507aa0a7a349c8ed0da2239a233c10d08cd14768d888c48a1f121494443278dae23b20f5c407193102de19381eb066e0cd419c8015003e02dc41d432783d60cd443f40b7823a041442e8015003602dc64e87fa83d707ac0c2800d002a01c42fb41eb801a061c00a8189003607ac18f830300d600ac2cb86c9013107ae0f58187002a06241a3869283d71f7c0f5851d109a214c18d8327109e0834369884a864f0c6c28785210d02201432a83268a3b147418d850f0a42160c32a884f197a0c9a28ec18503061d82193c31b107e0c9c37982bb1c5d07ae3f587df0a3a06140c187610636165c7c081eb07320e6c2c1820b0fe623742cf889c8fe7168c2ce88948d270c0c7c0802a83d7143c29081830caa07ac2cb8183243a1afc34988e483d736640f58e868fd714743ef834710ae003400d87f301261faa3f9c185030607ac3f947eb830a060c6c48cc7037a35ea3efc18703121fac181451d80d63c6c28e87de90033a1c75281bd1a5d1f8e0c68e108fbf200418d83470fc6060c0c287df031a1fce6868e77038239b22e3ce771a4206f474c451d80d63c6c28e850f0fe6171c746841d001a006c0498185030620041a388171af636240dd8d8c902f06140c188510192348468681bb1a2d2006006801500e11fce0c281831d063a8c1a381bb1d651fae00680150036024c01547dd86720c7c78d43d5830a005400f8189023e48240914327801a007c07a427d814a45aa106c27d003e003410680f5030a00540c183d510ce1f8c19386eb00e201bc6748ce303763392375c00d002a1baa1eac27d001a083400a83d50dd70d141a38071030a061c0c4818318a217dc18143d5803e003407a86eb102e0c9c1ea46eb81d20f5615c8e1a84fb) (ReplayFast.packedGroup 6 0x28c06787010e061c8c3b8907b046902665ef8be70c262f7c5f3859501322f9c28189710dc627dc3e38b1d21ce1c743ba8971097a2eac26f8c4f09062f142c18109171a022487f8ca521f62abc04e8597063a3d2c5cf8f33213217646578fda821310741b3860d0bb2449204ccbe702ea0264081c50317cd026637a831d12e218bc19c834921320a9416f84bd0d6a233457089f7163a2d140a3831921ce03a4037832f034e08c438b871d0e3641c48e0874d0e921ccc3a18109020606440ec81db04fe074412886ed0a96026237ac97115c227dc557820d17551b8e2038baa8c5f0ce462146138dae2daa2e8cbe70b2b1b4c5f145038d9e2f92240c5bb0ddd10fe051833300de31ba1fbc10516850efe286926100390d463cd8864869f139c1a741ed83da1b021a7c5d301523e0c7ac8cb4869b1d2c7c2419b833641ac41f434b8c92485216fc3bf11d20b7c1a785d10a060fdc41484bf0b2a494c451834b217e135421f834d11690d3e2ca83bf11d20b7c1fb850324a6120424388a3069649e485f862109aa231c1a8887d232e21cc2bc8184869720a416f84bf06960d3c2cb85b90c2512062408595877e1f9416f44818a22146428183f724a6148c93c90bf0c42127426a859503c20d441df88e9087f0b7c24088c686a320a416f84bf06960d4445188c710b210fc8478e948a0723bc1df82df0d9e23a227ec31f102511162bf860e87ef0efc16f888b0dba23a21dfc82905be12fc44283bf11de1ad41fb82c910e61f04074871b0f1a1c4427888790ff90fde44283bf088a231c47784fd06720fdc79e885889fb1ad441482df097e20f4270878d09fa039c07488730a03192441b43f78ffa0efc47782df0d6a20a425f814706a20d3c862871707ee1d3a222c3bf105223bc22287890e42323a222c3bf11de1ad4414844501d61e32222c2df105213c43fb43bf910a20a416f84bf063e48c41df871d0e361dd43c388c70a02140c45184d7177e1b1c43986210889140e41482df08161f343fe4501910a48c41df88c70e361e1c35e86f50d0220a416f84bf0a060d2c1a885010dc61f643dd87730c5e200c21f4773918e0b7c4018880877f221491888c7110a20a416f84bf06960d3c6d0887318ae0b245df86430b2e135c4518e9510b216e47bf85ad11c2102c1df87730f0e221c23b86ad10fe2342443c82905be1fde07587f6910b1bd44454883847e440237ac2df0dbe1b5c37a488185be20a46d080ef0e361e1c3fb461390b202343098e948deb1bd441482df097e0d2c1a788ef11c213544cb875b24e230842cb887311462164873808d0c27184c38e46f58dea231a413c997104e16c42d2887f8cd6199c01046f585be20a424186f48f1b20a40a38351069e1e3216fc2df11b121f641483510ea120e62c58f36888b20a41a5835101de1112223d08f088d20ce2308ee4905b13b42d3816e904707840ef9068895712ac1ef48038906231a27ec351069e20f4440814909fa3e123fbc34b06a212e4220434d89be0ffc1a643f789be22d21a6c34d069e31741fb47e591c21b6447447cd86960d3c04484c907811e362f184cb1f8d0fe62748fc8878f30f43208c7085e70c2c15a90230f810b7e3fe882905e60b7c210841b07f10b7e16f878d10060f1c3c687cd10451e361e382f306820b7c3c6883909a220423c6c3c709d61e3440d87f68f1b13ac40d878c87f31f941fc88a28f1b13ac1e384fb099e133444f878d1181206e26884fa9023205c27d47cd89a241623a8c62918191bd61a58351098a03ac2f891b08de31d6437a90ad06851196384914e878f1ff441484650de2132c179834b06a20d3c46388a30112459438e871b01d61dd43c384450d7e0f1a378c2df099e416441e44658ffa20a426684fb05be13ac23246138eea0f1a24bd08f226d119618c84cb028e1ad41a8834f09b61d3c38b882f235e20ca179c2df111605c441e42df8c26106c1fe846505e61ff40a4881b1116228c40882df193e165c24b88288c27119417987fd09a20d341a7888b09f622d427480a511a2041c46487cd1146102492988e087f30d2c1a791650992184a179c8b5065a1ff4273881b08ca0d341a780a522321c9439487090de21d441fc88a30812238464391690b6e0bcc25283232236020c414887316da231a40dc34d069e0ff440888b50ffa02947ad91188fd349748694751869a0d3c20183f88e573d5c1e0449786a20d3c26480891f951196477846507fa106c408875088cb23bc23284cb105111963f488ef08ca133427d88d1116a136c35a814906a20d3c24b872b10fa3e32232c6b502920d441a784651172206c2618c8f0e2e1d3c27388a888cb231c272814906a20d3c23d8cab08c91fc602e82608fd313a427d84b70fda23bc35a814906a20d3c408874f0e2e231c64788288f1b03ac25b834b069e02242eb871d0eea0f0420188b088cb1e3423247e58fd21fc444b84090fc91fc620184010fe11fa644788ab081e1fa240ac4cf1059204627388b48ea31d4426584c710211d4635a814906a20d3c24b87510e421bc443f888f0fd246bc40a487f869a0d3c1fc887d814a1ff2232c351069a041c232487b89da422243cc06f0572051243bc31b1f3921c643880a70146296a438cad7014a2882433cadd10ce1b5c36e8bf890cf2b744338b7890df07dc28b48698356))) (q (q (ReplayFast.packedGroup 6 0x239e45184ed11c21fac4738169114202445d34b478d7222e464844b1893612642584a2f8cd61a8c5a3484f873a2d8c1d241c1945e07044274b6d895e27525b1c03924cd2d1e2df86c49687485438c864496273c24234903295ff1c543f34ae183ba0c748468f3295bb0eb40ff4ad788560dca569d24d248e04ec09c8ce68faf141c3eb4ad18e2a05d254bc4af141d2a0e0b481748d5f403c5f586ae94c3053c7b34a39a0ba080a29ecf41017a160c2f3868108b22e1c46f853d14de0ff41c8839714722b7c51284e110b22b1a51cca391d7e3aec74f8ecd1f3e3f3c03b4a39890613c4530843f1bbe069c51c4a6f8c1a20d42f2453d8a7a0ff403785871a4e298624184f115be10fc52ac0a714a914f63078ba70a7a0e9a52ece211d5e04ac7294a2f8382346a3fbc31d145d1f9e19b831d1e962e7c3fb8f231e423f9c3f34a5b826e387a3fbc33703ba34747a580130fed28ee43f86b0945f07743ef81ff143a0dc2510d17b04c12876102853f03fd283e256919b060527ee0528ada93ab10bc8cd8995a2ba00824bec87f17d645724bcc0a7014629724bbc23101d2485a3bec4bf0ef925b636f897a92c7258c36f86d717ed2166076848310b213d24b1cb730da62de24accb730db22dda4a9c42b06b924e64e78b79220a30ca478c39d00720e922bbc60d0c1615dc3cd48ef870215ba476c6470afa1aca475c7bf013523a64af83ff12d119462b4855d07490dbe328836e91cf10ac23580671f9123962438b9a91c70e04258483981d62e22349c8390d25238689688a38cd6228a46fc5130a0e19ac32d86a891bb2d5404489cc91b300f47d848bf92da22fa46bc5b9132d2346186830b1415082e048820a917f22fc4b548cf829e483a153c2a710112286450808f003523360bb890101d224d2202c8cd080a0ffc4ac48cd92c6102c4a948cb8146029456848a7a446229c2f24895912a2982463c8c715fa2dd43168b60918f2d8c57f862515f52316241896e9187137c4b448c1893635fa45fc97d0c5a24e245cc5c10b5e0082450c8a1003522d66538609074522ce2088407081a2df212dc04904b522c63fc829e915b15ec2c080209157101c2068b7e90d30cfc43448a9885e11ba453c24122b9228e215864510fe0dbe1b7927c8b4f045c0b485a711431fe4040489f803210c4834489d890e120c5eb489b83ba07fa44bc79b192122563168625145d224e449897d0db225e2449c6d30d9e25da448c89114ea1b6453848918da61b3c537488f94e61b4c53c488b92fe1b3c4c0488993021b4c4bd488783fe080c299904c90fb254436b8980901f018c00d4153a0aa25c4409888704fe2f8426a8881063e21f44fb889901f20ce41a482a509de08544b08e21111202240a9880f1701222613f8813110e2f8426a888109de08544b889611b2632bc130806f1a4d21f6443827f10262f8426a887c910f22044304885a3420512440c81304fe48d413f8813246221f64b8896113ee21f45e28b4501d6120c037851b055e461a43ec9f701122e32439c2890ee60896247822481f7004c00380fa90c32f9436c8be290b33df443c4215a49208545ed4843891e182a409c17302fa13ac409827f09a2210a409c81317c520fe15a80e922e50ade15b8c7f24821c2416d910a9053021c8b7481392e209fc0be881316d620a4854896113ee2abc04381d3163920f620d8367073d204e5f1881316d620a636d8be490272f8c13f817d16d625c45c690a9102620a416e82db13ee2c748b280e9056a1c7438d87390e86200c9178aaf0c424272414c9f710522c72093c325024d20de3839010905313241794819864a16e44308c2c90270c2c18389b29007022c2cf81f08b7f16fc2d680208ffb2dac36f8be28fef3c8c120401f881a007a3f2ccaf1f5108d67919072820308d408047cd8f9a022c04489948f9b2a5c04389d488cb1b4c012427f97ce056c1a0809908ca206413f47738d723dca232c15b12e2026423286d1171a2eac4fb8be5098e459404483a908061c74383877507820d6c069806d0842160c1d3474b83be043a232c15b04ff1b545f14191811206420adc09912e22dac4fb83190ee609fc0b8841f02b61f942328a6b155e431438b871b0e461d0c5f2874b11322eac58e87cd223203a415d90ac88cb05c420f87e509961f1c2c186ef0fde11942d98717091e1c8c3e182c70e9628ec5078c3714591f9618e85bb03ba216c3078201010602446198ca714d61c5c44c87230e951f363138b1c8f7740ec08f41ed8c1e165c3ff81ec88cb132c3e090c51505056e3b9809904fe05c44b889f70632132c2328a6b155e2b84043815a88cb107c0b8831d0b76182c307855b14d617942c887bb040a1194392427f813227dc13f897102e229ac5f18bab014a10243e6831d21322d143ecc06f03511f3626587af155d1eee5708f8317551e360828b448ee72e3404c89f712e246bc044871d0e0e05c45358bab014a100c03780cc82b7028c037815a8e972d148708baa8deb0c7484c43fb89ce02941fd46ed81d203ac58946e3898618b491245958f8e0c742dd81dd10b62fa4307454b867e05ba290c4210ef5140e0eb852084670cfc0a685bb0642077483e8c1d1f7a3244048848f046632c216fc331020a03ac93a427f97c61b345f242358146029456941db873a07662b491248323) (ReplayFast.packedGroup 6 0x2eec0a180a72345180e0ca896107b2391427786030ff316ec3fc81748c0706c40378cd7014e180a428c1b111220bdc94147f9863a13b419c871502de14f486081171142024488646079bd2031c69341b3836642542b086068e3f4854050826901e91bee2e98bf48c0709d45dd42f7880e10445da86cf176509d636c86cf17ed081e5cd8bf9235e28220cac4ef032a05d20d8cae915cd06565ef8e45032a0f6418e84ed06720d2438f81b102d2081444c90bb20520bdc20682750fa23ec437d8603071e15fc2bc820708da10bc64888bc8df74244311860685ef01bc59991c5159d09d6305862310a1081618e83390692430429e87d11f6208143038ca71f6508162da908b132a07fc17b87f900c20a8a0c5c18b12f21b3c59591c1141506c638f8e45063a0ce41a484ed17be06541ec871502de045c86081b118763c241d690010df6463c618859705ee09d4310820511c6121c4728a0915622fe2102c57907261e6c102922a9877391419c84ed02de045c38a81b107b201bc61d84871a4d30ee57791c5169d30c635b8c2d232e46fc31d82590af222f260ecca50e391c7e27788b308461c7c8148a3980de349238fc3d91c8a13bc21188b3063a0ce41a484ed17be1c540b790c1022e06c460e8261075a39f4603871f1d8628e43ad889c983b2e9c437885095af349472881291c3d288e3698bf8932b19c4339899492f32ca48e08a088cef25e456c80a51445177e53986d914ed081633b8feb220d06561ec8e45063a06543e88fb1040a156c83090de840b39140ca80bd0fa202fc277831d15063ec481484ed15ae22642ef85ff040a3ecc0f081a10a0e17922efc0bf14de158c2ef4ad789de391418e83d9032a02f43e88fb1150602fc81484ed23c230742ef85ff040a1fe403184708bbf02fc3078a6f0b6a159423a8ad7074106665ce86cf1735039650e8203033203920cac1950ab6177c5ef8e45063a17940f08201040a2f1c3db8e45067241523dbcc91063a29641a4419589de2b441ec8e4509de02fc60e81951862417c61d85ff04061edc2384c3b863a47240ba834509da40dc0b7419589de05d41ec84ef1c8a0c748e482cd17be425419c81950c4642420cace45067213b40b781170a7a0f64277831d23920b345ef9095192229643fc8195212130c61c8856514dd307678e85631fa130366ed8deb037e377a603ce9d037e3b125f5c1e122a12bb619a877295d31b3c36c8ae886a30d4436786d917a12b9e57686d315cd2fa679b86c509aa43521a8cbd50da62f3a0d6c1ad06a2049418148d983ba0c7446c4be7827233aa5efc06b010a2f6e2cb911c86a308fc0d78350979306b45cf4ba397122c6c0b689f294c718a45314995850e26525c3c4df16fb12fc3b3471f8a661c7a5b1c3810aba11c2072c2f701ca1fe237dd0430df63c225a1c07d219d2cd60528dfe95ff1c548be882c945f2e740b68b2a889f00e401a844e93f7016402e908887cb10bc1f241b9837211b21f2c67107c927564de8b090112146c4de48e18f7e32bc47043d99c8a13bc1ec87eb02e925f60b785d91ef523be3d3846e8fd70c740ee90990f8e0cdc0a68a0f09da002c3f587a708de120440588d99e66236410047eb89da0cdc5cf883b02dd002e18e81dd0f8e0cdc0a68a0f09da2bfc3d3846f08da19ac89e8f21087a25f4100800b03410f66722831d09de47241ec8f7f1c8a0c7416488df0fd62f842dc8c2d0936126439686330d4e11ac0f080210aca181a3f5ce45063a0f6446f90991e820b244b084ef1166108c3f586a70d8e126c24c88c108d60e4c3d38b628fd70f64722831d11be1aa431980bf09de42647a082c91efe05d4722831d029a0ce43f5900f22ba23bc01048e39cfe3a7c0df8ecc91bf199c51743d99c8a0c7427783d92391136626c88a3814627ea26cca5f014e28921ecc3d91c8a13bc16484d902ea16a62158583063a42640a684ed067214f447188a3114d14f600c800b23c220b226cc3d91c8a12042c182c9063a426427788df0a7a13640a684ed067216a46488607114e17942c788ce8b5316a42da880b0f36275435486b90c3212d418181df075d229e453860691cf2fa410248a38b52202c32286a887b3391418e84ef07b247222d3c84f0d650f66722831d213213bc7a085a7017e108c45183d902e9228e38c92151686228c35388ee87b3391418e833909de169c21180bf0e320b2484c88e723c21f4481487a707b21a941c7847087b313b40a688df168e0f641d183830ff22c4e1818a0f17d611ba473ce45067213b40a684ef0b4e108c164831d213205bc08881171142024447386a50b0215ec1c789d508d5239e27785a70846391418e90991e820b2446f88e707220eb491688b90405239e8c2858700de120c56f91c5014e2cd2470d0f30239169e2778175017e2c4c38c85a70856027c4738f9711c1169e722831d067202fc589871921323d041648b8116fa237c5a383d9074e40a42d34b81880e10445db45a7817e3b0c2418adf17a63ee43698ba287b313b40a6836906d6275443f83d90fd6169c2374b1389de05d44598e45063a42647a082c906722c4c5bec4ed029a1a942c0857b13aa11ac237839302d22d8e5d38bc710a12c4e722831d067213b484c8f4105922d8c814816f022e2c4c82183ad0d52080c29d8a3896c722cc1d3860910a1)) (q (ReplayFast.packedGroup 6 0x7ce722905715761c2c3a2800b10ee2ae438e873911be07cc1068503177907ce0eb8147130224644a38339065e07cc621893c91bf002c55d892710ee160c46f485789be2a8a3a2c00b15a2282c4ce890b13221d1442b4ad1801621dc55c871d0e0e1ce456883152022002c43b898115bb168c8574ad1858e285c55fd18105ce426255dc00b11163d7c4ed8429811610342148e94957330cc74a8ac29563281436c8a0895072d3436c8b4e94b32c9c36c8b2891df165c4774a23972e1b4c5ce474d9d2a023490141f3862e168c35a8e95011a1c5c38e87950e9a1ce40f94a2194422aec36c8abe94431b4c3678ab884eb09d45118bf4942b2d443678b4e941f2ca43678b2a93b728243678a0a9307120c03782af12fb0c546394979a022344c3814977831a3532495c48311c50ebe18f86b709da0ce40a6842b0eb6135479b86c7096a16941d7807d00fe1c5480e482793b6209c7fe48ef8c4249e2474c66f058e229246fc4bb1546497c26f80a7183923160458982917b121c57748b3890e2eea453c6cf17792286032811c8b27164c1d748918b36167c50a446b863e190c62b917718860b241779146837306e4235488389062f4a440c5790c1921ee15d8c34880b103420248779242242c046892690cb242c49382e312f5164e2c9830281cb136407242fb829e0bea410c6b51041180e3018f4084d70c444bb425b84d6096a428c00b1101056e35e815a905b0cd443b480586ce201240cd177103111962f3846482a7002c0a946698cd2220a29ac6a10a69202623e8fe08ff3324452c47eb867e32c23b3c31518d91c7e25f84f486570cac496470b915623a2362c6d71779191e19181850d8d17964f980ed137916a625d85a88b8b13d4385808b23b116a60468766853303ac57d423589761c0c38387710f4a0f1424984f482f32af42cd8ac2818318dc32380208017002c4b08e45018213bc0bc81750fd6222a005ce4501820c740ee8179001608d437a88992276222a11ac0c1001639142778993063a0cdc1a481dd02f208d42d48517053116a672280c1063a0cdc1a4823505990a6614c888a846b03040058e4509de264c18e833703ba1f1c50782350f4e16a47ba923915c23ea403185c5101611c22e2c33703ba0c746488201200e0c0a2d4c4ed11de202c46c42358182002c72287c702f20c742778993066e0d240ee8f4b173e34742ec80110026001c2d48ae1105a12642538ffb0606403c78285e48017391418e817900164264144400b9c8a0304277899302f20a2418e83370692077416487e700163dd491c823515c221547908f230b12090414f85c48b530cdc1648a0f1ef6115c23641ad83ba06b211ac33703ba0c747998c91046a0dfa17bc06b17b64392060c0c120a903964968919015225a2060ce4506720bdc072831d06920b240bc80c11812222a072ce4505ee0c7419c834909da03040a6842b09de14f42d4811915a211bc43d87d10ce219cc4ca838301ea1c7c7d8879b01c916a672280c105ee16a418e90c0840b121c4bf40c189de05d40bc82050182391417b8899063a0ce41ec8349111630b4134892d12de242c4a380eb034e3852060ce4509de0302102c4ef040a05d22f2d265118a24644b7893d18a6251a102c17909de264c72282f7063a1b1444589610b722fa46168509063a0ce41a48993059a046456885e504091b1672282f7067213b429e85831c8a0c7417b909906920a943628be10b72237c24d82f9114d1b160bc86c487b342ec1ec46c59302251c4b7893d1012242a2b7c56f1259195649580a912c9180e7238291051e11c217bc17905ee0a222e0c62304ce1b122d7cc071cf90bde0bc8e45063a13bc17b923112c24154211840506720d246218853119a2314719456f92d23e0c48c447593f6113c03843d98e2a46dc57f43a1870215ec0c543518e1e1c443c287a3214e13d217bc17911110a264bd86d912fd06563389132831719ac2b741799c8a13bc1ec819502f2062c1d081750b76324442d808f066e077418e814d046602d418188652181062e82a8e45032a2f7c0bc87df066e07741ec831d09da062c0b488d90b6a0a243cd848f0702005c89a847085131dcc7de82cc83170cdc7a5897d173d05e6277817509de39141ec819505ee0e8418e83370fbe06c44b082a503ba05340b4817911322bb414480171e42265432a8f9105464854848822f1cde062a144c1dd035e2d1c144417982d213b40a689610fbe0cdc0ee831d059a1edc3118fbd0b5e17040ff88b902f20d440d58431070211d21d0c7df066e3d2c5cf85671ef647f40ba43519e3a47c400b42f789de05d4722831d032a0cdc3ef81b105ee22cc277842317be07741ec88d906a20e8400b8c8d05110e86830843d07490d467228195063a0cdc3ef81b105ee236405984ef08462f7c0ee83d9059a188c0ff8095007e2ec400b913d08ae15841d041b183ba45ec0d842f79c8a065419b87df173e3d2c2b38f7b23fa41520d8c1dd14422b720cace45032a06c417b85bb083a183c3058579063a02f43e8814d067217940f08beb0f6e329a17bc1b120520f640ca89610362391418e84ef017a1f448f0833906922a0c38f835101ee120c92541b1832a0f6472284ef0ff2180c036819512c20f64722831d03620bdc42884ed067205bc1a480ff1f2e0a940508275113a) (ReplayFast.packedGroup 6 0x9c448543b588fa137425d88650e121e8438584f4864312ec5b58aaf13ee2f940468e95090e25c438e8709081a08ac3ba87a1178a13d426a849320fe42fa081cf5f020611f426e84bb111609c6206883684b70ba41a441b38366096c616862122ee049c428847d076909be316917e84b7007c82a81b304de0ffc23e90d7139e24e443e8709081a1e8438f40538642053419e82c5046e42845bd827122ba456412d86eb00a50ffe3098b6884df12ec37a833904fe310c26e847d048a242c4ac89c4848b11f4122840d1302251c49e810b04dd091623e84dd097613d41228c750f420c6487b893c848b11f426e84f518ea1e8c49d893515ed06ce82a8153048a308426a8c2d0c4206cc4e78b6501d60ffc40441b3803e13bc1228c2109aa492461686210b720c940a68339239206cc1dac4bb076a103449e896f0536242a1dac4dd09ea1e84384874b174611ac4ea41b3913221cc2e081dd040606cc82f8ed6848b12ec00f84ef10ce09fc44584dd08fa103427a879f0f421d2438489db040e0ed444c824492b3103427a87a3126b1c443be426f855609ba488c32121e922ce1618fa0912701bc8c9488385a6234a413c10b020e2442376c6ed136603b44f442d9828e109c89b851b01d60b62184c309060e2a1a3a5c93d21ce242a029c74b00a51df608581428d2f3a5455c851b0eb62ab22d4c08921b10b5620684bb00de0b5450289bd0da62164505923113e5138650482d58112034a122c8d3235e0b4c16a824516a10ed68d78a2e85b3110416c83b488d703b44044423962e48c459243af8cc2290a102c10b020e290a0f9c32d14a5007e722801f03e6002c102895f153a288c918923517122ccc4c189dc828701bc1578142840b007c0f98b9b0db22e5a00fc70b003e07cc10287c71612209c4ee83af14a625640058b33186e2a721d7d0e70e2e1c8c2708f8511d22cca102c1f300162a745cd86cf173a41541d789dd17120c543be84df16fd07ce3858e45001611ac277842303e6081491880970b5217140458d908b8b12ec50e45a9924e25ec4858c8512d1081623584ef0846222400585030116172c04b8db312f208120f9c46b09de108c00585a9012e179455888771d2a1c743ba81f30b2e3e3c5db86d9177507ce85f8db309aa167c44181f28b532884449808b0b9613bc21184bb012e36cc102859f0b463a545da8bf30e12137c2438fde88d711ac72244f195221b5c561446b8016415400f8a8310ee17141d7869712b21f1c23581f309e216a234bc4bb113a07cc4f3890b09be20da0f9c4bb1d2a07cc3848ba50f4232622e2c00b10ee22cc3e386971216282c2e289bc8d2f3a5438e8707202225a434b8980916712ec44589db1d2a1c7438487750f4224d445984f4926b12ec24984df078a168c5de45a989763a542d4871d0e0e40444a08c37126920de27a88370f492a0e82a801f001612ec4938aa3133a21dc26f8b7d155a0ebc5618f5f24be25643e3871d0e362a2c54387750e8643ec35f826a94fb26647b28b7d154d085e0a68715023220b410b881c943b21dc4ce8aad005207ca1d7c6b709da053426a83af217e169444f4959858e2afa486c2e7230123be4e786d71415140e27785029167121c5fc90ff116517162d185c491cb28442d18a7091bf23cc046890c87ff0ffc5ae48818bb222020d6c049035922f64ac86dd0dbe2fd2455c2b91f8121ce2dc8e9a90cb1f0474a8a868ea7077444d90e5143a012443945df919e006a00fc01f159e39142ef8753246212ec00f8adf090624b411589aa90af2bc43698aea8ea7007c57889ab003e002c53e85a320062b6a2efc01f159e12ec00f8e45080a002c49688bd14fa26ac045840d063e3a54115871d0e122b7c3ba87a109aa13d479b849320fd08d611a90108bab10342e2c08b2022175428a442995de1b64575440595de1b3c578401f803e12ec171c4bf13b908ae206808903e703ac5be851b0926124438e871b0eea1e1c0f942058b3e41e20f9c3c511de110a00fc00b003e2a744af81f31c8a08ac918870b1712120c102422b8016007c54e895f03e6391447288ab040b075c4ee90d10ece1c6c38485970f0e1e8485f927909ea13543108491171220e4221401f9c8a07cc10284050852002c00f92310bbe08ac77085c48457075c1718e95062a1d9c4418bd30e361df42cb80eb0f0e124411592788bbf48c40058405155a267443b885716f9007e2f28ab103ae007c2ef833905c60c543b3925117ea165c04e8487217e1c548fe84d5150603fc5e982b12511179655e86d9158110a6102800b10c908160f9800b1c8a1d4c102808b08522aec235c46b24620c7c04b89bd01f2179446f4abb9c8a07cc10284290ea6282424385c593ce103426f85c4885310a43a942058e1639140f9875312160c7c005808d1d2a025c38e871b0e121dd43c387a1040a48c4235893d119a03e446fc73712ed08164bf820509ea124c24883c50b2e42fc93c84d50c4225bc0758ffe8ea7002c493840d11be2b0491880290ea5237e0058927081a121c3a9c99d10ee1d4c8ec8aa28ea71c0c11a87090b2e146c85f84d5155907ce0f989dd03e6257c0058a9d041a2dfa0f9c00b09de07cc44485030ea6282c2328a048ea7075c17187670e8b168c5fb45039586119455e41f383e6140c4858a0b0ea6279a281c00b1339))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22bc2f247aba0c63f7411340f3885603ca086c10d21d91e9628585070cfd1e7e63c8cfe8f171c2c13f4753914e2eea367cbd90d9e2f5a3a8cfe9191d0976050825d24291d3652f85d314e51d2e1e48efc8c5f00a482a44298f562072014c029158e18bc01480530852223442b462f80521d2c563805324a618bc202474b8052210456547418a26320a30ec61d04811116044808714fd00a6222802914b211140148841141e1c2c58044658c4a26c2222c02909de1d0422284650e93258402946e788221b9a232c889164e11945954741888a1c7e24080528e17494c029444580522c4449e8a87041a26f21a5c57f229906660cc913686471074222421392c6135c38540998cc2251a014c02901320c6c029821309ae45a45df8ab084270ce462189da83af279c20380a7194607aa04cc841139e00a60eb80530052026419184d722d22efc1444099911618bc43e4029841a00a41918961111a45a42f24029814e101c10684df097e13bc3a082130e921c7c23e815301320d2c01447498f4a1cfe38390168427029c0a684ef10ce3d7c19c81530b7611f444c87b703d628540ea879f0e7e084a3a0c4ef04ea258c164831b2391075e42080530e820c8c26b89610d9245a45df85970512075c2f2474196ba2ef419c86cf18862eea386c6df164d1c2e5df89628df72abc3308a8a8dd71bec5dd408183be020236ec6dd16511b9e2038b0c83af075c3b346d98dae2caa34bcbbf09ae014a0e2c1c51bb1193689f9266892b14ec24a85cc8c87190c3268139027633ba326ce39026a3502321cedf1c5a04dc69c461381b23e6a2f0d24b109638240988ce68bab158c01045d1866249ca2e2c7f50cb916a600380f4842b16a410a45c181d613148cc45a988fe45522bec3150e99050e07481410286093a280c2f51fe100761618237224e16148dc855d003913862158c708287050c386434d9f0a0d3432687250d0a138227ac68b1d110ac608282b10a1d13863a0826a89ab079479442198606086415144bb88f64a22243c3a9090d124e86a8f78891b0c643168da11e3e481223cc42708f21d42243c4e3218d11ae17b81dd066e0c743a98aed0fca0dfc14185d9112d11468ad851488471334228440d8afa16d4307440b8c4a1b021ffc63b0a450d5e7a5837f06ad0ed60ee8337063a2f842dc8c2d09421edc3964359811a47bc74a429f8992167c0468e9520da304200ac0d5193e14ec18f84d10d6e0cdc0ee87df05ee0a7c00a817104b220ac3f28357a4722b82190ca95074d0646264819085c7041c12742d58572093a138c2ab049f0c843e04235849e1f020a1c48d0bc1026e0858107146901de03b89af01da274a03bc0e901d62c0a029c07701362e5c02986df16ad014e03b809b003e2e340298b33172e042c23e84dd13ba257c208871f02861e8a029c0770136288c5cb86d9173648c45c4801f171a11f426e84ef13ba20e40ba895f08222df463a8809010e2c243108053153908ae073850082871c440a1409b80ee0b8c04d834100ee007c36b8357171a27745ce847d061608ac58491770eb609c45c48235166508ae15a90e70e361e1c1158a9d031a470416d82f2845730b446b862122fe2e2204dc2d520aa01dc1ac809b16ad06661158716813718bc23e8077003e06644ee875b173620e444c86791666042c330809a876701bc4be409b9cd638f43fa809a86b30b5403b89dd08fa1374584870b18e90b6638d871124010b5603b801f1719093e07482bb049d091615a8307068501de4208076846b0ab461c407780ee3912115c78b1e1901de00f8077046a091425d82d505b248c41ac840b045621dc26e84f50b8a1e842cf87090ee23e3c74a89e686b348c412284bb045613741d98905081a3d941ac43b389ba12ec4bd840d09ea2f3453e422b848a12ec4fb897104562f1216cc4bb10c2179455884dd1d2a1c243d084f5081a0a2216ac01f00ee08d41229055067212ec0a984dd05b2102c36c84f50f421e9438487070766310c16a874a87670a2403784e085b3054c122833905b21a049188c4309ba12ec4bd840d076626dc42c89ec8767103425d822b18ea108a16cc15309ba12ec144840d09ea1e7c3d087090f0a2ac43e082d914b21d6c5e9423580ee12ec00f85d109ba11f411a84f50f4a1c1c0d985a911110c86074824e848b11f424187fd10c248c45e24235881a22220d9ca050da6282a081c47d18e901de0d9810320aa391411a831f0c5e1cdc04b9231097601dc23e84dd10ee091420684f50f421c244328ba310b226f2122c0f9119a249c4bb893c80ef025c19c831f2462007c4b8840d0f9a01bc62186810bce03e439b86ed1ab2330c6a683970722160c6ad8d551aae357424186e71e5e01da11ac01f04fe137423e8877064208d423e84dd09760914505890b133a103427a87a10ee243fc4f3432190ee0b1c19082358f8e0ecc55c8a0b121626742d1840d04690ece25d871d0e121ce43d084f5081a2604493892d062e2b72190c8770642282c485899d137a168c2ea43218976219438487a109ea10344c089270b06168c3ca86210d6509c6191864318ae0b1411b91468207007c0d98103064211f426e801f020612ec43b8097076a1d6c6148c2704e211f426e84bb0d2e1c5c38d87090f0e1e8427a840d076625ba1dac4dd08fa12ec1da8271933a) (ReplayFast.packedGroup 6 0x2a1a0f5c01f1379075e36e8b0083ab036c00f800b0db1036e00580db0e92075206dc10901b6007c373810903ae1c74383801f137a2a1c04390d883af007c4de87a9150d075606d801f0da5036e385800b003e283c084805320ae06cc0a68029137a073c20384df03aa2a1c3ef885b01b6020c5be8b1a83ab007c0e78109080e22bc4de41cf803e2c420d9c01f1465042600f893c82070f2420e83e280eb0ad4378401f89de05f40848075020648c418f801f0366014c0a9896109ae2ab436384830c4221e425c870f06a21c242088159133106ce08180752462054c12180f9063e090c0f48737031a383a0a9c0e901da27ca084c075020648c418f82431216233402990e712c2135c38d89270d8e1d0c1874103803e06cc82b888f0672439c38d871101d212fc00f888900de0ae443c813d09e611f407f827f02a647f4281809d0f5d01d600f8ab1003e09d418f80530512007c36489610b2e179404384510f51007e722870b003e0754081801f05f221f420384df0f6d007e08481cf0206090c2778e6f00ea075c13f8153003e08342c1841d1f86183444081eb03da24ac4f941ed880a1c6c38881ec841b0b1c84c890d02e9075e084871f00a6090c20e8fc303ae1d9c2b58e7c83af073c20e88810212160c30682431f8601d40818e6f080a1c6c38487210e221e843ea81d703d607b62d784f301d221e20f5c21f23123f6c92e8ba683af0c4408486ef083a160c22c8103058e1ffc0f686ab178618840f58477174901d60818e6f0212073c19b890b0622014c16b82d501fe12040888075058e20c2077c08706a501d6737890b12de251c0778231055201d4107818d1249042608186cf0972222c44e80ed10f21c443d1820c820704240a9810303ae21f2081c153039e090c27787df1326040c02980db8dea0c7419b81dd10b616ec269859501220f4c648872d0606038c06d84548207040c4454109821221f447784f10f52021c38e870704e20752084c1cf021209fc00f832f07e2276a197c1cf003e0cbc1f8c1110c6a4852197cf5f0ea6439c38e87071116021c138c40721b104260848052841b07ac3a9410988b2073c10681090207276c08184070ea50836445890b11fa260418890e7020609c439083fd128e1f54163858303d9075e4778103080e07520e7ce4500a60fc44d5905524a6075c13f83f102a6083442092530672090c3b382b900de23a41ec89c504620cbc0d381cf097a20e439744bd98020f9c63243f1a0aa494c0eb827f1082439c19c80e90e361c4438e8707057201bc43c813d09e603fc1f880d083af212c4d5884b1082494c50584bd08fa01bc0eb484b9096210241cca0b10722672202d0d11b422ab2106d2531082276c202884b02a63d7c10687529097439c38d871101d211f443c48419082014a04cc09912fd210642084ef24a605f2420c2d710fa230c445890b21ce03a438d87110e8631d41fe8583108209fc4748947055609ac0a2862100da1aa43288a6e9083222c46182d718ea0ff4029887d08b209c44a382c7109625bc42089809097160c1b381db11490b5e029848305ae134c4b742d79116120c23e896f04fe107490a836705ae18d43a586449087295450d4163814a033c82281628a8f016408f44dd814a028c56c403f8402080c2a381df007e0f4c04a410389ba040a1acc6b517f10c3e3108253861e063415c825285670acc0c682dd06b11b4e59386d3165509c625f8270908318b423b427188fa09c223bc477053520e635a92268213160c0844299906e0a6236cc6d9160120de07480ed139109c608582708df3116c37c480984262c023b3c767133916ce6d08b888427084c45e401d863600721acc31506b11276252849c898713148eb43238b660c8a10ad249042909be261826e8ffb22f48b6462f863e3d7230ec62f1589038e071861c8103023c04047b78972216215bc30b056d0d4625c83508d270a344ca449d893a1a4a3d5c14f113d1d363a68a2484830904058478b96fe02944af477d8b3a2e723b3c18d13791b5e2308e508d8b266c884464790ee257a31ec5692035181e7288ec308be3af22d0ce691de6117c777434b8a0e0d2a2b5c90b080e279a1d9c6631fc60e8a0bcc17915390dbe462898b14190be65b286d717b1002e005905484bb115c8c4856b08e108ce77e85da842f4674238400b89de05f400582430f8e18ba0eac6c516b903ce3038ec2816b089c111855b0a09002e121862f09de002c05a80f30eb6219c23e8053111622644ed8233142a3d7c3fe877c81e7014c121862f016a13bc119917901e6219a088c41d11020f24191884281e3399c2318eec816b391413a80530d6e0c6c121862f067e0d240a684d70d922584363859704b20c0c0ea876681433bac2318e6080173914078878b1c8a090c317831b003e002c08880b3016a0282005ce4501e2007c92982430c5e002c079c31b1eba0a944458f5f13b61b3c44e83b281e3014c10b88608143028407980f0842f085c13a411188560cfc8fe8111022e13b40a6825d242a03cc1b78fe70c7a00842d082f88b570e94478879c842f39140a987b7042e02744048289156249442f240f181e2006a10bc4d70d6e42fc2d58647048618bc19f91fd022e085c1c087ab22551d9e1448ab10ece1792404cb8105111ff683387a88f6f054c1fe82891562)) (q (ReplayFast.packedGroup 6 0x413c0be461d851e01947ed86630c3a3f8c2cc45e98bd217ec2fc8ed08cc7198c7f18f428c4f2554242895a8c3b40647f183a5051e409a2bbc07100ba0e72214c31d18fa4184299888e846f08dc19a8428804b075400280250d2e13c437385e7049a132c313826a87a30c441e8456b863622ca28acda11e3e1b8a281c063209112f65948bd70c5a2fe225ccb2710fa2fcc3168bce88fb3a0c35f8e86834f1c340d384b8876b10342478576849b09340be407f80fe0c0a128c9210c8e140a126c2f90b3a224412684bd04a213c45f084b7185a18841da8c0924a609ac36786c70c3a022428d847d0e3a100c0538f1284d73cc413544bd9122093492983b504a21bc4385870d0e3e05b4044871d0e0e476425e424d849a13c226bc5970a290936448925304a20934378870b0c6a05b438e8707210a12f2126c89104a2494c12686d30a0605b449084c90e3a1c6c3ba874304d6188493c859721f615aa126c89124a6094412686cf1d2a1c74383908508f9093618a889124a6191c0c6824c84a3494c3b3872d0d92135c11882ab01d20c4426481590e361d0c1288621185a30dc3474891804a25ea1e0c3a908060f02447d1b9002d210e083810b146d026e421809b165d223653c86cd14ed222e503862913e1222681a8e808e831d04809487d8c4e18a45e844d58446135411340b186a202c235dc2b90d751f16593818d14211aee16086ba8dfb03b423d88788c8f191c396808d09ad191e045808709dd09960f482650c8d10661dc87c50dfa1062439cd9f1ad604c4664486790ce04dc0968cc490cf352c0988cc2909f160c21085650ac6213c46d486592f6254436a898090c321844bf484d94ba213470481331c3520de6c98d51025a35a214cc299106e26b240fcb2701d2207a430c97b0db6254242cc5cf01f2233445f8e2e90af03ac3634321869e278a0e5c3210b09071672c8d3302623b6a0dec1c519ba37840de8ddc838b071466a81bf19a507160e581c490ab208c5cb4851857a0b041578b2c90973b6476e83b91b45210e04d8105149521061c5806721a5208e56785d316fd0bf617e8822907f0aec92143c7a152134421583c690730c2c41f481f964e03b44f6481981aa18e421584e909a242fc35b84b5001a19cc1c0878e9013134460b47ff8c9249da3fec6cd17791ede1858c7a8f5311ec15a80ed18291e7e23f88928efb189c3128a808ecb2af456086cd15851d1618a90b303e11b2e01281d48b3b00140ea424d81d2326c126452b81a62a6c0aa43dd881e48f217bc2dd24410bae6af8da3027236ea16bc2d70f3e04ec09c8ce085af33dc72d81371c150a2616b828884673d54119426590ee021c4ee417982f209942cf877c84cb1d145cb4211912228342ce8a50832f2394526414f923a327c396868f0b3e1d92092c107021628f2030c41f0c1d001e1758337069201ac2cb82fd029e0bac19b800705ee439410080910f62049442a805f00c2018c29588990f8e065c1328c41042201ac2cb87a907a61edc307806b0b2e128417586cb0ffa04a463183dd18c11ff62cb84a105d61b2c60783dd18251ede25484af1f22123c236867904751ea610e87a8800f05440a680b9000e018402b8c0322263142295cc510a56314465387a9934a300a3d1c2ab046218b479547a1863a459a126c23101d20932173c2e723491dce20d881a8017002c4f5473b80161cea3b3c00b1285104e00584128ecb002c4b9475380162fb23a4c00b17251cbe0058b908e5b002c4ab46e180161b8220cc00b0831105e00584168dcb002c37244898016122238fc00b15911c3600589c08e17002c57a46f180162cc2373c00b16951b7e0058b828dbb002c5e546d980162f72369c00b15091b3e0058b048d93002c49b46c780162c5235dc00b163d1aae0058b208d2f002c591468f8016247a31ac00b151117960058ab48ad7002c54f450380162a62279c00b154913c600589fe89df002c4eb44df801626d226bc00b120512fe00589de897b002c59c44b98016269a241c00b15c511f60058b0a88ef002c5d7445580162fba228c00b156d09c68928383073908f623d8c72842709c411e82128823282c203c6d1141106be2cb85b500d606ba202c1dd23f23c620a1c2bb02850fc65c78fba8453141411443e38eca3014343924286af14cc81c43518d721aec010432f8616408c8d8430f89a2207a17cc00b17e10b5e16b8a2b0c4a28c216bc62714c503266908ead0192363216ac0c71bc50aa62fe88e68513225453a41ed83da2caa13ac68f1ded09c65fc8b770daa2fd211ec6d10d9a2dca109cb790db62fda0f6c6d116510016005800483d71b445eb41d78daa29ca0eac00b12e900960058024835732440d541cf81122e6a0d5c14d0676077418e8f3306060244047823d03562f2400d41b3972a1dca0d7c1dd06761dcc24781dd06761dcc79381af035a1e6c100410990862452054c8f30152261206dc1dd06ad02a6053898c80a702a405188fe805302a40518932803f23fc05488f48017007c00580db09de1ff44b180290dbe25b43868a050426315c25f830b172e165c46980890e3a1dd487d8bb68053007c00580db1012014a005c00b03d6014c084801f01b6075c0ea81b3005220640f6808724e2073c58d8407170d06ce82b81b28213075406d84ef221e1a5c08441ed803e) (ReplayFast.packedGroup 6 0xe3473d87ef08e517b640781c308b2000473e8e790bda35ec4048e7b0726140c4088e808bdb070c22c87cc83b339fc22f8e7b07260e346bc81c308b20762007c1c308b2000473e8e7f101239ec1c9838d0a063a0473c8e8511121a7c09c85490bda383c6bd800f1c86076c6bc48098386116400088091cfd070e73f839b1d02205c73b81c31cda04e48188e0e902f0e4473d839b104234641c88e7b1056383c01a902f1cda01541cd8e810a9a0df43b68793072e39e440b8e7e90570e6c74083911cf60e5c73c8e7f08720a843b187931a3220842444817891210d421b8816904339fc22c845f10421fbe73f845d08be1fbc7444821a04e390a40bce8704d21cc2408c8890bd9203e23f8e7e9013117c7bb8e428fe7126c5e044179f2a105a3f7c2931c851f462fd8e808f9b1ec400047bb880610044bd44139f2a104a3dcc28b04ad1d9e36d8b56808f011c00d47498cc22fd2397cf1523151cb62108a6c8e5705c40ea45778aee0e9a386c3f524ba1eea065c88501951c06074899c8dd735240998d448bab1acc35885d50c190bbe1648c4305de45642ce86df8fde47ec29085890baa22921eec31107b91b2604381d2862f0c6418b899c8d77205c0ea46a188363e1a2d1c08d0b460f120aec319098e0ea4410872b0e420d6c0ae80e71f4d1a3e3478e668d273e9c34984228bab18542ea46938ac6060a342c7cd1a8d19de18583dc8ccf16fc10140cd8112029420180cd0e021c0c39187090cab220c88c45fd9ae236ac22f8db88b7711846b645b99b2635a422f8d8e8143028477144b393e613044ee42ff8b9605e410a8d9682c7139c0b14075860e01d2107c311041d085643b8214821f3d840874237858608da17ec2ff05f9053e2cb814e869710741a5449d896612721abc5fd06ad16d6404859c8b5342a42ce4219867608620d6c33b0359164e1a888748a7b2e6c3688b9c89c32eec3688bbc891738d43648d588027004c2d4448387ea19721aac813246209fa1a6cde9247e37320e2c13906a905160a281c4849f03a41988105049e122c1a6424f857609ac1278685050111de40990bf04fd0efe33388a886470c8c292845f08ba395a1ddc41b03a90c8e727852508c23b0217cc1dd063a0b5619b83028417082c4bd42118b2612d20cbc1971f2e084416a83a3074a106c3ae42d581b20e1c03386b1058e05c408e42118d660b1c16481c0832f065c35082110cde0b540b883f485ab036444c80f4842307040b8812111d613343f6839512a5065e0cb82c705921a9c0e0c0f90b8a1334270419782e2070419b81970422310c07c42118fda0e3c3c7419787ea065a0e0c57b22ae1ab41368f970b0605c47b481c100de03940e5ccd919a606ec66a41c1817e25ec10581c1108e04ec68f81bb1a29065e06c8121077e03d20c3c211032d05b60b681ca80d315b40348186850713a446742659d5a0b54690416d82da0b5a10ac2651539082e4b485d31259080633b8655122d07866e2812d1b9d077e3758aee83970b5c3f9812d026233a20c9c1cb074d05160a2813b032506be3868b6683571b6c504416d825604cc0978cec82b30eec69b41459a7a04cc67e410fa032406c11140bb800a03e438f80e9012e09446a840b3816600f40ba40b38dea115400286f5063a1aec19a8175132647242dd92530e3e0c440748159099602cc0ef841d0646082c0a2810f00de02ea0acd25305f10516265803d0dea00142dd814d063a0cd438f86bb01660784010841d0af2183a05dc50b029a0c740d082030106055438d8711028a11fc13f84ed0d2622a201ec14d063a1c7c074816d02b21c6c38880bb0b7206ac01e8aed0f3606bc43c847f04fe0e0491b41ab8dea001407f86bb00de04f204ac47f10f500f603781df017616e42cb871f01d205b40ac871b0e221c743ba803d0dea0cd40d58145012a1cbc0448f4908ed025638f80e9000a11fc242809504fd02ee38f80e902da056438d8711007a053437a831d066a001403781ab035e04f407f80b303be051423f8485012a0854604827e812b13b429e87150fa202ec04a80f500c6015c661908901121b7a0b6c4b709961324100413d8e3e03a453d813d0e1e1c240ac816d096e08065f08748835f1bd401e806f0e3e1cbc241816d0e3a1c1c881847683570c7415291c8816732448e58200807b053437a831d066a1c7c074800503ba2bb435d81ab016601bc01e40b383ba16d40d780b3105500f60ee831d1e66324410088d920be44bc01e828301ea33a20d5c5bb03551c7e00286968e1b11fc23d8b608e1702644b846e7867e1e9c8d546e3930225fc3688950876f212c6cd83b71b3906ce30c81b280fb01f4407441f8b76107c7ea46d381d220fa367c0891e911b1e89791ba8923050424891db0e1d1a3e0398dfa8afb324c16e857c80c316ec03042758d1e1a4434182748d1f1a3c77d868b1de91a3e34486991df119061578cf68977042c15684ba8937126c3dc43d589d20f52222c44512610dbe1b788df1225091e35e85e70c82091c126464d90ce356a320c68f048f091c3f744df884205f2123c6bd0bce091c347824c8017002c42b84de8b6f193489242478d9e16dc36384d109f613ac12386410c66213c29146cf89a2327c36388108d930ef41dd8e308d8f1af42f386c708420932363c4210d1f48d40be4663a4f2))) (q (q (ReplayFast.packedGroup 6 0x3c640ff8517211504f670385fb1bf9048e12386ca81f705d419c8c4301f600dc2c1860d024615949378367001d048e2c18037106a05d419c8c4301f6048c00740fb81f6002c6a8412386ce191426984aa801f05f409e914503aa2f7c01b81230b061834307859d02d60c748e4806f029612fc27784031a4a32340db8eb5180e003a0a5c1d50dea183c2cb860d0e3e0fa439087d5244a1884354880b22e2186c7e986b905f1048e2ce8122806f108420e84df0b3a00dc091c16b063a048c16691c88247048c0ea413d8b3a179c126817509e2075401e814a824702cc27840d3831a009a01bc4df0b06091c20e842103aa05ac37a831d2392034c041806f02ea00dc694812303ba1fdc37385e08247075438f833900de0a940918d171c8e44541488d2319ea0f64698846304fd048e03785e7049a45140d381bf011204f48e0827b0de100de26f8421083a091c0b580d3010605d419c831d23921bd42c1859d072e0e444fc81b1224640a401b82030bfe048c276922d03161e6a091cd9504fe4644654816f23ce002a01bc6e9006e06843548f090a16141c8fe867e81a7137c210841d02d61bd42c183fd0bce16740ea871f0302417c65786c7225e01bc12691451a52034c673870301d21dc425f84ef0782349c2f0835b0876048c1d184691a61060618e91c90b3a07541a2806f198e27e46ca81b11aa2448c07481a71b1105ae2ce81d50297025c12881d50e3e01bc66389f91b2a0f9c6a883530e010096012845481f7167407c40f189d240fa06cc5a101e2118422e8e6480fb01f406c846108c637da06ccc1f1ba1030e32886a520360e9203ecdf91c0a117c6eb40798dee05ca02ac09703ba32ca028c3ff0b69013e019803705cd01360f181dd0125012e266842b211201f425a402d8e922d32013c0271cfe13d4025800f1a1a39fc09d8e77026e383c013802d1d020e8c34a81c2805b003c6868e7f027639dc0988e43005a217c743404b9cfe003c68681311c8604dc70780d9027639dc0258e8908d20a4c903404b9cfe1a2c013402d804e1a4473f4027801e34340138e43026239fa013c00f1a1a39fc09b813b1c1e39dc016804b004d00b60078d0d00aa39ec0278e79005a3a0473f845908ba3a242ae86a504123a1c7f287630f7a1fbc33d86110a5a090c2e2404b80aa39ec0168e811fc639b42ac800f1a1a013473f804f1cf20df43b4876d0ebe1e4c7f284891d0e10d413480fa804f39fc0078d0d00aa39ec0168e811fc639b42ac80d9009a013c73c86f318d201e46bd8027077a3a0c2998051023a3db40b484591bb60df43b4876b0ebe1bfc7f2804b1d0e3a14353821c80a3015473d802d1d023f8c7368559001e34340268e7f009e39e413b87ef05260df474487690eda1d7c3c987971fca12243328e87086a18443538ff2804f31a4379800f1a1a01e46bd80d9004e0474061816900a1009e02a8e7b005a3a047f18e6d0ab2003c686804d009e39e401382770fde0a4c1be8e890ed21db43af879709fe0d82061c00f1cfe34340278e7900aa0e7c1dd8027005a3a047b6845903b210d421b8e870d4e189a02ace7f001e34340278e79005a3a043798c6900ce0e3c73e81370276383c73b80791af60ee402a407981b200ec3ee801b00f2095c3dc816a80ab003c027802d1d020e3c03390d3001e343473f813b1cee04dc707804f1cf2009c22c81d9086a10dc743826901f1013e0168e810a6e003c6868e7f009e0e2c1ca8e7b026e04ec0378e0f1cee03643ae80430c3a0dcc73684350892156402a81811d123fe422e876d0f26122202ac00f1a1a013473e802d1d02179c2c1805507de0fb46ed8e85029641843f686c308fa1d4a02ac41706f5013e1b3800f1a1a39fc09b86131c1d00b6016804e80a3030c6ed404f801e34342b89091039a0ecc73b402d801e343473f8571026e04ec7078e77008603648488065051e445485b8ab30036078c3f5400f805a00e473f800f1c1e04b41f5400f80a200b41cc8e811cfe003c34a868d1d0e3fd4744400f805a00e402a865d00aa00b41c68e7b07323a042a6800f1cfe390c027876d0f26122421a873083873fd4743405580a200b41c68e7b07323a042a681c31cfa39fc1348e870a4e01547218f89009d0156894802c80a300b41c68e7b07323a042a6800f1cfe39dc099869f0272390c707805501b21db43c98489086a3e6a016c051005a0e4c68c402d80a239ec0168e7f0aae15647448e6d205a3f12016c1c31cf6014473c8e7d1cfe0de46bd802d07720ddc721835f009d0dde73c81c31cfa35ec1dc802d00a239fc02a835f8ed21d7c242835e80ab003c0e18e7d06ee0df41f783ed00aa376c7428e6d043e3da21bcc03307d6070c73f812d1c1e09848e687b1002600042ce84e913f5014673c800f1cfe01446bd87f11cf60de4209876d0f26122421a8439239a383a209c00f038639f473f804f06ee390c1f78e491bb50de60288d7b0fe239ec0198559205e39b2028ce79001e070c73e8e7f005a0ee40288ddb00ae076421c90011c1d07660ec848880a3070c73e83b90106003c763841500a239ec1c987d080a301441f7841306f110560e18e7d082a106473d83931d0107663c8835e801f11cc0e1800f1cee0764721861d1cda116400088090bda39ec2aa85031d0911ce0ec8e43001e39dc0e184590002) (ReplayFast.packedGroup 6 0x398a245c8331cbd07160e2848a89670a6c255c3df094a0b9a24dc87112f511f623e8b96892b29945c2896b13de03345d0447d88fa2e72246ca8d010e272a244c4890d3a2eb2244cdb90d36367a051c0a501462b3223ec6d516ad007e00f88f288e710245cb41518536054478b446b8d9e1dbc3bc87230e421952200c40112be2e5c2048b52880311ac4bd8401129111ae207840316b111a6215842287af2e9c371420d80860f5a002c20d000907be0f7800482ef05dc00240b3816600120e6c1cd0009118e79c800488c31a4c0024455a5020012228c7f30009107e20f800488931cb4002415d82ba0012222c6df000910ee5e08004886f1a8400244239f4e0012078c0f10009012e025800480d301a40024197832e0012210c7ff00090c9e1938004883b1d1c002441b8846001220cd09b0009105e40a800480c301840024415893600121eac3d50009104e80f8004878f0f1c00243ff94da00121fcc81900090fbe40d8004861f0c3c0024015802a00121f5c3f900090f9e402800487b31fec00243bd8f1e00121ddc51f00090ee693b8004876f3f5400243b3a4fe001206ac0d500090e56643800486fb327c002437ba13a00121bcd09700090dde315800486c73ed400243619f7e00121afcf3f00090d4e274800486731334002433389d600120b8c17100090bbe20d800485cf13ec00242b189f20012157c4f700090aae26880048537133c00242918fda0012119c005099e156c119424d97f60012118c2c31199075e7108e2508ba38720eac05d209106ee0eb8a46831b3cd41b1417d83ba423478c4175907a001207dc649242502be083847f1ca5009601385c70376071c68b400f815e28ea005d12311024622002c1d502ea003c002800b046213c401280fb031a18d207dc4f10e3e08c426587c10e3a1ce401284f1010e1b2c0be871f001e03ec26b86ee804b002c01242318d96179c118824c801f003c118c00b02e9003e0078024841f00dc3bd418d8e3e03a426582310556083c0c6800f8d96003c24086ca8507298407a804100760b9a027c04f05f10a064468a7284e7103c617426f9be604dc6e2425380c63d8a063cdc3018e387a124c0f314b6031c09b8dc284831be4392422f9ca217ec72a422ba3aa30ca106c431178107be192909b1e6e16fc30a88a8838314f45ab419b89b237d20c5c155029f07540b8814f03160c6448c8947056225ba0c5c1d500521cac48c80370fda04844b8847f128e19e4086414f92fe00a60e082c7005248c40cd897b12be13244c083190b36053c4b892110316188449e87d30d81053e4af819b12f600a491881d5038226042cd817112320b1c26484e5020e053c3ef892d0666312c93a822b1279053e04b85cb042a0bac0cb827a805300a44a381ef033625ec4af9235029e25ba0f7c31b213207060148946833707540bb819b048e00a40ea85830a42165c0e082c70dea125435941c1928224bc28a8944833707541238029099a1fec01b85830a42128c41a8e750dea251a014c72b123207540cd802912be132419880370fda25c493981771279066e0ea8029246225ec395895f03820c6c16486490d661ab448c819b0a3e0e543f6419b8cbe257c4b8819b1301070648c81d5099a09dc2648331020a24f4939826b050225c4310865f1e0a07041fc402992de07540b88028829f24f424689808053257c01480eb029e0bbc3e3897b125a24641a78968829f0b2421a8097055e053c07f810506de354c8e68872829f16a416481d502ee053c2e58e5d032e38aa0bbc2c911da1b7a014c1ef041a10d407c817704ee07544af84c90d6e134412390bf01aa0c7c29d86210c6600a419b8015012e0bd4006822f1ab6306423d8241050625c2117c26b088900a6123820b017a3724135890f005224a2106c1d503de134412390bf01aa162429d85c9002a02fa0f7c93d12be1324135862d1301066e18c810b066213946c292750e4a039c3e592050c4209cc11782af10d5058641a85d482b71b6c4bd41558d9a25ea094c9211526021c4e840ef88d61f7a05dc33102c102ce84b82470d8900f60948d6e80171b2c0be84f103aa02cc2ce800b031a009a005c19b0d9600f435e84f10b3a002c07c817d0bc61c7438d87390e861e1c14881d506820b1c37a820d02b61c7c13784f304a6021c38f86bf03de092470d403d83aa05f427880ef007a02cc2f2403d82fa13c4929803d017503be0be800509e207a40aa831f24a6025c39b80ef0e3d05560be800501f2002c0aa820d0523173c39d8e2282ab13c436e8087000a1aac18a800b02aa1c6c38886fd0db101d603a847b0536282c8c1847b05361f3c36a85970a422812091c6d516a101d609184eb08f603b414d843500ea1e2486687730965084623d847f12d506e672381b880ff01fc108428f9b1a3ab40628de2831b11440c68696823f32bc897811e84f735cc6dd81331b45094636689648287041c272847f0da603a415d809502860b6c38786832431075e0eb8a78843b29dc36d8a46841318842da41d9911626ea0e6c4e908ae20ec5e0407f80fe12d20e1c29901f2231c717402d805a2f8a0acc84b02b20eda0dbc0eb01da261a0d3c9f101d2068658c80eb1375062e16286492421060601b913081f7191c04b80fa82d7132474a906d0b45052e19b81dd063a3d2c1bf80072472)) (q (ReplayFast.packedGroup 6 0x1f947a58096841b294c044899083db2f645e986d516c9076e0b982cb02d21c520dfc1ed01d210420c6cb5d1522273c5b9829f16ad04264228ea90ce903b629783f714d1014e08480eb01da02a4029899e830301bc67a416f93f2151a0abc9a90da2268202ec05d030200dc20a8173067a43ac0ab91fb11b60a4c0b74157831a00dc02e818102e60ccc2098156831b160c01b805d030205cc19983950826105487585070b6d0606163820f23f614ec222417784c6104a0b7c583006e0ccc0b7863d0b55055e01b84150b06091c199833d21d60b9c0ab913f11e2144c336901911b61f8432d415786c615da033c0691e8a019c151405d80ba165c10740c1865247ca02ec05d030200dc148890b128e0304075896e8183091c02e8981006e060427d84b701820174193829102ee242c0ab87090eaa1e5431091fb12a20a9418c8329068505de12381770052083c46688f7121223e4480859706261e8a0c0c05d031a06041ca84e112a1060601b805d048e09fc0c087a50182160c25384a906661aec09088270c1a11142b191711fa60d141a3913f0c360c0c0268d68831b0d04123827f030201742c1803702e60ccc1ca8413037e0a947a985690b4d060602e8583048e00dc35882a503020ccc0b8841304fe06340dfc94712162344406896e831b24fc47d894f12960c64406418181820174123827f1302251c48c8d850e4a469c48540c180ba091c4c080c1031a00dc19982e7082605c402e824712a2242c4a3896f11a212ec153827f127a18dc1078181081a1e6c42484b0831b01740b9848109c1030e26584c713b9030610a80c1010601741238037064e0e541a584a506663e1c090827f02e6209c2228345188623343988e088183160c01b83a70182085401b832706d214b2060c583006e0e941d380c1042a0e541b4833302e611141a2860d1886412400985e081830c9c10a405d8b0600dc0c680c100ba0d4c19383bf076a025c06183a7037e085401e41bf806e13ec148820d041d030e02e8327031a00dc1a980c1077e0ed404b84510706160c0619001042a35c46dc812d1ab9030e01b818d0182017419383d50cd611441c18353077e0ed4061416184ae03e2061c097075a46248008215018635346c0812d1ac9030e04b81bf042a353c6c5812d1acd01760c680c100ba12843d283950666160c01b805d03b6091c13f820f030205841ed834d0436088439780c2869b2e9c1c686070b7203141a644a1831a030402e87a50b0600dc0ed8247041e06045ef8835110217342478351227e186c1b182f904c60b9a02ec583006e236c02e84a1227e145493388350c891456123827f006e1bbc1ed81810a2a140c19145178a2e147c45d8da88a3f11742dd45179aee36fc22f8dae8a2b2e9c1c683228943160c01b85d90c19098e199817280bb160c1238037074e0e74892805d03aa144c30283b504c221141ca84a506bd03060c68583006e03043fa812106660e54209826311b6499c2bb42638f4a14b40ed40c18b0600dc06083872255030601b84150b061ac446d824d0702098c1d3919d006e13ec25080c084c700dc20a824d0702236c2c186b109f61284148832724ce1efc060c171067e0b2c060826304b23f9a0c6c583006e145428b851f031a0e92296c7f502420d8c290c33305cd147e46d8541006e1054123838d007209341b1827f05ce0ccc09083228a2f160c01b839d031b145c2b28180806314c40c680308a2f160c01b8a6e8a2b160c01b85150cd629ba01ec867007914567e98180807b193401e8cca8a17101c50344ff9492029c50c4473870e0e8a216c4030dc501460288462880313fc200842d081e25a2200c7bb08e6257a128c42d0f7613fc207896711fe1b54200802904a113fe21687bb176d13e633783d4885b2e5c4af840916fd106e2168615083513de199816e8533207c0d086d50531137621380eb0a3613142f84125824a2d040828a66848716a407c41a792f600a44af859b121106860d0824301da069a1d8cd3317ce34f2084c8cb0211007e014801e820304044b8437f8ba626aa0fec1e9063a0cdc00381dd06fe156c0fe8c7d05523d520fec1dd066e1f1c87790610ff107a605e923915c2064e18e81dd03fe01247998597066e3c2c87740a1803a090c14d82ef09f625841d881e902e2105c1db827f024212942998ff106be41bc0c9855f03fa028490d800119723cd4018423185de25844fe823106ce0eca118c4290bba25844fe829b05de13ec27c839906d218248dc827f017a03e411884f70c86066c0ef423181f202f4166823101e6154423f84dd050108c61088231117e38ea27cc29b05de12ac18e84f90efe0a6c17784fb09f203e4090884c89f30b3400e84290bba258414d82ef09f609fc4fe80f909f208c44bd88bf1c6e17cc72044fb86a60b9a27cc429178e2584140810701220bbc1db8533237202f426c85511e12373227bc859057224f227ac3990af613ce45c83b689e305c40b486e3059e21448e844efa4a62f8404b44ed8622050a275c2c1057a2532274c91102e51386014890a89bf13845ae44d786761352230c4610499037621580dc89a7137c26984d689bf134c76844d78bde3b52269c5eb0bea3b4a268c2ab016d133e2cd8b56899b0aac79b44bf97762eac4f381431621122e36a8bbc81430284245845d08be) (ReplayFast.packedGroup 6 0x22dc1a28081058a05fa040c4e9059d005e05d80d706d20bbc0408381070a005a040c29b004222e405640178176071c0cd836b071a01147a2904906ca0bbc0c480d70a8a18241b5836700920f3431181f903920064040843302a20ccc05e801702e5072600d81c9066a13a20e4c29b02ff17840708121066612d205dc1c705de02ec1c283ad074d02ee177817f038e008429f836104e202ea0bfc29b02fd071e177829b0abe0e2c29c802102ff0eac77e817f08390686252841683370dd417783a7008a3a820c4d15f082d04f60108719033d03d601b860c81e707d412984d481873b0c36b8eca817709841d340278176009c0e381c91a5102ee0138b491a4102e607c80d5100212e445f806f004e339c12581a10d9a2ca2016c1250059028e05184fe81574194101409b805e017c1df80bb01860e4c0b880f3017227e482f86f5235a02ac22883ad0f32026c02b87c701ca3732079c05f0559030e1df80b9063a00bc0b880c3066e06c2061c05f172e02ec05e80bf01ca208c09e40b9812e017c17f40ab863a221a017c95f00be2e5c05d802f00de34942f985f91a5a0d5c695402f80be2e5c05d806f005d017e1df80bb016a02e4306860f12be01bc02f8ba702e203cc0bf8a5301860b048488b8d04ca159c0838f7b19e9017e0b8860d015617dc750860f0b2e01ac848853f06e2017a079c0b500ba0efc05d8171149e257c0378ba7018609fc083811f19e902e61df817112be15fc2bc8351016a0efc5ef80f301ea017a03dc1071f1a1c9c388879e80bf2b4c1a283470bc21e9c02f828500f602e207ac0f3017603d414881819eea48e407b40f5816a02ec1df80f317be15fc2bc835100ba105405e8f752472406c19b80f5073e0c6c44c875d1eba19e411d850504ad03ce1df80bb016a2e9c061811f04fe294c0838180818f031c67340c3974e0a4442e8caf225e03cc1248ce7025a01dc67a8899023902d602e83bf017601b41f4817112be030c2bf839313f21054084827506a60a44236853501fe01648d68297052a22641f28293016a066c5cc89d903122c1a13ac0bb077e05c4061839313f21054084839900ba09fc33c85470f0622641d9873100ee32a2084c24d04fe151c19140c3877e257c5ef805d01761834307810904ea14ec33e80c30f92194c35c82f92445030e06183bf01761834084895f07d205c402e8339052209fc20a823503aa113c1fb8a4f014a3c2403e43f7877e05c4529868b0d122cd2061c109077e02ec4af83e902e20fdc52980c3052209fc11a847f014a3812084c3bf0176183c306817100ba158c06182910cf204240778a6e818702ec1fb860f0b2e2e744ee8b8901860c646478f1f081509d602e827517350fde02e8b9a87d30efc3ce817124710efe0e082df80ba11f205dc03708fa02ec0b88a52817702ec5ce42d78e7e1ca205dc95f077e0ff44ee82d7161202ec599806f0dea27744af8215045502ee1f487170e461e2c05d42d785ae139c5bf42d78592277444c815f16660cc416f810524ea2e2407384210c920484359845307320b5a1dfc037055b2e5c5cd86cd17390a861508cff006e116413b82ad077e33ec22e8d0920a21a9468285ef1a010efe01b838f1a0217bc2fa8d05087a340a156c10b0c810a860858cff05de00dc22c827712f62e5c1508171077e0ab432043bf8216342422e8bb7119229ca156c3410d02414435286a31a0a340468380d50a92149c2ba87b50fb61b9435f8d031b061f5c33f42a1821600dc1df8d0519fe0bbc5cb8bfd17fe0ff422c868116e62edc15683a909c633dc1508cfb08b611742a98d090d4a1a8c68083a31a0e0d6c29385750f6a1f6c37084c70d7e41da150c03712f60bbc5cb838f20320e246808cf319f2153c2948575140a1ecc8b2875f0e360a8457243bf821633fc23d83f704ee11641df82ef12f62e5c05f90511a1211745db8cfb1192140c53982af0a950fde19c8bd2877f0efc2908a72877f0cc4272810b19fe11ec5b98bd3055a1c1450280e701d22c9c20a8c76805b19e40168d08876b0ed42f985fb1da50ed676285ef1d910dfe207808923aa175a116c66d0d61013619b804d04590d8e560808714110436086894486970df42c684fc86870e2412641d983b2195c23289b8865328141bf89e68473050416d8238864f210c59b43138b2e118a11ac23506b600dc189832705220ffc4f38ba5177a18942238c8e864f0c9c189832913ce2dfc5d58b11099211fc1a182bb05c60f641998a5e86530c9c11a835b0626279c5bf8bab08fe0ca41bc875b15462e9404684dc86532eac5de8313064e11fc5bf89e7046a0d6c4b48089235e137438b8ba50e460f641998a5f02e636141944327846a00dc189829b072a0d9c27d8333064e494c13f8a5f174a0d0c23383288687279c5d2847916210c9e1ca8333006e0a6c27d83130d02137c8bc9169060a12fc52f423586260b6411a848508fe0c9c19c8ba4864f00dc27d8baa85b300dc14d8395083e13ec252835f24ba09848694235806e0c9c0b9841506260b64148842307b2039c26d89e714be25a45bf8bab0992175c0838717046a1c8c5888f850653226459e42d993ce0c4c5d2896916fe03ac16c85d6864f00dc1898681066605c41f784de862701745dd42f18666105a153c1710241096e178825a844336e43448dbe841f)))) (q (q (q (ReplayFast.packedGroup 6 0x1a04199803707de0e5411a8143034240a40538715102611fc76140a7846a0684814809906660e5482f819b006e0fbc0cf868102861b8c02f82c1059e062c6c680a70112055a0d0c19b01320ccc01b83ef033e1a041ca814314721b8a0cfc19f03360264199805d07b22534483896b065613ac197419f833e0264199803707dd067e04c8333072a017404c819b066601bc0cf905f07b221740d08ce6833f02640cd805f033e01bc1998cc707b227e48908d51034306840d880eb03d62d820d8c4071399068650380eb17a9067e044850b11b9066e0b8809883330ce42158474813302640b9418b806e0b3c4288df0828710b40e04099817a08d401b80990892050c072803900be100c6f3417780de03320a1c099089200dc148890b130215bc3a8896e813302f411a803701320aac1bc824724a613bc0bb8143017a2e9c03682c103161a1423f80bb06de35220c5c101014611fc0c4c4031d8505de04c80bd12e205dc23f80e51bd105de12382ab09de494c05e8143816608046a3409982ee09fc02e809902f624644bf890b1302053c18c814302ff226449e417780ba02f40bb84d91bd105de0bb827f08fe08040bd8a771f1a1c94384820682f70d9c16c417784fe02f426c8de908fe11ec5eb4099817a026444c80f90b9e22fc46680e51b95026613f80bd0cf2048404c882701ca375a092c0eb1321032e02e80cb024a0b240bb83ff00720a4412880f915ad05de1d283a70bc203e4009844b1e8e1aa2092c0cb02e60e9c1ad805d06660fbc1738413082e04f443281ed096e026c04480eb0bae1c743ba83c104a22edc1e1859b1779032e09284f9024a0b14163806d00ba0a94409817706660cf41f78413082e04f414c84f710ca07b404d8089013a11ec0654177900e049602e817707fe16a41f7833302f648c4429812512e21bb45f1822f1c3e1024193412580ba06244138327024a041c08584091c3e289c074898882f705dc2d482ca82ef05fc13f817b031201e40bb805d03da11ec1288e668313105402e82c913f208bc6ca818920be027c40f8e08831325ec4fc8d951c12207c19c844f08461e741a6417f80ba11441ea8383007240b412883ad0b5d05ee036805d054a09fc102833302e2104c20b8865027a07b404d808908f603ac0bd413d939e04f4502417583b611c20a8c4e5020e11fc07584c507c60b4c03892890d0e066209ec6d514150456213847b0881038609091c701c20932081ccd919b604e466740f581ba10ea076cbc710de306a040c30b0101035e11a8b58812714fc1b8403b807649b404940c597a62dcc8d88a048177392c7c640b9976e1b6c5ae40ad835601c45eb40a191f2062c4a24071892e130a019c0331ba637cc0958dc68067078409c81331b8100b610e8a72803b00745cb897b0112281200ec861003623740e781aa80371b6c8824017895e187a001c0790036005c14d80a105de0e7c29b8171000601742bc9253079200cc01084fb022209fc3058675017a164403881210e1a226418e82a8800700e400d801705de0e7c1b580a10a6e05d400e857b000609fc01682a70cfe0c8a016c33518860b1c45a80f90cb605b435682970049007600b801b01420bbc0ba839f06d600e420b802d02420074249823101aa0454386915e805b0e7c29b85850ca246e4056801d005a01bc4b8870b0422209c73540ad892622d405c402d805a33d40768327015a34f43458d3e815b34c4204870a8143006c00b82ef0749024645f80a505110136037897a80370bc400d404991c64634292401b8072013404889f90a8e006c814805d002e012484080708123204c929827e80e3039403e4049809a03d417783990091013600d82ef009a01c405f83b481030c645b840718072005c177804d073a23c400d89f9205240bc24d85471bd237346f28c0d024a117c304881d102501361cc82ef053612ac3c0839905de13d40b980a10461012602e85790afe012201cc353082d009e21881cc8037006c0138039002e0bbc81780710f3a0da41138059091e0204409804d0645020614d84fa809b135c8b8401b866e009c01c801700360bbc14d89f9205e01c43ce836706d204445cf8059033e16bc60684d508e20c8c4b88477018a0f6c8908836808b0cdc18e81b0804f005c177839d00370bbc1cc80270036011411386010ac20cec11440458f6212ca013c533076d006e2478232802f009c00d8045009a005c1c6841700d2424203cc2f102e501362af838b06be0d841d588ad1fe1011600d82ef00f20e2c2594033853600841d58102804f006c0d0835e80370bbc0228017003600cc1d383cf06d216f4013829b212201a480c856d1c8e1d5c7bd88cf10d205ca019c2ef071a00cc2bb401b8fe2011400d801705de0a6c0b883a70b7a105c27d925d23fe01a482481bd009a039203cc2ef0c1a15940888a6e808b006c177829b07260e2c0224049853600843a58584808b13ec3f4401b85de006c022855f09e501163f8801b05de0e9a00dc38d002e0e2c14d82ef0122023c1b483cf00364064848401b86a616641c183510bbd005e14d804901760dac06b8017079e023c00d83530706177a00dc0bb01ae005c0fb83cf038e066c304825f04aa15141b58369071a0114024801b027a406c056808100ba01e405f40ad80c22e7c05f401b811e0a6c1c283650036) (ReplayFast.packedGroup 6 0x477c0b18107168902860528353012627dc4de847f00de0ae405d40938812024c050409986a62f941b1809881270d4c04986c9155d02861a98a87163a021c04cc10702c502561578dfc81270b8408387270e220252047c409011e02462f3826306660c7c140408f866629dc1a9826314d61984521806914660aec19a847f011a039c03d808f01a601bc9008573142e1c4c383873301a2074404e80e5034a2e7a047c5e701260dc47808f2109a502361a9833314d611fc4c8808b81d2388203dc34904c501a644c826280cf2e6c16f85a9024e16cc584406385de20ba016c00b0059018613485b480bf100456b405599be37540988e0080a3002c109403b9942110c1048b2680630ad42be402f8b2e0b6c13c86628047008c017878d14d500be1028023824219e472b40178802002e01b809900460cdc017829b02e2002c18e806110b607743ef8595250e07f404782230f420aa408884fb035a099c12a80ed0cf2005a005c02f0072008c0178099007604440188051066e01748e681710e5e00dc3c08ad504b60b3492786170016063c0ea89f90cf2494c084403b804601440b88031006e017c01d805503022e9a02fc02300a20a9c2f0405580ba19e401182a7005e494c13f81710e16209c72b405180ba008c44c8171006208d4028805500be02940db8a6480bf008c44c805100be00c401792530b9e05c40378def1e2a34ba02fc023113200c401792530b9e05c411a84bd0512024400183e500f609fa02ac02311320144018802f24a6173c07c8171046a388c25e828903b2024400183e500aa09fc3be8151155501560438d5111aa370a028c031004600bc92985cf006e3f0c07c8927119a22fc3f1893c805f008c0b88055005e257c011803100ba0144493805f113203e446680630b9e22fc6b1808d1215018e02a802f00620264011805f1132233407c805d066e1adc155837d01aa0c7c2d885a50b2e435432c806b016e186430b807f06a6019c0eb897080bf014402a802f0132008c02e823500be18bc04c805d006e022c166405f924e257c4bf89190142139c7c287250e123a54485405180aa0264011805d00a1015604c8023066e025c65781dd0fbe05c4077814b15663ea4111402f804605c404c802300ba00bc028c7df01de064c166402f805e0144490805e80a30de410a402f804605c40318099004600dc440803100ba00bc4fc804500a2173c7e688990c1e3fac1c98415021101460188099004600bc8e68063006e22045ef805d066e08d435b82ab0c5e0df418f85a50892014429180b702de0b3430c86170546086403f80690a2e1bb46ab8e1f07da3582017c0630132008c01b888100aa2f7c018805d066e08d45d382c1247203241a39005113600bc155837d0b4a11240288523016e01cc0d982cc805f00dc5d38bdf0b9e3f3401782590c16100c10d8c250605018e01180d500aa08d401b809b080636d43488db080ab008c0b8802317be026402e8337046a00dc02a86b7055618bc1be80d5063e13bc059888100a2148c16686190c2e01fc27d901300ce018c2018b9a80c7369c6db8db108ba2f9202ac09b17be0154504806f0132008c11a8403075200c419b803701d6033453a816b142601140ee87df181605846754055806201bc24a403180ba00c45048023006e0a4402e805504fe11fc1608031121605c411a8991014a01bc05d4031828e008c01b841309b60a4404c8337046a015413f8031054a0b043ef8f5d04b60d64182810f02f6026c4bf8923012e0ea426488d30806369c6d886310e2d0156011803701320df406a85a5110203f2018c147004600dc20984db052210540b88099066e08d413f803108fe05ec4bf83590136100c04483a900aa033453a816b02ba284c22d804503ba043c69d4055806e0a4413f847f00de25fa018c023006e0a440b8817b046a00dc04d84c9031209fc4bf891905c605fc13f82a7029e19e4086402384c60e5403180990046017401882d1059e0cec0b9814d00aa00dc11a8097028608546c840638132017401880b505a100c601b817306660fbc04c805d02e60cfc19983d900460534018805500c6214416086e3057a01bc5ba89cd151e2d8418b91eb226e03ac04e871b09ee1c5438880ff035e04fa031c05d00c6029c0188099016b00dc045c88100a1018e04c803100ba00dc031888100a21b8a031c1730132008c0a6833f0062015401b860d0c1e34846c387810ec2087c1474055806e41f444088350b2500c60b9833307b201744558235006e0fbc2e781c301f200dc0df8e27072a050a011c023006225741a980630afe15e402e8099006e05cc173833f02d2230402a82cf1fda19c4282822480ab008c03c8037006225740b9816908920e4c02e823502860512018c0230726026401b8173067e13dc420871500f20154011809902e601741c98037067e13dc420871506660fbc278402382e6008c199805d046a00dc0b4845110260fbc03c81430c0d008e04c833f09ee0ccc01b815720860e6425983d901320cfc27b8f09004601641d68f9720860ccc01b83ef00ba08d405a86e302863b0c75c8e7d1c3e364421c8153011600c20abc03701320cfc27b839f02ae3f8c199803701320cfc27b84130c262b4a0abc03706660fbc04c833f00ba088c03c81dd012e0f5a053c06f0dc5026604c819b033e)) (q (ReplayFast.packedGroup 6 0x94209803700ca023401982a7017e05c405e923111c2065c23483970c86026c27080e50652040c04480a104dd00ce0148065004a05c405e8413006e48c420b803308aa02fc1c8838f02da0f8404d84e101ca1b1c02a83290112029a019c025246209fc0148025082600dc03280bf082e05c405e9231011a026c27080e5040a3754019874d0652039c7c68fe90bad01963ef80650052105c04b8215011501960148025011a0a9c3ef8413006e48c420b8197012e11a4210839703460242012c029004a1acc20b808d00ca2e3c3ae826d20020e8c22b8d0a80cb00a401286b10d66105c046806502da05c43df9267011d0196032808d02e246748cf80e50065023e239816c80cb00a420b87df012e019402e809b011e1382032c029004a1f0c35886b3082e017404686b706fa05c418f85a90c7e01944fc905f1d6a1abc78180930b92163416a8029082e0094358808d02e21acc31f806506fa16a475a90c30ec1024e014831f05560c3c335843305fa07fa032c16d070e1efc020c37307450096014808d0b0215ec1a88093013205c415387bf012a0e3c158922d115a01041be85a90b16422c467811d00ca0092020c02900820234049809902e21e9c20b84e1013e03940378102814304d46a1409f8052105c020808d0126026c02e84e102e223843ef808e812b00a420b805d008202340498099080202541d8409982e24672049c0290082105c02e817102da0e6c1c9905f07de114404580930fbe0262020c029082e01740cb8b8f20021004020838f02890106014819702e2027c20b8b8f200213842bd808d1fb6217407a8041247201bc05040a78dd621ca050c02902e2105c0e580e50fbe08544398cc50266332a04fc029082e027c0cb8b8f200201740b8885d011a09fc10280a1198a08543ef80a6814300a420b809580de1382046c029011a19bc3588095001616043568171066a105c0cb80a108260ffc20a80f1080222641c5865b239e0654791809b0372083c0e28158814300a4046866f0d621604356838f077a48b444c92350cb50256238838f07a9023619a8171011a20c400180a100160252050c171011a025c65787df046e0984363816c812b00a40b8808d012a1f7c04580a702da02641f7830f073608b204cc16d00da09fc04d809909c2139404480a0814f027c13f809b01321394270808900de02865028273135502661068918811702840538099011621cc099812f1995029e096812b1b3d02866b78d6b027604e466280990117022c8e6409582e2023404a809f0b9608540bc827a813f48c41214095805205c4046816d01260df406a83ef246216a431f8fef07360e4410a80990dda207c2fe85ef012902666a98d4b0266356a04acdbd1aea117c6d6409384fe172c10a82eb030e041c6b78d4b027235aa048c5cb0136023c0d382151999023e2e5892102f20baa046c16f15a6226424140838106041c532847b01ca3802045c029082627e41cd83e11b29020e0728dd480d317bc40f406382961f7a014c02900f6098c1a98333093201a4031827f08ee27dc5f18a6b24a602d2031c069005201ec1a98333055e018c0058a73020e029404184010d1d020e0058029066629cc03d8069140a0b8439287850e120abc251808b0106146c6198bd317ee023404f408b894a12641ef843706b62f4c26280eb0229018e0058263005201ec034847f08f60ccc5398bf517a6281417092310e4a2fdc384831900c646bc5cb407b846a2eda034c029001625ea014c06906a625c403d897f011611ec4b7890b04c648c44c084a5094600a418c84cb00c603ec1f392130e4224f42cb86210faa4892045c33300d224641a9826312e2041c72983f50242242c44c893d0cba022a03dc33300d224641a9897104c602bc0908899121613b449e406980d2098c1a98bab13ce0abc1998a5f020e01ec048808f07ea048444c8b110cba03a470f409180d2279c2f384a50932128c2008437013e0d9c1f38083089a165c3108795177a02364b0875b0f5901ee1a98bab13ce0ccc52f8107174a11ec0758e5307e23882034c409011a0294034809306a602dc4fb406980d201ea047c2af1ca101ee046835300f627dc5578b45066220a2034c06906a6128c03d827f13ee2abc334829f00062e3203dc409011a02940494069811a098c034831b01420234204809880d3098c199835300d2008c19a808d081201ec161809901420236034840906a6098c19984a914d6023c0118a770122023450b8991053e021c18a806f0582294c115823d000629e4532851306962bb2046c2630bce025419b83330952129c17c81dd113228cc141808c811f179c204809504c60ccc03782af011e285c0228d24811f0ccc204808f132201bc14f8087062a294c295800301ce03ac20d8a64812b0ccc05e80bf0e9a136404a408f8812029a034c4090cbe01a404780a78666264413180a7063a0c6c50b86c91465029e1a9833314d6098c84c8121055e030a047c40906a6029405380a500d210241a9808f01662abc1aa87af098a2f12059c0a50812024a047c0a508120322034c409011e029403480b30193024c05bc353093209fc23b8961016b165c2358b8c8167023c052840906a6029a034c08f014a10241a98069014f27dc049c2d705c101a604784090132029c0348092814f10241a986fb010e) (ReplayFast.packedGroup 6 0x92088d1850049043e0e98024821b06a4012410b83ce0092084d16f0049041e5d380248207446401240fd91a6009207dc00b1f4503ce01490e881e300a47c54087810e0092052c0a5004903be0058f228113022401240ed80162d32071c00b16e503860058bf681bf002c5e940cf819e009206cc00b0bb5034e00585c881a3002c2e5406f80de0092065c00b16bd032600589ec8187002c5e740bf8016291205dc00b16dd02e60058b26816f00a425a40b580162a32059c00b157902be0058a048157002c50040a988120092053c00b017d028e0058b96813300a41734095899e2de2049ca3f004901f61b1802480e3002c5fa4025813201c404a898102e22464049897f121600944b8807d12de3c0c1fc407d801600a404780711216028c49e8311012625fc15d8095130205c448c802512e2035415584350a1e01f486a80ff03dd028e038809312fe02544c081711232242c0128971011e257c26480990eb625bc24282c101aa18ec161862106fa1adc05180ff0a1a19cc0c285bf0b1a025c10a8c231059028e075928902820b4c38791dd02c902660388095130205c448c80d50c42024c4bf808f12be251c1608331020a242c264824f127a1d6c4b7848501d612440b240958016024c0aa897e80e301c44a8409380e200144a84071811e242c049809500e202644af82b5132e165c093857d124d01c6038896e8133002c04a8093024e16a4047895f12f623dc48d829f1265024e005809280e30d040b9809912e225a40058095011e257c4bd890b06160a7c03880a3124d0266005808f012a02644af897b014e04644b4890b12fe0a7c805892707020c3a053c9690016023c4af84c1012a0d044bd894710c2242c2d4829f127a249c13580a38c420dea04ac00b01290286005858f0bb5027e014842b1f92287c23640998016056a04ac34110c9024e1a088608123046c8b0402582a225bc06a875b0c4224f40748024811f00a420b408d867a13da019c33b0065022e00584288107002c3e2407d800a0dda011c005004501de11a80b880d3002c280405f86720d7202ec0050cf10156155882480a70aac87e404d846a2a82023c23513c101061558862802b258400a40378016416a019c615036500ae0c18342804f0ee41dd836d0712197407a4025857620fc23f810705a608e200fc06f06fd00160b88029082e13840148025058e017420b80050802009c9188355013600ac16482a5006626440378029004a105c0139231058e0174002812106aa026c15282c9080200ac0198041098e1ad4272801f008e26fc21f82a1134621b401b404789ca052446483a9014a0b8412080ba8083279450187d9138500ce2648033008205dc59d85d1161d010627291af0e2e1c8c7c282e1167e2bca019c033164e29c40268a7a806700cc518806f07b900ce04484c90b3646bc38e877521f62cfc514402b8216209c083898914820224037822a804f009416480f9000a0b1c09085e100520014012841705920b1c4fc80270d6e0aac1be80d5063e18cc2cb8345201e10cc035807e804f00a40158027004a105c04d800504fe3c5482f82c702420174828820509c203940418d4501120ca2015c029004a009c816800504fe007c1c8839b1e2a105c82f82c901f20b1c090805d173e414410282151aea352c03485fc804f00a4002827f003e00941c88f15082e417c163812100fa145c07280450429007e0148025082e0174200800505920b1c20983ef02e203e413f812100be032c352839301b100160148053003e001401282c9006603e420b82c702e200ac0e68027095a12bc07182f9012e2284023402b805200941a3817100a6001419b8033082e017416482c7005648b402a8471049a03843df80df095e089c7f38f21115a010202ac029005600941a3817100a6007c0028337059200cc07c841700ba0b1c35186a509aa03541d187a70fca40240558047842a1932015c029004a0d1c0b88053003e001419b82c9006603e420b805d058e0e0c1c0802b008e1a8c26a80d524721f9404d84e102fa2484326402b8f4e23847a7822700563f9c2ed4047805200941c1834702e2014c0028337059200cc07c841700ba0b1c02f80f3118211bc1c7838905f612b425780e3152e1aa417c81e3033a025c0234053800a0cdc012805d058e05c48ce8f150e5e09740f284d5044e43e4238401f8052001401282c9006603e420b88cd00ee007c01bc029004a105c82f82c702e246740228921106d007e0148025059200cc20b805d119a01bc03b800501f20b1c0b88bdf0bc21e9c47087e71242331a002c171005200cc012841700ba0b24002801f0936014c051806f11460dfc0544005805202f4012805d017e0b2401980f9082e0b1c002919d11c200dc01f832910aa02246608d49026e350a01fccdf1c0204dc6e44037817e03e410588cd1b910016014802500ba02fc164803301f2105c032832910aa082c044805520be017c0148025082e0b2401980f900ba02fc032832910aa082c0448055012e180c1d082c7006e11c423680050d461a9425684af068e0d1458981fb16da07dc01f40659baa38040968dc880ab35146a4812d1a8500de012860307220e3c2c340338052009420980331f9211543518389077500ce014842b08260ce401282c9032e31c423486a30685009601484170052))) (q (q (ReplayFast.packedGroup 6 0x18e41be86b70672025c094811d001a007c2158143016d007e0018005023a19d400f80690441007e001847f175500460078ba50022021c55140118006146c24280030e361c440758120801f000c004807b000601042cb800f00ee2dfc00a809315b5003e001896100131ff403d40058d02000e0028bbb001205c40028a77000a000c0a787290e0e029403880a9029500260028051000a05fc004803b0022003c00f8315151e2584091401f8076001400f8bba8077001408140118eb600140048bbb00222bf4188801f803e0bbc05d401f800a2584020801f16a900460028bbb061600444b08041003e2e6a008c00517762b0414f80791735003e002800301560c2c5eb80ad01d613143108663083216d42cb8325165201f456082f305ba1d12004c071000b003c047800516ae00242d48b01002206244e7804100630c4400fc5970049004600485a9001e001457c80d7011e2d4c4e380e9003d003e00485a9001e004403d8b1100762a8c2cf803113cd00ee00780090b522c44001837b024e18845d280750f52297a008c00f011e2dfa007c0090b52023c001800f01462c24008803b042a043c54e403b8b522c241bd81270c4201d45c44011811e003c05189dd000a294c0f9814100761c9454e870900cd003e00485a9011e003c0088997024e165c184887700a60094087899c8023003c1d480090b52023c00b80110cc60dec2cb830910ee014c01289f3133a13041e287790eb21cf407e82448023003c00485a9011e000c310804700a600140b9801100ea0a7c55640478c4200242d48005000601042cb8173002202240a24011937a01d44f9400f800a05cc00485a901720c1c0478003001e025c00889970b2e0094057401190ee03e40b38d5b08f6037a007c0090b5202e4183800306f6049c02086210b2e01d401280c88013023c00280030136002427183a9001e004435a86d5061a131c09881470112046c01287170e3a1c2435f84870e9e1dd43aa8187084a058c1ad805f084602e407382b507a20b6c122401181c2003c002808f013604c40378184801f0014098808f01360014004800f063200942cd80e2801f00145bc400996ba122c03d4003811e000c00485a9001e018c0088b7f13ce2a8c85a8b108023018c0078011000600242d480b90146011c159804c80c7000c0028813001216a40078053012e0f1c07c8153042a3542029c0b9137a2a1c14f8b08801f000c002881300120c3c1c080410b5a16a402988ad001e3dfc43f8174808b0c440124011800600144098009031216a400280410b5a0c3c7bf8053115a0e043358175147500260018005002201140048131011e026c031802506322de2031c005012901160088003000a204c36a8bbd015204c4047809b008a05e2008c08f00060014409801100f6005c04d804502f204c2022c09d014a05ec38a813101da046c384875501810046001800501c50026001800516b9000e004827f002201c4001802d82e205da001c00302b62eec5fc80a9014a05b45044003800600e404d834f1772166c00b809b02660c82001c08b02be018c016809f04ee0c740af800302a201bc082810d15b20cdc02281dd227a33d44708156813f09dc64b806f021a2b6419b87df03ba1fe4166408b82be018c01680030136166c037810d1771018e289851901b2018c577402d805a17d45a7806f15de2264022808b1a5100b65a7833502be2eec5048aef0302226406d809b01de000a008c051001302c4409802d0072040c5dd80c30eb60a4401380710012056414f8b9a801318e432582ab0d6e053421580b70b162d0c00690cf01a604f438a83810012004404f900f049a0a54458415980822b02061c103005a00e406181238082165c5dd812317360516012816506161de45b287210a35030e00b86c50186146c38e87090e0e1d54067809d01761c540608b4e81772d6c05d8b55053e2a3a060c30b0181030e5d080c3170a0a7c554410381562732016c039002e00b45dd8145014a040c0a4c7290e0e052a0a2c32d16ed02c6058803917c904ae18a808700760bdc09540b186fa035429d859702e20c7c35b82ab02b2052419b8015012e1b1408e80d30a32162c0f28145031e48e400380b1016e1ddc2159021238e1e7401e418f866e0fca0accba913ea29a40c08b8a8293029c0ac8171040202f46f64123829202ac0448b9a815706ac05540ed824603b207ec2dd0271010e309804301e9009607e906d02c9007e00f8024831b3254012403b90520092005c00b007500a60148412831700a40cc401d801600720c4c00b0319031600580c4830f002c0f64081801602020c2c6770049060e005848d00490606235802482ff00a41f7417d805207ba0bdc00b037505e628e802482ef002c140416d9e1e0092094c129004905ae1478024819b0334012404b8052012a063c0c7004901fe014807e810b021401241678016207a0b2c6cf0049058e1e0802482bb002c0c3415b80161d920acc00b03bd055e005840482ab002c3a6415180161f5a0a7c2e10049052e80b80248293237401241458052233a0a1cbdf004905068b18024827f059c012413d80521eaa09dc2b7004904e64018024826f10fc012413587f60092099c191004904c6005813c825f002c812412b84fa0092090d2010049047600582f4823745940124115a3c6) (ReplayFast.packedGroup 6 0x1182004c003002210ac00681cd044d0006004800b02e2003c00080a702aa039401f40038012002c0b88a6500de000c24280011a4d004e00b8013001a00043d38106802700240058171002600a45324013801605c400a8caf1f52004a00ac29b0131004600680110015004e004800b02e2003c0008125018d00360058015063a004c19a800f02e2006401482ef0286003400b82850526047c8ae83bd077210ac23483810055005e00780010bc10036001800b0032004c01482ef02860b0c0b88015063a0ce4007800105da003400b847f022201cc2f040158012000c0028015001605c40098339001e00641a3809905de050c04b836f003611fc00b83b9093e003200dc0010026003c01e8143022230ac006807280330014004800b066a32240164013801605c400940159132002a009c00b1132000c0048a65090a004c037800f000233b2009c009036d003e0058171001e004c04786c700de005200bc00908ee263c52b8a2d0062292a00ac003002e11fc00a4017801200040058ccb022207a41b74015801229aa009c013001e03e401c86c7010a0024002800b07f205da009c00f01f20a440098f4d08aa0fac2b4800501f23fac013400f802a003c00582c3002305c4008400f801605c400a800f171e3eec00b400f8006002400581710eb6023c13f847f0032003c0c9815d01a2007a007c003000202f40074019801632bc08f8017a1de08dc0084015802a1d6c00e40158012000c01c885d0002002c0b88a65090a005491c8110802b0024001800b02e22994242803910ba000407b8f750221003e160811480030014004800f0016005c00d89f903164484002801b0316000400c800b002a3cec2a1856b1e49007e1b78dba802b000c004800f0036062c5328485000200dc00580190636015401c905f002a099c81688e2802b0024001800b09120dbc00a815505823b7a00cc01b0002002c0c5801880370014000801f0e8200140048003003e006c000800b001e0df418f80550c96404c3c1808f0a2215a4069801502aa02f40b789f91d6a3654032810108fe012200fc00b0002017430a800f003e05bc40e401f800a4a4200dc0050016000402e86150032006c948881c8037002c000801900ba003c02c904b075a15aa00cc00521aa0062000c00f003605bc0028009003e002c007801b00220cd428685090b9e435415586b706fa0c7c2cb853b004208fc14e82a30dd240bc02d80fb036a01ac0278033043203c409783cb00020ed4041401f8012002c007801b0022007c286802905de0e44011837d0b2e0c8c4c78a57145a01145254023801200140bb401f801e05ba00dc01b077a0e44148401b801e006c00e83ff0722085a00ec009000a003c0bb401b800a002c048801b0b9e1434089800b05860c6c1d691211f41006e002800b06fa0ffc29d8391049a185c44c8658803300142e78509063e134200bc0d502ed0046011800900060ebc535400f82e2002a006c42b067200341f5828b050a01fa006c28d050e01fa005c00d0016273a006c00300161b6c057400b801a023c001801f001500360018011001e2584020800d0b2e009403b40118022204c007830506220c2c18a84cd08322c0454886210c9e170c5b2800d0b820632008c00502e6004400b8119059d005e00b85e10022003c002806105a1005e00b8393005e006a00bc0390286003c35b82ab0016005c01a80f501ba0e041c880b7014217a486782910032448200bc03900360e4400b8ec31c3e04b4728401b800a00440b98039001e10ec238842f059e417c0468673106e015c00e83ad0ccd00460028003002205cc00d811910a23ac434c8eae80370044426802f00360e0422a8043074500460b9800f00222d8c00d884d005f062c8e64011800a05a408b811910a200bc1cd8010805f2b4c0858fd90eb61f7200dc0030072003c155800b02fa0b0400d809710e5006e00d8002803f1b6c0c4401d8112021c54e4011800a0984167885102d5002e008800b003a061c00f8002803b002c04080110e1e1c2489b818680170044005801d019600bc3878709031a2584051402f8006007400880cb003f03ac2428120803b000c00582ab0022007c05c80df098a1edc8d884790c5203fc38d88130f0e00740be401f801600444b085b508c6028c310863b0992046c2df871b0f0e037c00ec0030f6e12140758443098603fc2128813070210ea005c00900061adc15580110582007405f80cb030602d40a684c5090a03ac28d831518e61c6c287806d0f0e03fc0058425084e02dc40981f5087600e427d8381071e025c24e8489007a0b941748160803b000c16080110616037c06280b3065e1c74043813b05ba1ce405c831303e10046001800501c60c2c04780a3001e1d6c05c80e902361c6c3a1801d057e01ec012802f1071003e0028050801301bc008800f0012033404780a28023007c008808f0135007e0af801f011e05cc008800f00120df454e85970255007e00880090152139c4b0801f026e2b3a00fc961002a0032008c00f001202240c085eb026a0b4c084400f815e002405280a90292000c82380090d9a282c00789dd029e00e44fb400f801202a405284e7069e26ac00a899d10ee04fc06782dd05a61c0c39a8138801300244f3400d80061d9c0514009801a0024001400d811e411c007801101aa)) (q (ReplayFast.packedGroup 1 0xf4c1c488e108a9001600280110006002c0b8800d0f4e02f47ba923907d6001c180804a8003021400180110856003c23480130562000400480f30712) (ReplayFast.packedGroup 0 0xb001e00340b880130006004423480050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28203 : (runProg 6 (evenMask 217) (s28203,get4 s28203 0) p28203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 10] [12] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h63 h64 h72 h76 h78 h80 h84 h88 h100 h103 h108 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28203 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4122 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1143 u88 88),(R Z5187 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2033,Z5977,Z2033,Z2033⟩,⟨Z2872,(R Z7154 u108 108),Z2872,Z2872⟩⟩,⟨⟨Z244,(R (R Z4511 u63 63) u127 127),Z244,Z244⟩,⟨Z1383,Z5436,Z1383,Z1383⟩,⟨Z2254,(R (R Z6452 u24 24) u88 88),Z2254,Z2254⟩,⟨Z3052,(R (R Z7506 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4761 u72 72) u78 78),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1498 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2493 49),Z6773,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1799 100),Z5796,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2668 100),(R Z6952 u108 108),(R u100 Z2668 100),(R u100 Z2668 100)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4182 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1194,Z5231,Z1194,Z1194⟩,⟨(R u100 Z2073 100),(R (R Z6056 u24 24) u88 88),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2946,(R (R (R Z7231 u24 24) u88 88) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z307,(R (R Z4618 u63 63) u127 127),Z307,Z307⟩,⟨Z1411,(R Z5484 u103 103),Z1411,Z1411⟩,⟨(R u109 Z2317 109),(R (R Z6484 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3080,(R (R Z7572 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R Z561 u76 76),(R Z4809 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1531 93),Z5645,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),(R (R Z6818 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3458⟩,⟨⟨(R Z933 u84 84),(R Z5104 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1867 100),(R Z5820 u103 103),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2752,Z6986,Z2752,Z2752⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4320,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1304,Z5256,Z1304,Z1304⟩,⟨Z2158,(R (R Z6186 u24 24) u88 88),Z2158,Z2158⟩,⟨Z2984,Z7287,Z2984,Z2984⟩⟩,⟨⟨(R Z352 u103 103),Z4667,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 (R u12 Z1433 12) 20),(R (R Z5507 u63 63) u127 127),(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u45 Z2334 45),Z6713,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3183,(R (R Z7658 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4842 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1606,Z5694,Z1606,Z1606⟩,⟨(R u113 Z2556 113),(R Z6865 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3564⟩,⟨⟨(R u20 Z997 20),(R Z5133 u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1946,Z5840,Z1946,Z1946⟩,⟨Z2779,Z7037,Z2779,Z2779⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4426,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1345,Z5295,Z1345,Z1345⟩,⟨Z2199,Z6270,Z2199,Z2199⟩,⟨Z3009,(R Z7355 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4719 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),Z6748,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 (R Z3285 u63 63) 64),(R Z7716 u108 108),(R u64 (R Z3285 u63 63) 64),(R u64 (R Z3285 u63 63) 64)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4877 u72 72) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1735 u36 36),Z5735,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2605 113),Z6913,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩,⟨⟨(R u93 Z1077 93),(R (R Z5168 u78 78) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1973,Z5857,Z1973,Z1973⟩,⟨(R (R Z2837 u103 103) u127 127),Z7101,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4138 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5191 u63 63) u78 78) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2040,Z5996,Z2040,Z2040⟩,⟨(R Z2889 u88 88),(R (R Z7176 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z262,(R (R Z4550 u63 63) u127 127),Z262,Z262⟩,⟨Z1391,Z5449,Z1391,Z1391⟩,⟨(R Z2263 u36 36),(R (R Z6460 u24 24) u88 88),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u64 Z3057 64),(R (R Z7510 u24 24) u88 88),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z4766 u72 72) u78 78),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1502 29),(R (R Z5624 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),Z6777,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3397⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5061 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1845 100),(R (R Z5801 u63 63) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2708 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4187 u63 63) u78 78) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1198 u88 88),(R Z5239 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2090 45),(R Z6075 u108 108),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2962,(R Z7241 u108 108),Z2962,Z2962⟩⟩,⟨⟨Z320,(R Z4627 u103 103),Z320,Z320⟩,⟨(R u20 Z1415 20),Z5491,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2321 109),(R Z6508 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7582,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4813 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1554 29),(R (R Z5651 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),(R (R Z6823 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3464⟩,⟨⟨(R u20 Z945 20),(R Z5113 u78 78),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u45 Z1873 45),(R Z5825 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2764,(R Z7002 u108 108),Z2764,Z2764⟩,Z3764⟩⟩,⟨⟨⟨Z88,Z4344,Z88,Z88⟩,⟨Z1322,(R Z5277 u103 103),Z1322,Z1322⟩,⟨Z2180,Z6192,Z2180,Z2180⟩,⟨Z2988,Z7316,Z2988,Z2988⟩⟩,⟨⟨Z366,(R (R Z4672 u63 63) u127 127),Z366,Z366⟩,⟨Z1452,Z5527,Z1452,Z1452⟩,⟨(R u45 Z2338 45),Z6720,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3208 u128 128),(R (R Z7663 u24 24) u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4851 u72 72) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5700,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2576 49),(R Z6894 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3572⟩,⟨⟨(R u20 Z1004 20),(R Z5141 u78 78),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1950,Z5844,Z1950,Z1950⟩,⟨Z2783,Z7049,Z2783,Z2783⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4446,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1349,Z5300,Z1349,Z1349⟩,⟨Z2235,(R (R Z6354 u24 24) u88 88),Z2235,Z2235⟩,⟨Z3029,Z7375,Z3029,Z3029⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4727 u63 63) u127 127),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1486 93),Z5582,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z6753,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3320,(R Z7749 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u100 Z1750 100),Z5741,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2615 113),(R (R Z6920 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3644⟩,⟨⟨Z1095,(R Z5172 u78 78),Z1095,Z1095⟩,⟨Z1980,Z5863,Z1980,Z1980⟩,⟨Z2841,(R (R (R Z7111 u24 24) u88 88) u108 108),Z2841,Z2841⟩,(R (R Z4019 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4155 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z5218,Z1167,Z1167⟩,⟨Z2050,Z6014,Z2050,Z2050⟩,⟨Z2893,Z7212,Z2893,Z2893⟩⟩,⟨⟨Z292,Z4594,Z292,Z292⟩,⟨Z1395,(R (R Z5463 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u45 Z2302 45),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3064 64),(R Z7524 u108 108),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z551,(R Z4772 u72 72),Z551,Z551⟩,⟨(R u29 Z1506 29),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),(R Z6799 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3434⟩,⟨⟨(R u20 Z897 20),(R (R (R Z5072 u63 63) u78 78) u127 127),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u100 Z1851 100),Z5808,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2720 113),(R (R Z6974 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4206,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1255 29),Z5245,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z6102,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2970,Z7249,Z2970,Z2970⟩⟩,⟨⟨Z325,(R Z4643 u103 103),Z325,Z325⟩,⟨(R u12 Z1423 12),Z5499,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2325 109),Z6584,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7637 u24 24) u88 88),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4829 u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1565 29),Z5675,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),(R (R Z6827 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3510⟩,⟨⟨(R Z983 u84 84),(R Z5120 u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1924,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1924,Z1924⟩,⟨Z2771,(R Z7009 u108 108),Z2771,Z2771⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4360,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1330,Z5283,Z1330,Z1330⟩,⟨(R Z2185 u108 108),Z6210,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2992,(R (R Z7335 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4691 u63 63) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5559 u103 103),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2358 109),Z6732,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3277 64),(R (R Z7673 u24 24) u88 88),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5707 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z6905 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3595⟩,⟨⟨(R (R u20 Z1014 20) u24 24),(R (R Z5157 u78 78) u103 103),(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1962,Z5848,Z1962,Z1962⟩,⟨Z2787,Z7059,Z2787,Z2787⟩,Z3877⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4466 u63 63) u127 127),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1355,Z5308,Z1355,Z1355⟩,⟨(R Z2239 u108 108),(R (R Z6404 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3041,Z7491,Z3041,Z3041⟩⟩,⟨⟨Z495,(R (R Z4732 u63 63) u127 127),Z495,Z495⟩,⟨(R u93 Z1490 93),(R (R Z5586 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u64 Z2441 64),Z6761,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3335,(R Z7798 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1756,Z5748,Z1756,Z1756⟩,⟨Z2628,Z6926,Z2628,Z2628⟩,Z3672⟩,⟨⟨(R Z1119 u24 24),(R Z5176 u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1986,(R (R Z5868 u63 63) u127 127),Z1986,Z1986⟩,⟨Z2846,Z7120,Z2846,Z2846⟩,(R Z4035 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4166 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1187,Z5226,Z1187,Z1187⟩,⟨(R Z2056 u36 36),Z6034,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u113 Z2928 113),Z7225,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4608,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1407,Z5476,Z1407,Z1407⟩,⟨(R u109 Z2313 109),(R (R Z6476 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3069 64),(R (R Z7567 u24 24) u88 88),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z557,(R (R (R Z4783 u63 63) u72 72) u127 127),Z557,Z557⟩,⟨(R u29 Z1510 29),Z5636,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2515 113),Z6807,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3452⟩,⟨⟨Z928,(R Z5098 u78 78),Z928,Z928⟩,⟨(R u100 Z1860 100),Z5814,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2743,(R (R Z6979 u24 24) u88 88),Z2743,Z2743⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4247,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1286 93),Z5251,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z6154,Z2151,Z2151⟩,⟨Z2978,(R Z7274 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4651,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5503,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u45 Z2330 45),(R Z6630 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7644 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4835 u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1582 93),(R Z5682 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),Z6835,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3531⟩,⟨⟨Z988,(R Z5124 u78 78),Z988,Z988⟩,⟨Z1937,(R Z5835 u103 103),Z1937,Z1937⟩,⟨Z2775,(R Z7016 u108 108),Z2775,Z2775⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4367 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1337,(R Z5287 u103 103),Z1337,Z1337⟩,⟨Z2189,(R (R Z6248 u24 24) u88 88),Z2189,Z2189⟩,⟨Z2996,Z7345,Z2996,Z2996⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4707 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1472 29),(R Z5563 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2381 u78 78),Z6737,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u64 Z3281 64),Z7692,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4872 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5728 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),Z6909,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3619⟩,⟨⟨(R u29 Z1056 29),(R Z5162 u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1968,(R (R Z5852 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2820,Z7082,Z2820,Z2820⟩,Z3888⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4486,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1368,(R (R Z5312 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2245,Z6428,Z2245,Z2245⟩,⟨(R Z3048 u127 127),(R (R Z7502 u24 24) u88 88),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4756 u72 72) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1494 93),(R Z5600 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2476 80),Z6769,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3361,(R Z7830 u108 108),Z3361,Z3361⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z4899 u72 72),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R Z1787 u36 36),(R (R Z5752 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2660 100),Z6946,(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3679⟩,⟨⟨Z1128,(R Z5183 u78 78),Z1128,Z1128⟩,⟨Z1999,(R (R Z5872 u63 63) u127 127),Z1999,Z1999⟩,⟨(R u64 Z2854 64),Z7143,(R u64 Z2854 64),(R u64 Z2854 64)⟩,(R Z4044 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4123 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1144 u88 88),(R Z5188 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2034,(R (R Z5982 u24 24) u88 88),Z2034,Z2034⟩,⟨Z2878,(R Z7155 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z247,Z4526,Z247,Z247⟩,⟨Z1388,Z5437,Z1388,Z1388⟩,⟨(R u12 Z2255 12),(R (R Z6454 u24 24) u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u64 Z3053 64),(R (R Z7507 u24 24) u88 88),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4763 u72 72) u78 78),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1499 93),Z5618,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2502 49),Z6774,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3393⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5058 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1800 100),Z5797,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2671 100),Z6954,(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3691⟩⟩,⟨⟨⟨Z35,(R Z4183 u78 78),Z35,Z35⟩,⟨(R Z1195 u88 88),Z5232,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6058,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2953,(R (R Z7235 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨Z308,(R (R Z4619 u63 63) u127 127),Z308,Z308⟩,⟨Z1412,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1412,Z1412⟩,⟨(R u109 Z2318 109),(R (R Z6486 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3082,(R (R Z7573 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R Z562 u76 76),(R Z4810 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1533 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2521 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3460⟩,⟨⟨Z934,(R (R Z5107 u78 78) u103 103),Z934,Z934⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5821 u103 103),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2754,Z6987,Z2754,Z2754⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4334,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,(R (R Z5257 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2159,(R (R Z6188 u24 24) u88 88),Z2159,Z2159⟩,⟨Z2985,(R (R Z7308 u24 24) u88 88),Z2985,Z2985⟩⟩,⟨⟨Z354,Z4668,Z354,Z354⟩,⟨Z1440,(R (R Z5508 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u45 Z2335 45),Z6714,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3205 u128 128),(R (R (R Z7660 u24 24) u88 88) u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4844 u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5695,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2557 113),Z6884,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3566⟩,⟨⟨(R u20 Z998 20),(R Z5136 u78 78),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1947,Z5841,Z1947,Z1947⟩,⟨Z2780,(R (R Z7041 u24 24) u88 88),Z2780,Z2780⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4436,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1346,Z5296,Z1346,Z1346⟩,⟨Z2209,Z6282,Z2209,Z2209⟩,⟨(R Z3020 u63 63),Z7360,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4720 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1483 29),Z5578,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2393 45),Z6750,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 (R Z3286 u63 63) 64),(R Z7734 u108 108),(R u64 (R Z3286 u63 63) 64),(R u64 (R Z3286 u63 63) 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4879 u72 72) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1736 u36 36),Z5736,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2612 113),Z6914,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3637⟩,⟨⟨(R u93 Z1082 93),(R (R Z5169 u78 78) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1974,(R (R Z5859 u63 63) u127 127),Z1974,Z1974⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7107 u24 24) u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4140 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,(R (R (R Z5192 u63 63) u78 78) u127 127),Z1148,Z1148⟩,⟨Z2044,Z6000,Z2044,Z2044⟩,⟨(R (R Z2890 u88 88) u128 128),Z7177,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z263,(R (R Z4551 u63 63) u127 127),Z263,Z263⟩,⟨Z1392,(R (R Z5453 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u45 Z2297 45),(R (R Z6462 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3058 64),(R Z7515 u108 108),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R (R Z4767 u63 63) u72 72) u78 78) u127 127),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1503 29),(R Z5627 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2508 113),Z6793,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3399⟩,⟨⟨Z883,(R Z5064 u78 78),Z883,Z883⟩,⟨(R u100 Z1847 100),Z5804,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2713 113),(R Z6964 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4188 u63 63) u78 78) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1199 u88 88),Z5240,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2110 109),(R Z6076 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2964,Z7243,Z2964,Z2964⟩⟩,⟨⟨Z322,(R Z4635 u103 103),Z322,Z322⟩,⟨(R u12 Z1416 12),Z5492,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2322 109),Z6528,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3100 u128 128),Z7584,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4823 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1555 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),(R (R Z6824 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3467⟩,⟨⟨Z953,(R (R (R Z5114 u63 63) u78 78) u127 127),Z953,Z953⟩,⟨(R u109 Z1905 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z7003,Z2768,Z2768⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4350,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1327,Z5279,Z1327,Z1327⟩,⟨Z2182,Z6200,Z2182,Z2182⟩,⟨Z2989,(R (R Z7320 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4686,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5541 u63 63) u127 127),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2339 45),(R Z6724 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3209,(R (R Z7665 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4852 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5701 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),Z6901,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3575⟩,⟨⟨(R u20 Z1005 20),(R Z5144 u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1953,Z5845,Z1953,Z1953⟩,⟨Z2784,Z7050,Z2784,Z2784⟩,Z3874⟩⟩,⟨⟨⟨Z139,Z4449,Z139,Z139⟩,⟨Z1350,(R (R Z5302 u63 63) u127 127),Z1350,Z1350⟩,⟨(R Z2236 u108 108),(R (R Z6356 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3033,(R Z7381 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4728 u63 63) u127 127),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1487 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2412 109),Z6756,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3325,(R Z7752 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z756 80),(R Z4886 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u100 Z1751 100),(R (R Z5742 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2616 113),Z6921,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3645⟩,⟨⟨Z1114,(R Z5173 u78 78),Z1114,Z1114⟩,⟨Z1981,(R (R Z5865 u63 63) u127 127),Z1981,Z1981⟩,⟨(R u64 Z2842 64),(R (R Z7112 u24 24) u88 88),(R u64 Z2842 64),(R u64 Z2842 64)⟩,(R (R Z4020 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4156 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1169 u24 24),Z5219,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2052 u36 36),Z6018,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u49 Z2895 49),Z7213,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4604,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1396,(R Z5473 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2303 45),(R (R Z6470 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3065 64),Z7529,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z554,(R Z4775 u72 72),Z554,Z554⟩,⟨(R u29 Z1507 29),Z5632,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),Z6800,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3436⟩,⟨⟨Z908,(R Z5093 u78 78),Z908,Z908⟩,⟨(R u100 Z1854 100),Z5809,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2726 113),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4219,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1266 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2133,(R (R Z6122 u24 24) u88 88),Z2133,Z2133⟩,⟨Z2973,(R Z7265 u108 108),Z2973,Z2973⟩⟩,⟨⟨Z340,(R (R (R Z4646 u63 63) u103 103) u127 127),Z340,Z340⟩,⟨(R u20 Z1424 20),Z5500,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2326 109),Z6586,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7638 u24 24) u88 88),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4830 u72 72) u103 103),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1567 29),(R (R Z5679 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),Z6831,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3512⟩,⟨⟨(R Z984 u84 84),(R Z5121 u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1925,(R Z5832 u103 103),Z1925,Z1925⟩,⟨Z2772,Z7011,Z2772,Z2772⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4362,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1333,(R (R Z5284 u63 63) u127 127),Z1333,Z1333⟩,⟨(R Z2186 u108 108),Z6212,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2993,(R (R (R Z7336 u24 24) u88 88) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4692 u63 63) u127 127),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1468 29),(R Z5560 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),Z6734,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3278 64),(R (R Z7674 u24 24) u88 88),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z688,(R (R Z4868 u72 72) u103 103),Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5717 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z6906,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3613⟩,⟨⟨(R (R u20 Z1015 20) u24 24),(R Z5158 u78 78),(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1963,(R (R Z5849 u63 63) u127 127),Z1963,Z1963⟩,⟨Z2797,(R Z7061 u108 108),Z2797,Z2797⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4467 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1356,(R (R Z5309 u63 63) u127 127),Z1356,Z1356⟩,⟨(R Z2240 u108 108),Z6408,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3045,(R Z7494 u108 108),Z3045,Z3045⟩⟩,⟨⟨Z505,(R (R Z4751 u72 72) u78 78),Z505,Z505⟩,⟨(R u93 Z1491 93),(R Z5590 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u64 Z2452 64),Z6766,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3337,(R Z7801 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z4894 u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨Z1763,(R (R Z5749 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u20 Z2646 20),Z6927,(R u20 Z2646 20),(R u20 Z2646 20)⟩,Z3674⟩,⟨⟨Z1120,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1120,Z1120⟩,⟨Z1987,Z5869,Z1987,Z1987⟩,⟨(R u64 Z2848 64),(R Z7121 u108 108),(R u64 Z2848 64),(R u64 Z2848 64)⟩,(R Z4036 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4167 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1190,Z5228,Z1190,Z1190⟩,⟨(R u100 Z2067 100),Z6046,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u113 Z2934 113),(R (R Z7227 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4612,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1408,Z5478,Z1408,Z1408⟩,⟨(R u109 Z2314 109),(R (R Z6478 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3070 64),(R (R Z7568 u24 24) u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z558,(R Z4800 u72 72),Z558,Z558⟩,⟨(R u93 Z1527 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),(R Z6811 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3454⟩,⟨⟨(R Z930 u84 84),(R Z5099 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1863 100),(R (R Z5815 u63 63) u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2748,Z6982,Z2748,Z2748⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4250 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1287 93),Z5252,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,Z6170,Z2152,Z2152⟩,⟨Z2979,(R Z7275 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4652,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u12 Z1429 12),Z5504,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2331 45),(R Z6636 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4836 u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1590 93),(R Z5685 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),Z6848,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3533⟩,⟨⟨(R u20 Z991 20),(R Z5125 u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1940,(R (R (R Z5836 u63 63) u103 103) u127 127),Z1940,Z1940⟩,⟨Z2776,(R Z7017 u108 108),Z2776,Z2776⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4368 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1341,(R Z5288 u103 103),Z1341,Z1341⟩,⟨Z2191,Z6250,Z2191,Z2191⟩,⟨Z2997,(R Z7346 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4708 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R Z6741 u108 108),Z2382,Z2382⟩,⟨(R u64 Z3282 64),(R Z7705 u108 108),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4873 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1712,(R Z5729 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2602 113),(R Z6910 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩,⟨⟨(R u29 Z1057 29),(R Z5163 u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1969,Z5854,Z1969,Z1969⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7083 u24 24) u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z3889⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4502,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1374,Z5426,Z1374,Z1374⟩,⟨(R u12 Z2246 12),Z6440,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3049,(R (R Z7503 u24 24) u88 88),Z3049,Z3049⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4757 u72 72) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1495 93),Z5601,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6770,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3382,Z7840,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R (R Z4900 u63 63) u72 72) u127 127),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1788 u36 36),(R Z5791 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2662 100),(R (R Z6947 u24 24) u88 88),(R u100 Z2662 100),(R u100 Z2662 100)⟩,Z3680⟩,⟨⟨Z1131,(R Z5184 u78 78),Z1131,Z1131⟩,⟨Z2001,Z5964,Z2001,Z2001⟩,⟨(R u64 Z2857 64),(R Z7145 u108 108),(R u64 Z2857 64),(R u64 Z2857 64)⟩,(R (R (R Z4046 u63 63) u72 72) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4130 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z5189 u63 63) u78 78) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2038,(R (R Z5984 u24 24) u88 88),Z2038,Z2038⟩,⟨(R Z2887 u128 128),(R Z7156 u108 108),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z258,Z4530,Z258,Z258⟩,⟨Z1389,Z5438,Z1389,Z1389⟩,⟨(R u12 Z2258 12),(R (R Z6456 u24 24) u88 88),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3055,(R (R Z7508 u24 24) u88 88),Z3055,Z3055⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4764 u72 72) u78 78),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1500,Z5620,Z1500,Z1500⟩,⟨(R u49 Z2505 49),Z6775,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3394⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5059 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1801 100),Z5799,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2676 u84 84),Z6956,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4184 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1196 u88 88),(R (R Z5234 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,Z6072,Z2083,Z2083⟩,⟨Z2958,(R (R Z7236 u24 24) u88 88),Z2958,Z2958⟩⟩,⟨⟨Z309,(R (R Z4620 u63 63) u127 127),Z309,Z309⟩,⟨Z1413,Z5489,Z1413,Z1413⟩,⟨(R u109 Z2319 109),(R (R Z6488 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3087,(R (R Z7575 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R Z563 u76 76),(R Z4811 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1535 93),Z5647,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),(R (R Z6821 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3462⟩,⟨⟨Z936,(R Z5109 u78 78),Z936,Z936⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R (R Z5822 u63 63) u103 103) u127 127),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2762,(R Z6994 u108 108),Z2762,Z2762⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4336,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1316,Z5264,Z1316,Z1316⟩,⟨Z2161,Z6190,Z2161,Z2161⟩,⟨Z2986,Z7310,Z2986,Z2986⟩⟩,⟨⟨Z357,(R (R Z4670 u63 63) u127 127),Z357,Z357⟩,⟨Z1443,Z5516,Z1443,Z1443⟩,⟨(R u45 Z2336 45),Z6715,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3206 u128 128),(R (R Z7661 u24 24) u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4847 u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u80 Z1638 80),(R (R Z5697 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2558 113),Z6885,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3569⟩,⟨⟨(R u20 Z999 20),(R (R (R Z5137 u63 63) u78 78) u127 127),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1948,(R (R Z5842 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2781,Z7042,Z2781,Z2781⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4438 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1347,(R (R Z5297 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2211,Z6349,Z2211,Z2211⟩,⟨Z3023,Z7362,Z3023,Z3023⟩⟩,⟨⟨Z455,Z4722,Z455,Z455⟩,⟨(R u93 Z1484 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z6751,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3290 64),Z7739,(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4880 u72 72) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1737,(R (R Z5737 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2613 113),Z6918,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3639⟩,⟨⟨(R u93 Z1083 93),(R (R Z5170 u78 78) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1975,(R (R Z5861 u63 63) u127 127),Z1975,Z1975⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7109 u24 24) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R Z4015 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4142 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1160,Z5213,Z1160,Z1160⟩,⟨Z2045,(R Z6004 u108 108),Z2045,Z2045⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7181 u108 108),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z267,(R (R Z4552 u63 63) u127 127),Z267,Z267⟩,⟨Z1393,Z5460,Z1393,Z1393⟩,⟨(R u45 Z2298 45),(R (R Z6464 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3060,Z7516,Z3060,Z3060⟩⟩,⟨⟨Z531,(R Z4769 u72 72),Z531,Z531⟩,⟨(R u29 Z1504 29),(R Z5628 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3432⟩,⟨⟨(R u20 Z894 20),(R (R Z5065 u78 78) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u100 Z1848 100),(R (R Z5806 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2714 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4194,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1200,Z5241,Z1200,Z1200⟩,⟨(R u109 Z2115 109),Z6080,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,Z7244,Z2965,Z2965⟩⟩,⟨⟨Z323,(R Z4636 u103 103),Z323,Z323⟩,⟨(R u12 Z1419 12),(R (R Z5493 u63 63) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2323 109),Z6536,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7635 u24 24) u88 88),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u12 Z569 12),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1556 29),Z5660,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R (R Z6825 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3495⟩,⟨⟨Z979,(R Z5116 u78 78),Z979,Z979⟩,⟨(R u109 Z1906 109),(R Z5828 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z7005,Z2769,Z2769⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4354,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1328,Z5281,Z1328,Z1328⟩,⟨(R Z2183 u108 108),(R Z6206 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2990,(R (R Z7332 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4689 u63 63) u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5551 u103 103),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2356 109),Z6726,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3275 64),(R (R (R Z7667 u24 24) u88 88) u108 108),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4856 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5704 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z6903,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3589⟩,⟨⟨(R u20 Z1009 20),(R Z5145 u78 78),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1956,(R (R Z5846 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2785,(R (R Z7056 u24 24) u88 88),Z2785,Z2785⟩,Z3875⟩⟩,⟨⟨⟨Z141,Z4451,Z141,Z141⟩,⟨Z1353,(R (R Z5306 u63 63) u127 127),Z1353,Z1353⟩,⟨(R Z2237 u108 108),(R Z6374 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3034,(R (R Z7489 u24 24) u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4730 u63 63) u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1488 93),Z5584,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),(R Z6757 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3327,(R Z7769 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z758 80),(R Z4887 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u100 Z1753 100),(R (R Z5746 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2617 113),Z6923,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3647⟩,⟨⟨(R Z1116 u24 24),(R Z5174 u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1983,Z5866,Z1983,Z1983⟩,⟨Z2843,(R (R Z7114 u24 24) u88 88),Z2843,Z2843⟩,(R Z4022 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4159 u78 78) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1172 u24 24),Z5220,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2053 u36 36),Z6030,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u113 Z2921 113),(R (R Z7215 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4606,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1405,Z5474,Z1405,Z1405⟩,⟨(R u45 Z2306 45),(R (R Z6472 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3066,(R Z7548 u108 108),Z3066,Z3066⟩⟩,⟨⟨Z555,(R Z4777 u72 72),Z555,Z555⟩,⟨(R u29 Z1508 29),Z5633,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2513 113),Z6802,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3437⟩,⟨⟨Z926,(R Z5096 u78 78),Z926,Z926⟩,⟨(R u100 Z1856 100),(R (R Z5810 u63 63) u127 127),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2731,(R (R Z6976 u24 24) u88 88),Z2731,Z2731⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4230,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1267 29),Z5249,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,Z6136,Z2136,Z2136⟩,⟨Z2975,Z7267,Z2975,Z2975⟩⟩,⟨⟨Z343,(R (R (R Z4647 u63 63) u103 103) u127 127),Z343,Z343⟩,⟨(R u12 Z1425 12),Z5501,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2328 109),Z6592,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7639 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4831 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1580 93),(R Z5680 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R Z6832 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3528⟩,⟨⟨(R Z985 u84 84),(R Z5122 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1931,(R Z5833 u103 103),Z1931,Z1931⟩,⟨Z2773,Z7013,Z2773,Z2773⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4364,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1335,(R Z5285 u103 103),Z1335,Z1335⟩,⟨Z2187,Z6238,Z2187,Z2187⟩,⟨Z2994,(R (R Z7337 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z406,(R (R Z4705 u63 63) u127 127),Z406,Z406⟩,⟨(R u29 Z1469 29),(R Z5561 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2361 109),Z6735,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3279 64),(R (R Z7678 u24 24) u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4869 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5722,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),Z6907,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3615⟩,⟨⟨Z1042,(R Z5159 u78 78),Z1042,Z1042⟩,⟨Z1966,Z5850,Z1966,Z1966⟩,⟨Z2803,Z7064,Z2803,Z2803⟩,Z3879⟩⟩,⟨⟨⟨Z218,(R (R Z4468 u63 63) u127 127),Z218,Z218⟩,⟨Z1358,Z5310,Z1358,Z1358⟩,⟨Z2241,Z6416,Z2241,Z2241⟩,⟨(R Z3046 u127 127),Z7495,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4754 u72 72) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1492 93),Z5593,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2457 u16 16),(R (R Z6767 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3339,(R Z7820 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨Z1765,Z5750,Z1765,Z1765⟩,⟨(R Z2649 u36 36),Z6928,(R Z2649 u36 36),(R Z2649 u36 36)⟩,Z3675⟩,⟨⟨(R Z1121 u24 24),(R Z5180 u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1996,(R (R Z5870 u63 63) u127 127),Z1996,Z1996⟩,⟨(R u64 Z2851 64),Z7125,(R u64 Z2851 64),(R u64 Z2851 64)⟩,(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4176 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1192,Z5229,Z1192,Z1192⟩,⟨(R u100 Z2068 100),Z6048,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u113 Z2939 113),(R (R Z7229 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z300,Z4614,Z300,Z300⟩,⟨Z1409,(R (R Z5480 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u109 Z2315 109),(R (R Z6480 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3071 64),(R (R Z7570 u24 24) u88 88),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4804 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1528 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),Z6812,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3455⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5101 u63 63) u78 78) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R Z5816 u63 63) u127 127),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2749,Z6984,Z2749,Z2749⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4251 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1292 93),Z5254,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z6178,Z2156,Z2156⟩,⟨Z2982,(R Z7276 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4664,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R (R Z5505 u63 63) u127 127),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u45 Z2332 45),Z6676,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,(R (R Z7652 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z4837 u63 63) u72 72) u127 127),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1591 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2554 113),(R Z6856 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3534⟩,⟨⟨(R u20 Z992 20),(R (R (R Z5126 u63 63) u78 78) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1943,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1943,Z1943⟩,⟨Z2777,(R Z7018 u108 108),Z2777,Z2777⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4418 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1343,(R Z5289 u103 103),Z1343,Z1343⟩,⟨Z2197,Z6252,Z2197,Z2197⟩,⟨Z2998,Z7348,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z441 65),Z4714,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),Z5567,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),Z6742,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3283 64),Z7707,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z696,(R Z4874 u72 72),Z696,Z696⟩,⟨(R Z1733 u36 36),(R (R (R Z5731 u63 63) u103 103) u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2603 113),Z6911,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5164 u63 63) u78 78) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1971,Z5855,Z1971,Z1971⟩,⟨(R Z2835 u127 127),Z7089,(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R (R Z3978 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4506,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1380,(R (R Z5430 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u12 Z2249 12),(R (R Z6449 u24 24) u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3050 u127 127),(R (R Z7504 u24 24) u88 88),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4759 u72 72) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1496 93),Z5605,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),Z6771,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3384⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4901 u72 72),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1789 u36 36),(R Z5792 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2665,Z6948,Z2665,Z2665⟩,Z3684⟩,⟨⟨Z1140,(R Z5185 u78 78),Z1140,Z1140⟩,⟨Z2030,Z5965,Z2030,Z2030⟩,⟨Z2867,Z7148,Z2867,Z2867⟩,(R (R (R Z4047 u63 63) u72 72) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4132 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,(R Z5190 u78 78),Z1146,Z1146⟩,⟨Z2039,Z5988,Z2039,Z2039⟩,⟨(R (R Z2888 u88 88) u128 128),Z7159,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z261,Z4546,Z261,Z261⟩,⟨Z1390,(R (R Z5442 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u12 Z2261 12),(R (R Z6458 u24 24) u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3056,(R (R Z7509 u24 24) u88 88),Z3056,Z3056⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4765 u72 72) u78 78),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1501 29),Z5622,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),Z6776,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5060 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),Z5800,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2681,Z6957,Z2681,Z2681⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4186 u63 63) u78 78) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1197 u88 88),Z5235,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),(R Z6073 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2959,Z7240,Z2959,Z2959⟩⟩,⟨⟨Z310,(R Z4626 u103 103),Z310,Z310⟩,⟨Z1414,Z5490,Z1414,Z1414⟩,⟨(R u109 Z2320 109),(R Z6506 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3093,(R Z7581 u108 108),Z3093,Z3093⟩⟩,⟨⟨Z564,(R (R (R Z4812 u63 63) u72 72) u127 127),Z564,Z564⟩,⟨Z1553,(R (R Z5649 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3463⟩,⟨⟨(R u20 Z941 20),(R Z5110 u78 78),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z5823 u103 103),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2763,Z7001,Z2763,Z2763⟩,Z3763⟩⟩,⟨⟨⟨Z87,Z4342,Z87,Z87⟩,⟨Z1321,(R (R Z5267 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2162,Z6191,Z2162,Z2162⟩,⟨Z2987,Z7311,Z2987,Z2987⟩⟩,⟨⟨Z360,(R (R Z4671 u63 63) u127 127),Z360,Z360⟩,⟨Z1446,(R (R Z5520 u63 63) u127 127),Z1446,Z1446⟩,⟨(R u45 Z2337 45),(R (R Z6719 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3207 u128 128),(R (R Z7662 u24 24) u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u80 Z1644 80),Z5698,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2574,(R (R Z6889 u24 24) u88 88),Z2574,Z2574⟩,Z3570⟩,⟨⟨(R u20 Z1003 20),(R (R Z5140 u78 78) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1949,Z5843,Z1949,Z1949⟩,⟨Z2782,(R Z7046 u108 108),Z2782,Z2782⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4442,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1348,Z5299,Z1348,Z1348⟩,⟨Z2212,Z6350,Z2212,Z2212⟩,⟨Z3028,(R Z7370 u108 108),Z3028,Z3028⟩⟩,⟨⟨Z459,(R (R Z4726 u63 63) u127 127),Z459,Z459⟩,⟨(R u93 Z1485 93),Z5581,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),(R (R Z6752 u24 24) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3319,(R Z7741 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4881 u72 72) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u100 Z1749 100),Z5740,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2614 113),Z6919,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3642⟩,⟨⟨Z1091,(R (R (R (R Z5171 u63 63) u78 78) u103 103) u127 127),Z1091,Z1091⟩,⟨Z1976,(R (R Z5862 u63 63) u127 127),Z1976,Z1976⟩,⟨Z2840,(R (R Z7110 u24 24) u88 88),Z2840,Z2840⟩,(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4146 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1164,Z5216,Z1164,Z1164⟩,⟨Z2046,Z6006,Z2046,Z2046⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7203 u24 24) u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z283,(R Z4591 u103 103),Z283,Z283⟩,⟨Z1394,Z5461,Z1394,Z1394⟩,⟨(R u45 Z2299 45),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3063 64),Z7518,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z550,(R Z4771 u72 72),Z550,Z550⟩,⟨(R u29 Z1505 29),(R Z5630 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),Z6795,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3433⟩,⟨⟨(R u20 Z895 20),(R Z5067 u78 78),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u100 Z1850 100),Z5807,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2719 113),(R (R Z6973 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4202,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,Z5244,Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z6086,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2968,Z7245,Z2968,Z2968⟩⟩,⟨⟨Z324,(R Z4640 u103 103),Z324,Z324⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z5498 u63 63) u127 127),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2324 109),(R Z6576 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3102 u108 108),(R (R (R Z7636 u24 24) u88 88) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4826 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1564 29),Z5674,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),(R (R Z6826 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3509⟩,⟨⟨Z980,(R Z5118 u78 78),Z980,Z980⟩,⟨(R Z1920 u103 103),(R Z5829 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,Z7007,Z2770,Z2770⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4358,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1329,Z5282,Z1329,Z1329⟩,⟨(R Z2184 u108 108),(R Z6208 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2991,(R (R Z7334 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4690 u63 63) u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5558 u63 63) u127 127),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2357 109),Z6731,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3276 64),(R (R (R Z7671 u24 24) u88 88) u108 108),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4857 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5706 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),Z6904,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3591⟩,⟨⟨(R (R u20 Z1010 20) u24 24),(R (R (R Z5147 u63 63) u78 78) u127 127),(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨Z1957,Z5847,Z1957,Z1957⟩,⟨Z2786,Z7057,Z2786,Z2786⟩,Z3876⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4462,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1354,Z5307,Z1354,Z1354⟩,⟨(R Z2238 u108 108),(R (R Z6402 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3035,Z7490,Z3035,Z3035⟩⟩,⟨⟨Z478,(R (R Z4731 u63 63) u127 127),Z478,Z478⟩,⟨(R u93 Z1489 93),(R (R Z5585 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z6760,Z2435,Z2435⟩,⟨Z3333,Z7774,Z3333,Z3333⟩⟩,⟨⟨Z776,(R (R (R Z4888 u63 63) u72 72) u127 127),Z776,Z776⟩,⟨Z1755,Z5747,Z1755,Z1755⟩,⟨Z2626,(R Z6925 u108 108),Z2626,Z2626⟩,Z3671⟩,⟨⟨(R Z1118 u24 24),(R Z5175 u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1984,(R (R Z5867 u63 63) u127 127),Z1984,Z1984⟩,⟨(R u64 Z2845 64),(R (R Z7115 u24 24) u88 88),(R u64 Z2845 64),(R u64 Z2845 64)⟩,(R Z4026 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4162 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1186,(R (R Z5221 u63 63) u127 127),Z1186,Z1186⟩,⟨(R Z2055 u36 36),Z6032,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2927 113),Z7216,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4607,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1406,Z5475,Z1406,Z1406⟩,⟨(R u45 Z2312 45),(R (R Z6474 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3068,(R Z7550 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z556,(R Z4781 u72 72),Z556,Z556⟩,⟨(R u29 Z1509 29),Z5634,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3451⟩,⟨⟨Z927,(R Z5097 u78 78),Z927,Z927⟩,⟨(R u100 Z1857 100),(R (R Z5813 u63 63) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2734,(R (R Z6977 u24 24) u88 88),Z2734,Z2734⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4240,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1281 93),(R Z5250 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,Z6152,Z2150,Z2150⟩,⟨Z2976,Z7269,Z2976,Z2976⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1426,(R (R Z5502 u63 63) u127 127),Z1426,Z1426⟩,⟨Z2329,Z6596,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7640 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4833 u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1581 93),(R Z5681 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),Z6833,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3530⟩,⟨⟨(R Z986 u84 84),(R Z5123 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1936,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1936,Z1936⟩,⟨Z2774,Z7014,Z2774,Z2774⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4366 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1336,(R Z5286 u103 103),Z1336,Z1336⟩,⟨(R Z2188 u108 108),(R (R Z6246 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2995,(R (R Z7341 u24 24) u88 88),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4706 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),(R Z5562 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2363 109),(R (R Z6736 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3280 64),Z7689,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4871 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5724 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),Z6908,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3616⟩,⟨⟨(R u29 Z1044 29),(R Z5160 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1967,(R (R Z5851 u63 63) u127 127),Z1967,Z1967⟩,⟨Z2817,Z7066,Z2817,Z2817⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4470,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,(R (R Z5311 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2243,(R Z6422 u108 108),Z2243,Z2243⟩,⟨(R Z3047 u127 127),(R (R Z7501 u24 24) u88 88),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4755 u72 72) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1493 93),Z5596,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2470 80),Z6768,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3341,(R Z7821 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4898 u72 72),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1786 u36 36),(R (R Z5751 u63 63) u127 127),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2659,Z6930,Z2659,Z2659⟩,Z3677⟩,⟨⟨Z1127,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1127,Z1127⟩,⟨Z1998,(R (R Z5871 u63 63) u127 127),Z1998,Z1998⟩,⟨Z2852,(R Z7138 u108 108),Z2852,Z2852⟩,(R Z4043 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4180 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,Z5230,Z1193,Z1193⟩,⟨Z2070,(R (R Z6054 u24 24) u88 88),Z2070,Z2070⟩,⟨Z2942,(R (R Z7230 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z304,Z4615,Z304,Z304⟩,⟨Z1410,(R Z5483 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2316 109),(R (R Z6482 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3072,(R (R (R Z7571 u24 24) u88 88) u108 108),Z3072,Z3072⟩⟩,⟨⟨(R Z560 u76 76),(R Z4808 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1530 93),Z5644,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2518 113),Z6814,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3456⟩,⟨⟨(R Z932 u84 84),(R Z5102 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5819 u103 103),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2750,(R Z6985 u108 108),Z2750,Z2750⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4318,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1293 93),Z5255,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2157,Z6182,Z2157,Z2157⟩,⟨Z2983,Z7281,Z2983,Z2983⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4666,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u12 Z1432 12),Z5506,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2333 45),Z6680,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3169 64),(R (R (R Z7653 u24 24) u88 88) u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4838 u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1593 93),Z5688,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),Z6861,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3536⟩,⟨⟨(R u20 Z993 20),(R (R Z5130 u78 78) u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1945,Z5838,Z1945,Z1945⟩,⟨Z2778,(R Z7020 u108 108),Z2778,Z2778⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4422,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1344,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1344,Z1344⟩,⟨Z2198,(R Z6266 u108 108),Z2198,Z2198⟩,⟨Z2999,Z7353,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4718 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1476 29),(R (R Z5571 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2384 45),Z6744,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3284 64),(R Z7714 u108 108),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z724,(R (R (R Z4875 u63 63) u72 72) u127 127),Z724,Z724⟩,⟨(R Z1734 u36 36),Z5734,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2604 113),Z6912,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩,⟨⟨(R u93 Z1076 93),(R (R Z5167 u78 78) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1972,(R (R Z5856 u63 63) u127 127),Z1972,Z1972⟩,⟨(R Z2836 u103 103),(R (R Z7095 u24 24) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4510 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1382,Z5434,Z1382,Z1382⟩,⟨(R u12 Z2252 12),(R (R Z6450 u24 24) u88 88),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3051 u127 127),(R (R (R Z7505 u24 24) u88 88) u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z512,(R (R (R Z4760 u72 72) u78 78) u103 103),Z512,Z512⟩,⟨(R u93 Z1497 93),Z5606,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2492 49),(R Z6772 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3385⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4902 u63 63) u72 72) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1791,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1791,Z1791⟩,⟨(R u100 Z2666 100),Z6949,(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3689⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z5186 u63 63) u78 78) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2032,Z5967,Z2032,Z2032⟩,⟨Z2869,(R Z7152 u108 108),Z2869,Z2869⟩,(R (R (R Z4048 u63 63) u72 72) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28203 ok28203)
