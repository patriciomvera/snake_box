import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s29087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 1107999865461997648) (lf 57349)) (node (lf 26941055082509) (lf 123158993305676) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362699792520) (lf 1130517865746268182) (lf 114362699792520) (lf 114362699792520)) (node (lf 130307900154029) (lf 738668411193950222) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7305658333200028598407) (lf 13423370312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 9298023799943902789678) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 107762542116932) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040563618382004) (lf 891794097059708948) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1543675923) (lf 963880284506996808) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 1144050658485190732) (lf 16711688377) (lf 16711688377)) (node (lf 1810643) (lf 6493893499862860808200) (lf 1810643) (lf 1810643)) (node (lf 1148555359906676926) (lf 7305793448880598712356) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8117414155484147122316) (lf 9298077833243826683932) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118384) (lf 891797947766325260) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 6493992581253686394892) (lf 1892515) (lf 1892515)) (node (lf 3391797) (lf 891809489148756016) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3424627) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 17047683198) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 1130500274633703462) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584176538450182190) (lf 792711606722494478) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 11476787339) (lf 783720904101576748) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 7379562419573154644020) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 138001997692998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672183) (lf 747680008495218710) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10537312389) (lf 1008923970718318659) (lf 10537312389) (lf 10537312389)) (node (lf 2056371) (lf 698136016694919176) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 8707610875103090622472) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 1107975676206186532) (lf 3350935) (lf 3350935))) (node (node (lf 12148121765) (lf 123156845821996) (lf 12148121765) (lf 12148121765)) (node (lf 117111747322053) (lf 1130485979371716622) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 792710506137124876) (lf 16443613413) (lf 16443613413)) (node (lf 3473729) (lf 1107982273275953200) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 9298023798844391161900) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 1130504673351368752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130857723101360) (lf 8781541969884674048014) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 112710479093893) (lf 900815593925050414) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633159703) (lf 1117002671636152384) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 16845176920) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372058511608756486326) (lf 9076626829067826954262) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782145171) (lf 109961632350236) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 1130512367248523272) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 891787499989942280) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 9076680881059448520742) (lf 3277077) (lf 3277077))) (node (node (lf 12282290311) (lf 112162266251316) (lf 12282290311) (lf 12282290311)) (node (lf 963880284776317062) (lf 78071231373326) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 9002902897670079692812) (lf 7986798631) (lf 7986798631)) (node (lf 3457357) (lf 936849884542795832) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1543626759) (lf 918841536836894748) (lf 1543626759) (lf 1543626759)) (node (lf 1369129474381430828) (lf 1117010366875484204) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12322920488879407054862) (lf 1107982275759226928) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139104933028083) (lf 7674593213570546450452) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11678113926) (lf 900827140743299136) (lf 11678113926) (lf 11678113926)) (node (lf 171528109367348) (lf 9371864833728054919240) (lf 171528109367348) (lf 171528109367348)) (node (lf 1108007568553853078) (lf 1108015258960576620) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056427) (lf 9076861016248450646038) (lf 2056427) (lf 2056427))) (node (node (lf 1286299) (lf 9371729701549977747484) (lf 1286299) (lf 1286299)) (node (lf 8523341879) (lf 1130481581190922252) (lf 8523341879) (lf 8523341879)) (node (lf 6510288977) (lf 7231763265011608305676) (lf 6510288977) (lf 6510288977)) (node (lf 3326245) (lf 9076861025044543668262) (lf 3326245) (lf 3326245))) (node (node (lf 101166882275492) (lf 112163071557696) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729796874309) (lf 891797948303196180) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 6051207674188580175886) (lf 16040960235) (lf 16040960235)) (node (lf 3211609) (lf 1062957271447568452) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 286727) (lf 3178857) (lf 130849266532440) (lf 286727)) (node (lf 90671650296583557193433100) (lf 123159530176596) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772262603) (lf 1130533258909286422) (lf 15772262603) (lf 15772262603)) (node (lf 16980484301) (lf 7305658328797149446158) (lf 16980484301) (lf 16980484301))) (node (node (lf 1188989884648439812) (lf 14227767363) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8929043885775664726162) (lf 1117002670428192814) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 138001863475268) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 9076861015148939018260) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 963882483530252364) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558540946620442) (lf 1117015867252277334) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 639585919782993928) (lf 1827027) (lf 1827027)) (node (lf 8523620417) (lf 7674737337554715590692) (lf 8523620417) (lf 8523620417))) (node (node (lf 15033958556) (lf 1117010365801742364) (lf 15033958556) (lf 15033958556)) (node (lf 680003) (lf 137998105247756) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 738667311682322444) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178809) (lf 9002902917461288992816) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7158066364012550996100) (lf 3162487) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 7895990184446622285868) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 1130512369261789222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 7674674275065304383502) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946263563) (lf 864785690951942188) (lf 1946263563) (lf 1946263563)) (node (lf 134702322458773) (lf 8265060178308352278580) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 1130534361642156102) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310421719) (lf 9076545764274534137878) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14295408773) (lf 1144031961552699459) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150015983770) (lf 698140414741495816) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 792708307113869320) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 7674638259462424887334) (lf 3178761) (lf 3178761))) (node (node (lf 15369412773) (lf 98967723868206) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289221) (lf 792718756098211854) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 7305739392490930634764) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 9076897059339120836656) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3342721) (lf 10000375941) (lf 10000375941)) (node (lf 131404458745999) (lf 1117002670293975084) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854107422429315212) (lf 1130512369932877872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 8781587005880947834894) (lf 7986913395) (lf 7986913395))) (node (node (lf 918820095354028164) (lf 1135014320159031342) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669463) (lf 8265096213702441074752) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 138005219033176) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905708437688) (lf 7674737329858134196246) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12416376981) (lf 123155772080156) (lf 12416376981) (lf 12416376981)) (node (lf 12685058221) (lf 137997836812296) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 8707800026287440527368) (lf 6510338135) (lf 6510338135)) (node (lf 3326231) (lf 8707755006783841157158) (lf 3326231) (lf 3326231))) (node (node (lf 8486322024707295297670) (lf 138550545711156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 137998239596558) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1062926485121859596) (lf 16040911015) (lf 16040911015)) (node (lf 3408207) (lf 1098979471933636664) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764917767) (lf 11543273516) (lf 4764917767) (lf 4764917767)) (node (lf 12953460911) (lf 1135043457082949676) (lf 12953460911) (lf 12953460911)) (node (lf 6510223437) (lf 1130517868027969592) (lf 6510223437) (lf 6510223437)) (node (lf 139104664576181) (lf 792714904183635988) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5435940877) (lf 963875879145463872) (lf 5435940877) (lf 5435940877)) (node (lf 12953526455) (lf 8265105225299742343240) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348809) (lf 5239505895649074839560) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664527037) (lf 7674593222366639472676) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10478020865789331144716) (lf 7822284264148849655836) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114341567) (lf 1130485979237498892) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 639588119879991308) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260711) (lf 828759094365454384) (lf 3260711) (lf 3260711))) (node (node (lf 101166882259080) (lf 16644571200) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729259970569) (lf 137998642118676) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 7305586271203111387150) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359067) (lf 8781587036667273412678) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1108015258624950376) (lf 1138821)) (node (lf 97318390243469) (lf 123159664394326) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 792723704772952100) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 8707610878401625505806) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1122437) (lf 15033172035) (lf 1122437) (lf 1122437)) (node (lf 29140480991253) (lf 9371900848231422787630) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1130534361507938372) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386390070) (lf 7674584207470803320854) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 46732801187861) (lf 1144026463994478659) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548443) (lf 1144050659827368032) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 8707529810309797806088) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 9076689887159191650340) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 95669054717996) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 1062934733606715404) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 7305658327697637818380) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 8707800048277673082928) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 9297969755648862617644) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 137999850209318) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144045712696983726) (lf 882783598196326414) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5167620109) (lf 918828887084392492) (lf 5167620109) (lf 5167620109)) (node (lf 9002839869819446395028) (lf 1116998272918487094) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990909030104334484) (lf 138002668650576) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323383) (lf 792716003695263766) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7822230220957683957892) (lf 1144037463741677664) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575901) (lf 1130494775062216712) (lf 4362575901) (lf 4362575901)) (node (lf 8389369885) (lf 7305793433487435923464) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 9076590809066900946982) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 116559910174766) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 828740405016592398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 7674728317161321299980) (lf 7449944167) (lf 7449944167)) (node (lf 3342661) (lf 882806689014251576) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 774708756574732316) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651726) (lf 7896125292435443646508) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449747471) (lf 138000521166896) (lf 7449747471) (lf 7449747471)) (node (lf 16443662515) (lf 1071934784022446094) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828892453707908) (lf 963869282075697204) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653869361651925142) (lf 8265105220901695832128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 138004682096744) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056315) (lf 8781541974282720559126) (lf 2056315) (lf 2056315))) (node (node (lf 1220745) (lf 7084324429206577840156) (lf 1220745) (lf 1220745)) (node (lf 16980091053) (lf 1130533257969762312) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 1062924286098735112) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 936839988938145830) (lf 3473693) (lf 3473693))) (node (node (lf 12416589991) (lf 112162400469046) (lf 12416589991) (lf 12416589991)) (node (lf 40136939708425) (lf 1130537656418992142) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720617126) (lf 9076861010750892507148) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375445) (lf 891820485338775620) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208302727) (lf 12080930868) (lf 11208302727) (lf 11208302727)) (node (lf 1450157) (lf 7896026214343152943150) (lf 1450157) (lf 1450157)) (node (lf 53331750395977) (lf 1130533261190987832) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641205973) (lf 9002803822876323872788) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3288440841) (lf 136352328081472) (lf 3288440841) (lf 3288440841)) (node (lf 16711622839) (lf 1144050658216755272) (lf 16711622839) (lf 16711622839)) (node (lf 1549291054346960968) (lf 7305541231908302716936) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1139548160517701820) (lf 7674638258362913259556) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 85837127663780156267462668) (lf 7527172387765978988572) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1144019871287656622) (lf 792710503452598284) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1892581) (lf 6789068428839538032652) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 7674728336952530599984) (lf 3391789) (lf 3391789))) (node (node (lf 15772000427) (lf 116561655005256) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 1130534358286712852) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792429645) (lf 8781325797102559870990) (lf 68726792429645) (lf 68726792429645)) (node (lf 3539291) (lf 1098987168514900038) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 16644833376) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1130512369127571492) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 7231916388498450808846) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 16912769148) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 1117015864567922734) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 1130517868967493702) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775538391) (lf 7231871356900223533078) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10537312403) (lf 1008922877850550356) (lf 10537312403) (lf 10537312403)) (node (lf 1564827) (lf 96767426125872) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 8707538817509052563464) (lf 1663131) (lf 1663131)) (node (lf 3260675) (lf 8781587017975575740452) (lf 3260675) (lf 3260675))) (node (node (lf 10773132750418740527108) (lf 109962706092076) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926090784102505085681668) (lf 1130538755796418572) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 6789194529629104635916) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 96764003287088) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 97318524477583) (lf 7527136367765052981292) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301325) (lf 1130534359494672422) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906513073) (lf 7674737325460087685134) (lf 15906513073) (lf 15906513073))) (node (node (lf 95118293049483) (lf 1008913530458210348) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772796967) (lf 1135043457754038326) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653250196) (lf 1071971070926241872) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9372063017957968363702) (lf 9002803823975835500566) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12282159251) (lf 94568469331996) (lf 12282159251) (lf 12282159251)) (node (lf 8389107765) (lf 1130504670667014152) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 8707745983091911983112) (lf 15101304989) (lf 15101304989)) (node (lf 3490065) (lf 882796792335859750) (lf 3490065) (lf 3490065))) (node (node (lf 10847144912192639614982) (lf 138550143057966) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 891790796242771982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 7674737324360576057356) (lf 7986864231) (lf 7986864231)) (node (lf 3342663) (lf 891813888269008952) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006706695) (lf 810737553593761820) (lf 1006706695) (lf 1006706695)) (node (lf 35737416622125) (lf 9371864818334892130348) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375923727) (lf 1071953478740197424) (lf 6375923727) (lf 6375923727)) (node (lf 9224480056519836713138) (lf 6493992585651732906004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95667109314694) (lf 864791188510081078) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737953558581) (lf 9298167925027583557696) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 1099008061853302892) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007723) (lf 82470352125974) (lf 1007723) (lf 1007723))) (node (node (lf 101165137297544) (lf 1116987276057215004) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362592311) (lf 1130537656016338952) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 5534662810227242549260) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 9076734924254977064998) (lf 3195173) (lf 3195173))) (node (node (lf 11879620745) (lf 16644489270) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745223) (lf 1130500273425743892) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621353597059760200) (lf 6493920524759159963662) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539285) (lf 8707800059272789360708) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355835527) (lf 12885450816) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 7822284274044454305838) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 891820488761327684) (lf 14027432137) (lf 14027432137)) (node (lf 139104664461493) (lf 882786896731209748) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1225023080049508360) (lf 1135014321366990912) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1515701) (lf 9371900864724097204300) (lf 1515701) (lf 1515701)) (node (lf 680011) (lf 8707493781512778776584) (lf 680011) (lf 680011)) (node (lf 115457101795695841518534718) (lf 8781442902787499622436) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14832345229) (lf 7822338307344378200092) (lf 14832345229) (lf 14832345229)) (node (lf 4362543153) (lf 828747552983023628) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 6124994649384040972300) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 8781532981377116962864) (lf 3457327) (lf 3457327))) (node (node (lf 8633859947400709554314) (lf 138551887888456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 1130500273559961622) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980484331) (lf 7231862345302922264590) (lf 16980484331) (lf 16980484331)) (node (lf 3473761) (lf 9076861042636729712710) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 1062963868517335120) (lf 155653)) (node (lf 59926672416805) (lf 16644669516) (lf 59926672416805) (lf 59926672416805)) (node (lf 114362699776136) (lf 137998776336406) (lf 114362699776136) (lf 114362699776136)) (node (lf 16980484325) (lf 9076536752677232869390) (lf 16980484325) (lf 16980484325))) (node (node (lf 1122313) (lf 13691543628) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 9371810776238875213870) (lf 12282388627) (lf 12282388627)) (node (lf 7718232147) (lf 107760394633284) (lf 7718232147) (lf 7718232147)) (node (lf 9150688575524852891828) (lf 81370840498196) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 82814444134824463330082835) (lf 1008916278633300040) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711688377) (lf 1117010369559838804) (lf 16711688377) (lf 16711688377)) (node (lf 1810635) (lf 6789041405042750504968) (lf 1810635) (lf 1810635)) (node (lf 9408965512754617893054) (lf 7674728330355460833316) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1581213) (lf 9371864809538799108124) (lf 1581213) (lf 1581213)) (node (lf 565315) (lf 1130512367516958732) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 7305649320498383061004) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 891809490222497840) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3473779) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 139654889193596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 1130504672680280102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718443) (lf 9076590795872761413646) (lf 17114718443) (lf 17114718443))) (node (node (lf 13624270987) (lf 878297596391964716) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 8265006135112823734324) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726246480931749908) (lf 1062958374113345606) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905775440087) (lf 8707610882799672016918) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12147990677) (lf 1008923977362178134) (lf 12147990677) (lf 12147990677)) (node (lf 1400987) (lf 1130481580922486792) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 7231916385199915925512) (lf 8389402717) (lf 8389402717)) (node (lf 3482023) (lf 9076861023945032040484) (lf 3482023) (lf 3482023))) (node (node (lf 11611185285) (lf 16644407340) (lf 11611185285) (lf 11611185285)) (node (lf 112713432342661) (lf 738675560569667598) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 792710507210866700) (lf 15906676933) (lf 15906676933)) (node (lf 3506497) (lf 1098975073887125552) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 105015105872015) (lf 7527172396562072010796) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 882802294390292528) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15973613744) (lf 9076689875064563744782) (lf 15973613744) (lf 15973613744))) (node (node (lf 112711552835717) (lf 900827139535339566) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855654) (lf 7822338327135587500096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 129752774836312) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775554745) (lf 7305793441184017317910) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 963870385950048390) (lf 112160655638556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 936833943771676680) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 8707754990291166740488) (lf 14832738461) (lf 14832738461)) (node (lf 3293461) (lf 7674737338654227218470) (lf 3293461) (lf 3293461))) (node (node (lf 15503646887) (lf 116560312827956) (lf 15503646887) (lf 15503646887)) (node (lf 1035937878814244998) (lf 85221681332238) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 936825694213242892) (lf 6912794663) (lf 6912794663)) (node (lf 3490125) (lf 101162049798200) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617368583) (lf 963877533110681628) (lf 2617368583) (lf 2617368583)) (node (lf 11879702701) (lf 9371909854331165917228) (lf 11879702701) (lf 11879702701)) (node (lf 12322920488879004368910) (lf 1130538758212337712) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 136905641320661) (lf 7231916391796985692180) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 95667109314694) (lf 918839882200670272) (lf 95667109314694) (lf 95667109314694)) (node (lf 12416639157) (lf 7896161336625625464904) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 1130538762238869612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 9076897045045469675542) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 7896026204447548293148) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 698139315498287116) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 7305550241306580729868) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162407) (lf 7231952435987167510576) (lf 3162407) (lf 3162407))) (node (node (lf 96768164659336) (lf 116561118134336) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120437257) (lf 1130512368053829652) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 6124994650483552600078) (lf 15906726091) (lf 15906726091)) (node (lf 3277145) (lf 9076861041537218084932) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548871) (lf 3211625) (lf 1108015258624950360) (lf 548871)) (node (lf 90673421238059478307651596) (lf 16644735060) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 1130534358420930582) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 7674593210272011567118) (lf 16980484269) (lf 16980484269))) (node (node (lf 1122439) (lf 14362632278) (lf 1122439) (lf 1122439)) (node (lf 1482805) (lf 7822338317239982850094) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 1062957274601717828) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260727) (lf 6125057705276382412822) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14161436819) (lf 1008918477656555596) (lf 14161436819) (lf 14161436819)) (node (lf 1564861) (lf 9371954913417183887446) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 639585920856735752) (lf 1827019) (lf 1827019)) (node (lf 8389402689) (lf 891802892078989348) (lf 8389402689) (lf 8389402689))) (node (node (lf 303139) (lf 9371909845535072895004) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 85221547245580) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 8707601870102859120652) (lf 1876069) (lf 1876069)) (node (lf 3211577) (lf 9076689893756261417008) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 61026184060967) (lf 8264925065921484406828) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724082885) (lf 936839992360697894) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 828740402667782158) (lf 17114718383) (lf 17114718383))) (node (node (lf 3020005387) (lf 900814488306286627) (lf 3020005387) (lf 3020005387)) (node (lf 6936804533563976614036) (lf 1117009267900710964) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 1130537660177088582) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421687) (lf 7231916392896497319958) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14295670933) (lf 136354475565152) (lf 14295670933) (lf 14295670933)) (node (lf 1548349) (lf 1130485978969063432) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 792708308187611144) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 792724799788285990) (lf 3211529) (lf 3211529))) (node (node (lf 15369281669) (lf 100067235512366) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167502018) (lf 1130500273023090702) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 7674674273965792755724) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 7305793459875714990136) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 10940022812) (lf 11074117765) (lf 11074117765)) (node (lf 7010555477762724118670) (lf 9298059827641410191404) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 936845489918836784) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111830139851395719213236274) (lf 9002947934765865107470) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 918828891447050372) (lf 864790088998453300) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968320663) (lf 1117009268706017344) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 129752774836328) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905708437688) (lf 891795195497594902) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237129) (lf 16644276252) (lf 1237129) (lf 1237129)) (node (lf 12685058205) (lf 85221278810120) (lf 12685058205) (lf 12685058205)) (node (lf 794719) (lf 74773770731528) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 8781541983078813581350) (lf 3375389) (lf 3375389))) (node (node (lf 11879637157) (lf 139650057355316) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 1062934733740933134) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 1098955282677694476) (lf 16577781959) (lf 16577781959)) (node (lf 3457359) (lf 9076861034940148318264) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 13087637548) (lf 4765048839) (lf 4765048839)) (node (lf 1450159) (lf 1144050656337707052) (lf 1450159) (lf 1450159)) (node (lf 663629) (lf 138001058037816) (lf 663629) (lf 663629)) (node (lf 139104933028069) (lf 792714905257377812) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3288457225) (lf 963877535526600768) (lf 3288457225) (lf 3288457225)) (node (lf 136902151184567) (lf 1117010368754532424) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332425) (lf 5534653800828964536328) (lf 53332287332425) (lf 53332287332425)) (node (lf 1139548161054703836) (lf 6789194542823244169252) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10478164980977407000588) (lf 8265006121918684200988) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292335) (lf 738675560435449868) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 8707502790911056789516) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 828759095439196208) (lf 3309863) (lf 3309863))) (node (node (lf 3154485291) (lf 138551351017536) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 85222084116500) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941613) (lf 7674521152677973508110) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 9076734941847163109446) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 9076870070726705397868) (lf 1204357)) (node (lf 130304007577765) (lf 16644751446) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 828752501791981604) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497500845) (lf 8781397854696597929998) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13490004101) (lf 2031779) (lf 13490004101) (lf 13490004101)) (node (lf 31339638464533) (lf 8265105211006091182126) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369477) (lf 1130537660042870852) (lf 48933972369477) (lf 48933972369477)) (node (lf 13798700558169410289718) (lf 738672808166719510) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10182836931262867980292) (lf 963886874261880899) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2056381) (lf 1144052860461236348) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 9002677715489687502856) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 936838888352776228) (lf 3195139) (lf 3195139))) (node (node (lf 1400995) (lf 98967589650476) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 1071941932861472780) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 747674509863337996) (lf 7047258149) (lf 7047258149)) (node (lf 3391803) (lf 8781587024572645507120) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 91276186993368266130636814) (lf 7896026213243641315372) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510062301381) (lf 1062940781927301158) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960209) (lf 882783599270068238) (lf 16040960209) (lf 16040960209))) (node (node (lf 5167751181) (lf 918841537910636588) (lf 5167751181) (lf 5167751181)) (node (lf 9002857884217955877012) (lf 7896107283534492270646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 114359612014672) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310192311) (lf 792716004769005590) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237015) (lf 138555109433468) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 792718755695558664) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 7674728314962298044424) (lf 15101305045) (lf 15101305045)) (node (lf 3375377) (lf 7674674288259443916838) (lf 3375377) (lf 3375377))) (node (node (lf 10846928735012479320070) (lf 117659421818926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172895966150788) (lf 1130504671069667342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 882782498684698636) (lf 7986815079) (lf 7986815079)) (node (lf 3162439) (lf 9002893914660080746552) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 878296495806578716) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715618958) (lf 8265060173910305767468) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449698375) (lf 96767425970224) (lf 7449698375) (lf 7449698375)) (node (lf 16577880275) (lf 9076861011850404134926) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 1008905283517022260) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 1117010368217661504) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 138005084799080) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024123) (lf 9002902903167637831702) (lf 1024123) (lf 1024123))) (node (node (lf 1515669) (lf 7379472334386467536924) (lf 1515669) (lf 1515669)) (node (lf 16980091037) (lf 1071941932593037320) (lf 16980091037) (lf 16980091037)) (node (lf 1040479) (lf 1098953083654569992) (lf 1040479) (lf 1040479)) (node (lf 3490077) (lf 8707800042780114944038) (lf 3490077) (lf 3490077))) (node (node (lf 11879637129) (lf 116560447045686) (lf 11879637129) (lf 11879637129)) (node (lf 48933703852103) (lf 1130538755930636302) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 9076897039547911536652) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3391829) (lf 8707755023276515573828) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 13355786375) (lf 13355786375)) (node (lf 12953460909) (lf 8264961095818015064110) (lf 12953460909) (lf 12953460909)) (node (lf 5436448841) (lf 1130534360702631992) (lf 5436448841) (lf 5436448841)) (node (lf 136905641205941) (lf 9076590799171296296980) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5435924489) (lf 136352327295040) (lf 5435924489) (lf 5435924489)) (node (lf 12953526453) (lf 9372081006510169096264) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 7674476113383164837896) (lf 761931) (lf 761931)) (node (lf 9335178535360133824700) (lf 792723700276658212) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10537312397) (lf 7822320292945868685340) (lf 10537312397) (lf 10537312397)) (node (lf 1581121) (lf 792718755963994124) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 7305577262904345001996) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 882802289893998640) (lf 3457325) (lf 3457325))) (node (node (lf 11745452171) (lf 117661166649416) (lf 11745452171) (lf 11745452171)) (node (lf 99135164195684672269221896) (lf 1130538756333289492) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68726792233005) (lf 6125057700878335901710) (lf 68726792233005) (lf 68726792233005)) (node (lf 3318163) (lf 1062958370959196230) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (node (lf 6936768500368374268044) (lf 138553498501216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 90170356203556) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960495) (lf 7305703364793423233038) (lf 7449960495) (lf 7449960495))) (node (node (lf 9597722763) (lf 16912449603) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 1135043457217167406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 108862053744710) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775538359) (lf 7305658333195195957270) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12147925139) (lf 136353670258772) (lf 12147925139) (lf 12147925139)) (node (lf 2056383) (lf 129752774959212) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 7674584199774221926408) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3285391) (lf 9002947946860493013028) (lf 3285391) (lf 3285391))) (node (node (lf 10773348927599370608674) (lf 112161729380396) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681079912863791333380) (lf 698139315632504846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 7231916387398939181068) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 1062946276331159600) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221927) (lf 7822284272944942678060) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323533) (lf 1130537658029604902) (lf 130306155323533) (lf 130306155323533)) (node (lf 15973843152) (lf 891790797451083790) (lf 15973843152) (lf 15973843152))) (node (node (lf 112710479093899) (lf 136350985904172) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772698647) (lf 1144050657008795702) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1130534362313244752) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968232630) (lf 9076590800270807924758) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14429642899) (lf 95667980976156) (lf 14429642899) (lf 14429642899)) (node (lf 4094009373) (lf 882790748243132424) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 9002893888271801679880) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 882796793409601574) (lf 3522833) (lf 3522833))) (node (node (lf 12282355879) (lf 139649654702126) (lf 12282355879) (lf 12282355879)) (node (lf 127008023060679) (lf 891797947900542990) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 891789697939456012) (lf 7449927751) (lf 7449927751)) (node (lf 3457353) (lf 9002902921859335503928) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1543577607) (lf 878301993364799516) (lf 1543577607) (lf 1543577607)) (node (lf 3288719405) (lf 8265096202707324796972) (lf 3288719405) (lf 3288719405)) (node (lf 7449665551) (lf 1130534360165761072) (lf 7449665551) (lf 7449665551)) (node (lf 2007157) (lf 7305649324896429572116) (lf 2007157) (lf 2007157))) (node (node (lf 9597698182) (lf 878307492667850806) (lf 9597698182) (lf 9597698182)) (node (lf 1405158271937331252) (lf 1144050657679884352) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 999917328870719638) (lf 1130537662727225452) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072827) (lf 1062931982679998486) (lf 2072827) (lf 2072827))) (node (node (lf 1269787) (lf 9371720694350722990108) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 1107970729612066824) (lf 4362592303) (lf 4362592303)) (node (lf 139653010940118) (lf 6051171644292049518604) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227941) (lf 91266445148198) (lf 3227941) (lf 3227941))) (node (node (lf 12416491657) (lf 138550679928886) (lf 12416491657) (lf 12416491657)) (node (lf 48933166964745) (lf 1130504671472320532) (lf 48933166964745) (lf 48933166964745)) (node (lf 197919140266056) (lf 7231790287708884205582) (lf 197919140266056) (lf 197919140266056)) (node (lf 3359063) (lf 107759119564868) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (node (lf 7717969971) (lf 7896071250339426730030) (lf 7717969971) (lf 7717969971)) (node (lf 15101206733) (lf 1130512371275055172) (lf 15101206733) (lf 15101206733)) (node (lf 139104664330421) (lf 882786897804951572) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1225023082331226124) (lf 1144019866924638272) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16711622837) (lf 1117010369022967884) (lf 16711622837) (lf 16711622837)) (node (lf 614427) (lf 9002641686692668473352) (lf 614427) (lf 614427)) (node (lf 1148555360443678942) (lf 9076590807967389319204) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14832607389) (lf 7896125283639350624284) (lf 14832607389) (lf 14832607389)) (node (lf 11806208975238779568176) (lf 1130504670935449612) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 6493929530858903093260) (lf 1925351) (lf 1925351)) (node (lf 3522863) (lf 9002893910262034235440) (lf 3522863) (lf 3522863))) (node (node (lf 1417261) (lf 139651399532616) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 1130504671606538262) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726093) (lf 7305649321597894688782) (lf 15906726093) (lf 15906726093)) (node (lf 3490145) (lf 9076897071433748742214) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 9076861048134287851600) (lf 90119)) (node (lf 59926672416781) (lf 138552156323916) (lf 59926672416781) (lf 59926672416781)) (node (lf 630859) (lf 137998776467478) (lf 630859) (lf 630859)) (node (lf 15906676941) (lf 6494001589552452780046) (lf 15906676941) (lf 15906676941))) (node (node (lf 4899020807) (lf 13690830915) (lf 4899020807) (lf 4899020807)) (node (lf 16308953267) (lf 7822320302841473335342) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 138001863344196) (lf 14430150867) (lf 14430150867)) (node (lf 9298262528114529304756) (lf 1062930883168370708) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10134659219) (lf 954875276826345539) (lf 10134659219) (lf 10134659219)) (node (lf 2039993) (lf 1117015867118059604) (lf 2039993) (lf 2039993)) (node (lf 2056413) (lf 7305550239107557474312) (lf 2056413) (lf 2056413)) (node (lf 8523849825) (lf 882795692824231972) (lf 8523849825) (lf 8523849825))) (node (node (lf 1843357) (lf 8265096193911231774748) (lf 1843357) (lf 1843357)) (node (lf 581699) (lf 936833944040112140) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 7674584201973245181964) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 8707755012281399296048) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3277173) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488437388) (lf 7084333445201925619756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 1130511269750145062) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 7231952417295469838350) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 810742501865848876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 8265042163909842763828) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 1130533262130511942) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775440055) (lf 8781397859094644441110) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14295474325) (lf 136353804738646) (lf 14295474325) (lf 14295474325)) (node (lf 2056363) (lf 698139315229851656) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 7305703361494888349704) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 7231916401692590342182) (lf 3514795) (lf 3514795))) (node (node (lf 15369347237) (lf 138550008840236) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 747682759824424974) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 8707655913298387664908) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 9076861030542101807152) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 131404458746023) (lf 7822320301741961707564) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 1130511270421233712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15839396016) (lf 936826793724870670) (lf 15839396016) (lf 15839396016))) (node (node (lf 112711552966797) (lf 918829992434565166) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730989123407855638) (lf 8265060184905422045248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 138004547862616) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712122612) (lf 882787996242837526) (lf 16712122612) (lf 16712122612))) (node (node (lf 1237141) (lf 116558702215196) (lf 1237141) (lf 1237141)) (node (lf 12953559197) (lf 1130517864806744072) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 936823495189987336) (lf 16980353181) (lf 16980353181)) (node (lf 3162391) (lf 891803991590617126) (lf 3162391) (lf 3162391))) (node (node (lf 15503515783) (lf 123157382692916) (lf 15503515783) (lf 15503515783)) (node (lf 8486466154191170060422) (lf 137998239465486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 936825695286984716) (lf 16577847527) (lf 16577847527)) (node (lf 3539277) (lf 1098979471933505592) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4764852231) (lf 136350381867036) (lf 4764852231) (lf 4764852231)) (node (lf 106114751783085) (lf 1117015864433705004) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 1130511270958104632) (lf 1712209) (lf 1712209)) (node (lf 136905641320629) (lf 7305703368091958116372) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1006739465) (lf 954868679756505152) (lf 1006739465) (lf 1006739465)) (node (lf 136901614297269) (lf 8265096218100487585864) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287348821) (lf 1130538762373087342) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566573) (lf 6494001601647080685604) (lf 8389566573) (lf 8389566573))) (node (node (lf 1269899) (lf 7379562406379015110684) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 1130484879725854732) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 7674485122781442850828) (lf 15101321425) (lf 15101321425)) (node (lf 3211559) (lf 7305739412282139934768) (lf 3211559) (lf 3211559))) (node (node (lf 101166211170440) (lf 117660629778496) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333745221) (lf 1130517865612050452) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943819) (lf 6493929531958414721038) (lf 16040943819) (lf 16040943819)) (node (lf 3293529) (lf 936857580050448454) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 1108019656671527000) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 138552693194836) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246155) (lf 1130537656955863062) (lf 15772246155) (lf 15772246155)) (node (lf 15906480301) (lf 747675609374965774) (lf 15906480301) (lf 15906480301))) (node (node (lf 13490004103) (lf 14362001475) (lf 13490004103) (lf 13490004103)) (node (lf 31339638579237) (lf 9371864819434403758126) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 1130533261996294212) (lf 14430134419) (lf 14430134419)) (node (lf 65428660084791) (lf 6493992586751244533782) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7748434236364146507923) (lf 1008918473160097859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548467) (lf 1144050659156279382) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 8781289765007005958152) (lf 2056415) (lf 2056415)) (node (lf 211114554818624) (lf 891802893152731172) (lf 211114554818624) (lf 211114554818624))) (node (node (lf 319523) (lf 1135043456009207836) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 137998105378828) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 6494001588452941152268) (lf 7315726437) (lf 7315726437)) (node (lf 3277113) (lf 936845485422542896) (lf 3277113) (lf 3277113)))) (node (node (node (lf 872488965) (lf 3277175) (lf 872488965) (lf 872488965)) (node (lf 61026184060943) (lf 9371729710346070769708) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724082829) (lf 1130517866820010022) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485231) (lf 8781478919489890746382) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5167489029) (lf 900814494413422636) (lf 5167489029) (lf 5167489029)) (node (lf 9002857885867424759972) (lf 1117010367412355124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 1130538759688732742) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805995245751) (lf 7305703369191469744150) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516339626117) (lf 136354475827296) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575925) (lf 738675560167014408) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 9002803816279254106120) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 792724800862027814) (lf 3293449) (lf 3293449))) (node (node (lf 125906229502117) (lf 105564793733166) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 828740400520060942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099008066820014244) (lf 828739304229896204) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260741) (lf 7674728341350577111096) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715651750) (lf 9371846803936382615596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449747527) (lf 1130517867491098672) (lf 7449747527) (lf 7449747527)) (node (lf 16577896691) (lf 78072305614862) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828892453707914) (lf 918833285130903604) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7010591510958326464662) (lf 9298113881832055013440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 138004547862632) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712122552) (lf 891795196571336726) (lf 16712122552) (lf 16712122552))) (node (node (lf 1515671) (lf 138548935098396) (lf 1515671) (lf 1515671)) (node (lf 16980091061) (lf 137997836943368) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 1062924286098604040) (lf 8523620447) (lf 8523620447)) (node (lf 3391773) (lf 9076689888258703278118) (lf 3391773) (lf 3391773))) (node (node (lf 12416508069) (lf 105565330604086) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964805) (lf 1071941932995690510) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 1062926485121990668) (lf 16577781927) (lf 16577781927)) (node (lf 3490127) (lf 7674737355146901635140) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9597689991) (lf 11678277678) (lf 9597689991) (lf 9597689991)) (node (lf 12953460911) (lf 9372080991117006307372) (lf 12953460911) (lf 12953460911)) (node (lf 663625) (lf 138001058168888) (lf 663625) (lf 663625)) (node (lf 139104933028053) (lf 8707655917696434176020) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5435940873) (lf 1008911880586788928) (lf 5435940873) (lf 5435940873)) (node (lf 1515703) (lf 9371954905720602493000) (lf 1515703) (lf 1515703)) (node (lf 1549287205854937160) (lf 6124949611188743929864) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1139548161054703804) (lf 7231916400593078714404) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10478164998020038606868) (lf 1116998271173656604) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325175) (lf 747682759690207244) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 9002650696090946486284) (lf 942181) (lf 942181)) (node (lf 3326247) (lf 9002839867066505691184) (lf 3326247) (lf 3326247))) (node (node (lf 11745468587) (lf 139650862661696) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 137998642249748) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792478797) (lf 675618016410648590) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440987) (lf 108858631192646) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 9076897092324469669996) (lf 1335429)) (node (lf 103915460010125) (lf 138552827412566) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 882795697320525860) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 9076545759876487626766) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1646729) (lf 2031683) (lf 1646729) (lf 1646729)) (node (lf 64325255864357) (lf 1117010367009701934) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 1130538759554515012) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798732086115580952630) (lf 9076536757075279380502) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10182981046450943836164) (lf 963886881576763476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564851) (lf 137997836312584) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 6124994647185017716744) (lf 1728667) (lf 1728667)) (node (lf 3219847) (lf 936838889426518052) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 100067101294636) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 1130534357749841932) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 747674510937079820) (lf 7852630117) (lf 7852630117)) (node (lf 3473723) (lf 9002947953457562779696) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122169870) (lf 1116992774689177644) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323589) (lf 1130533259983028262) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960177) (lf 8781532962685419290638) (lf 16040960177) (lf 16040960177))) (node (node (lf 42334217805837) (lf 954857684640227372) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424645268) (lf 7896125297933001785398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 138002668781648) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135805189939383) (lf 8707655918795945803798) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1252047976952643590) (lf 139654621061246) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4094074925) (lf 1130500272620437512) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 882780299661443080) (lf 15101305037) (lf 15101305037)) (node (lf 3408145) (lf 7305793449980110340134) (lf 3408145) (lf 3408145))) (node (node (lf 10847144912193109418018) (lf 123156980039726) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630279) (lf 882790748645785614) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 882782499758440460) (lf 7047274567) (lf 7047274567)) (node (lf 3260743) (lf 7674737348549831868472) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7231862348606289805445) (lf 783715955829489692) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959233624260750) (lf 1117004869317263404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5033746447) (lf 138000521297968) (lf 5033746447) (lf 5033746447)) (node (lf 16577880243) (lf 6124994653782087483412) (lf 16577880243) (lf 16577880243))) (node (node (lf 385039) (lf 136351522775092) (lf 385039) (lf 385039)) (node (lf 9076653869361651826838) (lf 9371909865326282195008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068439) (lf 138005219033192) (lf 135804653068439) (lf 135804653068439)) (node (lf 1040507) (lf 936831191771381782) (lf 1040507) (lf 1040507))) (node (node (lf 12416360585) (lf 7527046286976412385308) (lf 12416360585) (lf 12416360585)) (node (lf 9298023808193998979228) (lf 1130534357481406472) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321431) (lf 9003074032256896827400) (lf 15101321431) (lf 15101321431)) (node (lf 3522845) (lf 8781587019075087368230) (lf 3522845) (lf 3522845))) (node (node (lf 12416508041) (lf 117659958689846) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874311) (lf 1130494775867523092) (lf 57729796874311) (lf 57729796874311)) (node (lf 197919140266084) (lf 6051198666989325418510) (lf 197919140266084) (lf 197919140266084)) (node (lf 3424597) (lf 936856480538820676) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (node (lf 1581233) (lf 9371765740242601426990) (lf 1581233) (lf 1581233)) (node (lf 6510223437) (lf 1130537659237564472) (lf 6510223437) (lf 6510223437)) (node (lf 136905641074869) (lf 9002839851673342902292) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 5436219405) (lf 136352529645632) (lf 5436219405) (lf 5436219405)) (node (lf 12953526453) (lf 8265096220299510841420) (lf 12953526453) (lf 12953526453)) (node (lf 1007709) (lf 630578720528236552) (lf 1007709) (lf 1007709)) (node (lf 2089087) (lf 792723701350400036) (lf 2089087) (lf 2089087))) (node (node (lf 12684861589) (lf 8265042150715703230492) (lf 12684861589) (lf 12684861589)) (node (lf 4362592305) (lf 792710508485935116) (lf 4362592305) (lf 4362592305)) (node (lf 1990885) (lf 666609717644263436) (lf 1990885) (lf 1990885)) (node (lf 3506477) (lf 882802290967740464) (lf 3506477) (lf 3506477))) (node (node (lf 15772016811) (lf 123158724870216) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 1130494776001740822) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788191944845590604) (lf 6493992582353198022670) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3375457) (lf 1071965570348154950) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486564) (lf 139653010145376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 1062939682415673380) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927727) (lf 7674638246268285353998) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 17046986878) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 1144050656471924782) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 138001997561926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204444672231) (lf 7674593214670058078230) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14295408787) (lf 136353670520916) (lf 14295408787) (lf 14295408787)) (node (lf 1466539) (lf 698134917183275016) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 8707601867903835865096) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 9076734923155465437220) (lf 3293443) (lf 3293443))) (node (node (lf 10773348923200854310916) (lf 116559775957036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 1130484879860072462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 7305703363693911605260) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 1071953475720118320) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 105015240155279) (lf 7896071249239915102252) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960629957) (lf 1130538757541249062) (lf 130306960629957) (lf 130306960629957)) (node (lf 15973843120) (lf 891790798524825614) (lf 15973843120) (lf 15973843120))) (node (node (lf 112711552835723) (lf 1144008871808360492) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508519) (lf 7822320312737077985344) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587159) (lf 1130538760359821392) (lf 48934106587159) (lf 48934106587159)) (node (lf 9150697582724241866934) (lf 7305739397988488773654) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 98966515908636) (lf 14429642887) (lf 14429642887)) (node (lf 8389107757) (lf 1130511267736879112) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 7674737322161552801800) (lf 16980353237) (lf 16980353237)) (node (lf 3522835) (lf 8707745999584586399782) (lf 3522835) (lf 3522835))) (node (node (lf 11745419399) (lf 105565196386356) (lf 11745419399) (lf 11745419399)) (node (lf 118210990497927) (lf 1130512367651176462) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 891789699013197836) (lf 7449927719) (lf 7449927719)) (node (lf 3375437) (lf 9076689898154307928120) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2617319431) (lf 900809546141335580) (lf 2617319431) (lf 2617319431)) (node (lf 4362477615) (lf 9371900847131911159852) (lf 4362477615) (lf 4362477615)) (node (lf 12322920488879407054918) (lf 1098975076504469552) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 68727329169461) (lf 7674584206371291693076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95667109314694) (lf 136351656992822) (lf 95667109314694) (lf 95667109314694)) (node (lf 171527639580724) (lf 7822338331533634011208) (lf 171527639580724) (lf 171527639580724)) (node (lf 1108007568553951382) (lf 1108015258624950299) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089211) (lf 1098960780235833366) (lf 2089211) (lf 2089211))) (node (node (lf 237595) (lf 7084333436405832597532) (lf 237595) (lf 237595)) (node (lf 8523358271) (lf 1130538755527983112) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 6124958620587021942796) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 1062940778773020710) (lf 3260709) (lf 3260709))) (node (node (lf 12416589961) (lf 139650191573046) (lf 12416589961) (lf 12416589961)) (node (lf 57729259986953) (lf 882790749048438804) (lf 57729259986953) (lf 57729259986953)) (node (lf 197919140249672) (lf 7305577264003856629774) (lf 197919140249672) (lf 197919140249672)) (node (lf 3408215) (lf 1062957271447437380) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355901063) (lf 13423108168) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 8265006131814288850990) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 936856485035114564) (lf 15101206729) (lf 15101206729)) (node (lf 9298276040563618513108) (lf 7674737328758622568468) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1225023082331226120) (lf 1144021520621748288) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 16711622837) (lf 9371909871923351961676) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608356753915930) (lf 9076428662987640897544) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148555360443678910) (lf 7305739405685070168100) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 103914386137229) (lf 8265060165114212745244) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575609) (lf 882790748511567884) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 675616916899020812) (lf 1990887) (lf 1990887)) (node (lf 3211569) (lf 9076680886557006659632) (lf 3211569) (lf 3211569))) (node (node (lf 59926672416811) (lf 116561923440716) (lf 59926672416811) (lf 59926672416811)) (node (lf 114362699792580) (lf 1130511268676403222) (lf 114362699792580) (lf 114362699792580)) (node (lf 15906726061) (lf 7674584203072756809742) (lf 15906726061) (lf 15906726061)) (node (lf 3514795) (lf 114356189331536) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3342691) (lf 129749620686936) (lf 155655)) (node (lf 59926403915789) (lf 139651667968076) (lf 59926403915789) (lf 59926403915789)) (node (lf 876619) (lf 1062934734277804054) (lf 876619) (lf 876619)) (node (lf 15906676909) (lf 7231871352502177021966) (lf 15906676909) (lf 15906676909))) (node (node (lf 4899020805) (lf 14228414548) (lf 4899020805) (lf 4899020805)) (node (lf 16308920467) (lf 8265042160611307880494) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 107762542248004) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040562678857908) (lf 1062930883168501780) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12013707411) (lf 963882476215304259) (lf 12013707411) (lf 12013707411)) (node (lf 417835) (lf 1135043459767304276) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 7674485120582419595272) (lf 1810587) (lf 1810587)) (node (lf 8523849793) (lf 882795693897973796) (lf 8523849793) (lf 8523849793))) (node (node (lf 1843393) (lf 9298113862040845713436) (lf 1843393) (lf 1843393)) (node (lf 614467) (lf 85221547114508) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 738667310608580620) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 8781541988576371720240) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3309941) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 7379481350381815316524) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 891803996086911014) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718439) (lf 7305739393590442262542) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 878301994438541356) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 7822338320538517733428) (lf 134702859460773) (lf 134702859460773)) (node (lf 117112149942421) (lf 1071965573368102982) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775308983) (lf 9002758787979561713686) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12147925125) (lf 1135024762163740739) (lf 12147925125) (lf 12147925125)) (node (lf 2056347) (lf 1130484879457419272) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 7674638242969750470664) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 7305703377987562766374) (lf 3547567) (lf 3547567))) (node (node (lf 12148056197) (lf 139649520484396) (lf 12148056197) (lf 12148056197)) (node (lf 125908377247941) (lf 1130494775464869902) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 9076590794773249785868) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 9076870037741356564528) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 131403384938639) (lf 8265042159511796252716) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 891809493645049904) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1990771) (lf 936826794798612494) (lf 1990771) (lf 1990771))) (node (node (lf 774704907278172292) (lf 918841538044854318) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669479) (lf 1117004870659440704) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 138004682096728) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708437688) (lf 882787997316579350) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10134659209) (lf 117658213859356) (lf 10134659209) (lf 10134659209)) (node (lf 16980123837) (lf 85221278679048) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 936823496263729160) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 891803992664358950) (lf 3277079) (lf 3277079))) (node (node (lf 100617059360903) (lf 16644472884) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 85221681463310) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 76972793987084) (lf 16040911047) (lf 16040911047)) (node (lf 3359055) (lf 1107986671322464312) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617434119) (lf 11544059948) (lf 2617434119) (lf 2617434119)) (node (lf 11879702701) (lf 9371954890327439704108) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 1130512370469748792) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 7674638249566820237332) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3288457229) (lf 954870336271843392) (lf 3288457229) (lf 3288457229)) (node (lf 12953526455) (lf 1117009269242888264) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 1130538762775740532) (lf 48934106603593) (lf 48934106603593)) (node (lf 114852565098911132447113276) (lf 7305658340891777351716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286173) (lf 7527136358968959959068) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 698140415009931276) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 639588118806249484) (lf 15101305041) (lf 15101305041)) (node (lf 3227943) (lf 7674674293757002055728) (lf 3227943) (lf 3227943))) (node (node (lf 101166882275464) (lf 123158187999296) (lf 101166882275464) (lf 101166882275464)) (node (lf 48933166948361) (lf 85222083985428) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943787) (lf 7231799294908138962958) (lf 16040943787) (lf 16040943787)) (node (lf 3342681) (lf 936857581124190278) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1106053) (lf 3260777) (lf 1099008059235991656) (lf 1106053)) (node (lf 130303739125925) (lf 139652204838996) (lf 130303739125925) (lf 130303739125925)) (node (lf 1053954476615417994) (lf 1130538756467507222) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 747675610448707598) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13490004103) (lf 15033720928) (lf 13490004103) (lf 13490004103)) (node (lf 31339638579221) (lf 1117009267498057774) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929188018558074372242) (lf 1071964473856475204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 7305649325995941199894) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1220629) (lf 136353133387852) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 1135043460572610656) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 9002650693891923230728) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 8707755005684329529380) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 1144050655263965212) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 1062926485121359884) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 7231871351402665394188) (lf 7852597349) (lf 7852597349)) (node (lf 3326265) (lf 936845486496284720) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1409359877) (lf 3342711) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 7527082324569524437036) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 137999850078246) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 7305793436785970806798) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3020136461) (lf 918828892922937388) (lf 3020136461) (lf 3020136461)) (node (lf 9002857885867424759956) (lf 1117015864970575924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364932) (lf 114359611883600) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323415) (lf 7674638250666331865110) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117110136348821) (lf 1144037459110920259) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575917) (lf 747682759421771784) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 7674674271766769500168) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 8781442903887011250214) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113556504708) (lf 109962840309806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 828747553117241358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 7305793435686459179020) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 882806687940509752) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 13087506460) (lf 11074183301) (lf 11074183301)) (node (lf 8781442908838841073806) (lf 7822338316140471222316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436399631) (lf 96767425839152) (lf 5436399631) (lf 5436399631)) (node (lf 16443662547) (lf 1062927584633487374) (lf 16443662547) (lf 16443662547))) (node (node (lf 7527046286980775231620) (lf 954862082686738484) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651925158) (lf 9371900858127027437632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 130852286480488) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712106168) (lf 8707754997987748134934) (lf 16712106168) (lf 16712106168))) (node (node (lf 12416376969) (lf 139648446742556) (lf 12416376969) (lf 12416376969)) (node (lf 12684992669) (lf 1062934733338279944) (lf 12684992669) (lf 12684992669)) (node (lf 778327) (lf 1098953083654438920) (lf 778327) (lf 778327)) (node (lf 3440925) (lf 936839987864404006) (lf 3440925) (lf 3440925))) (node (node (lf 11208532105) (lf 109963377180726) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 1130534357884059662) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 1098955282677825548) (lf 15503777959) (lf 15503777959)) (node (lf 3539279) (lf 891820484265033796) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10134560903) (lf 13087653934) (lf 10134560903) (lf 10134560903)) (node (lf 12953460909) (lf 7379517380278345973806) (lf 12953460909) (lf 12953460909)) (node (lf 794705) (lf 1062950677531951160) (lf 794705) (lf 794705)) (node (lf 139104933028021) (lf 8781442893991406600212) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5436219407) (lf 1008913531800387648) (lf 5436219407) (lf 5436219407)) (node (lf 16711622839) (lf 1135043458961997896) (lf 16711622839) (lf 16711622839)) (node (lf 1549291054346977352) (lf 6493884492663606050824) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1139548161054572732) (lf 7305703376888051138596) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10478164998020038606860) (lf 9371810766343270563868) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325167) (lf 1130494775330652172) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 6493920523659648335884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375405) (lf 7305793455477668479024) (lf 3375405) (lf 3375405))) (node (node (lf 11611234443) (lf 112163608428616) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1062934734143586324) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478765) (lf 8707538820807587446798) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473755) (lf 1062958370959065158) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 139652339056726) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 891802896575283236) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 6789194530728616263694) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1138699) (lf 16912449571) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 9371909855430677545006) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 936857584546742342) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204444672243) (lf 6494001593950499291158) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10182981059645083369476) (lf 1008922871206674499) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564843) (lf 85221681618958) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 7305586267904576503816) (lf 2056395) (lf 2056395)) (node (lf 3252619) (lf 8707800041680603316260) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 105564659515436) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 1130537656284774412) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693637) (lf 8707610877302113878028) (lf 7315693637) (lf 7315693637)) (node (lf 3506491) (lf 9076734929752535203888) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 97318524510351) (lf 7379562415175108132908) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 1071947981182058534) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040730801) (lf 9076680867865308987406) (lf 16040730801) (lf 16040730801))) (node (node (lf 81000834017453136196747268) (lf 1008900885470511148) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1499191) (lf 1117010367546572854) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1062963871671484496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372063017957968363734) (lf 8781442895090918227990) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10256777044238822162438) (lf 1144052852273938499) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074909) (lf 828747552714588168) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 882780300735184904) (lf 16980386013) (lf 16980386013)) (node (lf 3457297) (lf 7674728331454972461094) (lf 3457297) (lf 3457297))) (node (node (lf 10847144907794593103878) (lf 16644423726) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839069255) (lf 1130511268139532302) (lf 5839069255) (lf 5839069255)) (node (lf 7047274535) (lf 8707745985290935238668) (lf 7047274535) (lf 7047274535)) (node (lf 3293511) (lf 891813887195267128) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 878297595318222876) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 9298077842039919706156) (lf 1450033) (lf 1450033)) (node (lf 7449862215) (lf 1062946279485440048) (lf 7449862215) (lf 7449862215)) (node (lf 16309182643) (lf 6493929535256949604372) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239499) (lf 1144013269854871604) (lf 3154239499) (lf 3154239499)) (node (lf 1515577) (lf 1117015865775882304) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1071986464089030764) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007731) (lf 9076734915458884042774) (lf 1007731) (lf 1007731))) (node (node (lf 1515657) (lf 7895981168451274506268) (lf 1515657) (lf 1515657)) (node (lf 1564735) (lf 1098963530357309448) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 9076861008551869251592) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 9002947947960004640806) (lf 3178789) (lf 3178789))) (node (node (lf 12416589989) (lf 123157516910646) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453641) (lf 792718756500865044) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353597059760200) (lf 6124985643284297842702) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3473749) (lf 936856481612562500) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11208351879) (lf 12886237248) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 7379562416274619760686) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 1130538758749208632) (lf 6510223433) (lf 6510223433)) (node (lf 139104664461525) (lf 7305793440084505690132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5436219401) (lf 1135012667535679552) (lf 5436219401) (lf 5436219401)) (node (lf 136902151184565) (lf 1117009269511323724) (lf 136902151184565) (lf 136902151184565)) (node (lf 778315) (lf 630578721601978376) (lf 778315) (lf 778315)) (node (lf 8523800687) (lf 8707655926492527198244) (lf 8523800687) (lf 8523800687))) (node (node (lf 12684861581) (lf 9298059818845317169180) (lf 12684861581) (lf 12684861581)) (node (lf 4362575921) (lf 1130500272888872972) (lf 4362575921) (lf 4362575921)) (node (lf 1876163) (lf 6051207673089068548108) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 8707746005082144538672) (lf 3359023) (lf 3359023))) (node (node (lf 15771984011) (lf 16644636744) (lf 15771984011) (lf 15771984011)) (node (lf 110514274869385) (lf 792718756635082774) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429720636300764741676) (lf 6789140487533087719438) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3408225) (lf 1098987168515031110) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 8707655931444491223180) (lf 16913465468) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 792724804284579878) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 792711605648752654) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624254603) (lf 17046683715) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025196665124454420) (lf 9372080992216517935150) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762089264516544363790356) (lf 108862053875782) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204444672215) (lf 747680007421476886) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99516339626131) (lf 1144030862041055299) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466523) (lf 1130480481410842632) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 7305658325498614562824) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 90166933520420) (lf 3318163) (lf 3318163))) (node (node (lf 10773348927598900822020) (lf 117659287601196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943859833552900) (lf 698140415144149006) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 7674638245168773726220) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 1098975073886994480) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221903) (lf 8265006130714777223212) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 828759098861748272) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857723101360) (lf 8707754993589701623822) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 95118293049477) (lf 819750800632234030) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508503) (lf 8265042170506912530496) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 10402725976) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372063017957162926262) (lf 828744800714293270) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14429905047) (lf 105563585773596) (lf 14429905047) (lf 14429905047)) (node (lf 8389107741) (lf 891797947497889800) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 891787498916200456) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 8781532975879558823974) (lf 3195157) (lf 3195157))) (node (node (lf 15503581351) (lf 109963242962996) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575462789314) (lf 936833944174329870) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 8707754992490189996044) (lf 7986798663) (lf 7986798663)) (node (lf 3391821) (lf 936849883469054008) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764803079) (lf 918823944650850332) (lf 4764803079) (lf 4764803079)) (node (lf 4362477613) (lf 8265105209906579554348) (lf 4362477613) (lf 4362477613)) (node (lf 12322848423588385046542) (lf 1130537658700693552) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 13724904574675183108148) (lf 6494001592850987663380) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11678113930) (lf 900825483422752832) (lf 11678113930) (lf 11678113930)) (node (lf 171528109367350) (lf 8265060189303468556360) (lf 171528109367350) (lf 171528109367350)) (node (lf 1108003719927611542) (lf 1108015261108060268) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056435) (lf 1062931982680129558) (lf 2056435) (lf 2056435))) (node (node (lf 221203) (lf 1116988375568859164) (lf 221203) (lf 221203)) (node (lf 4228309039) (lf 698136016963354636) (lf 4228309039) (lf 4228309039)) (node (lf 6510321753) (lf 6493893502061884063756) (lf 6510321753) (lf 6510321753)) (node (lf 3309861) (lf 1062940778773151782) (lf 3309861) (lf 3309861))) (node (node (lf 828759099600830600) (lf 109964048269376) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852101) (lf 1130511268542185492) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976939) (lf 7674512145478718750734) (lf 7449976939) (lf 7449976939)) (node (lf 3178841) (lf 1071964470836396100) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13356032135) (lf 13422362691) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 1116998272381616174) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 107758045659163) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298276040563618513076) (lf 891794095985967124) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1225023082331209736) (lf 918844286085726280) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1581241) (lf 1135043459230433356) (lf 1581241) (lf 1581241)) (node (lf 1827037) (lf 6124958618387998687240) (lf 1827037) (lf 1827037)) (node (lf 1148555360443547838) (lf 7674674287159932289060) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 121506572181645) (lf 1117004868243521564) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575601) (lf 1130511268005314572) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 6125057699778824273932) (lf 1892547) (lf 1892547)) (node (lf 3244337) (lf 7674737344151785357360) (lf 3244337) (lf 3244337))) (node (node (lf 59926403964965) (lf 117661435084876) (lf 59926403964965) (lf 59926403964965)) (node (lf 110514207752328) (lf 1130512368188047382) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127639757) (lf 738668410120208398) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539297) (lf 1062963868517204048) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p29087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5d62019072800b09ac00282b701e2021402d805d00be016402b90a502ea11fc828855d030a159c2b281450542386c6248e651f021c5c06d8a5d0a36125c058802112e612140a142a180ae0e344ba83c082eb015c02c80f1214a213c15b808500b6017402f82a11d5a3a5c6f2838d0322173c12180db048e09047588eb3078e008475b8591097616c40ba855d0bba13bc555c80f14b720743f141758b222fe400580010312175c40587150f520e7424b84951cae3ae40ba812306521946328828885430adc0a282a10ace159479880f1010a017402c8057071a25d40a183c70042173c06d8e0492eb015c85284bb099a25d428d8a5d14b525d65ec8c5112ea315252ec0a301b50a860a282b701e2021402e805900ae0a847028e5f1e56036c24b80211e5a050c25d8a5c8543213c0a28393056e03c404280a700b2020c02b81bf07fe0e341e384bb09ae388c20e80b30542296e70f8dd91c4225d624b8a5c85430e4c041805707fe06fc1c683c7099a135c269813b097605340f481910312051402c90a50486036c12382410022028c52d850502f614fc1508329206e0a2432886cd1cda3e8c4ba8e6b15563daa736ce6d1ed239a47cf849b15570a5c5554e6d94ba125c24a8e7094bb1644005800120a60e7252dc51b06260602150c50502f614fc381832914b639b47348f9b093616941508f9e94b728ec52d870914b939b624b84951cda39c42d082a1854206ba711d06b1f4e091c711506b9cd642747cc4fa7801600042c8839b0f521c5440585d70b6216cc7d35067871a0f0205bcdeb04723a72002c411109e0e4c07880f3010a029c02d805900ae001405790670aba14d423d84430816036c6f581451bbe02dc7225067810a09ac0c4854302c2104402d805d00be015c8359051028a0604185830f20ce1eae3d59072a0cf002c00380011cca419c7c05073871a0f0a835c1890822016c02e8059210a150c0b08145029a0604189839300b2020c0f381bf07fe150c0b0841100ae0e341e384d309ae133428d840b01b6425a002c0f3014e001429a839300ba017c02c808300ae11ec221838f0816036c71c909f1c154146756838d21191eae2e387318b9e093238bce651f0202de24b9050800b104442780f1010a002c00280010312059c05b906b0e621c5c3d5839b0b2241ca83dc38d211541ce135897580b625d40a28eb292eb39ac24b8f98909f25d404280f301e2213c058909b04da0d9c839907b030e0bfc529870507020d1c52b507384da426c855836720e642a2855c05b00ba017c02b8f7f1d5e3ca41c685cf078e051425d8e67213a3e32854c18705fe429c1a38479148e1c1452550a784da420a852d0431751428e0d18028a13709b484d907b1335426e136836720e6017c136839300ba020c02b909b21433dfc794838d213f173c20183c2a137017402d805904da424418783132136421674b90851bc9426e02b82b706ce11e4526862b04a21c0406d8559213300840a1509184da0bfc841c367070141ee17f906d86ce41b24bac84f12e93cc61c9808307fd25d6134818306ce41ea427c0f1010a02bc059884f04da0d9c0c381831e6225d417f870507020d1c4bb5067892e045483383989e63015c02c805f00ba016c1368f311bca386c702838d21313cc602b805f00ba016c15b826d01b600848418e971e4e050c26b8f2d21223cc2841c39304da020c123840300b6420c0c182b700be015c0a281430976426c7328f81213b125c82a509b89ae11e4825897e909f0adc136884ea12f388c710484f8306016c02e805f00b2015c427894f212e379470d8e052133173c1e38e2109ae388e8488e22a12f015c06d802105fe0d9c02d808300ae079c1239083028642562ac90938dba1c02848c5b32091423e0b0834f043606040d280530a8614fc1d94de78472379a846cead1d2e422e2e783c2a11306440e4507d868609bc83e508786820e02842c24721073acc8348eb6825304740948028a10307b4128506b8016001400080b720d60e6283fc53b096141f617f8380a0f741cc49c5079871a0f1a83bc38d20eb173c1e3507385fe41b2838c1910b9e0722837c26f070141b61a18380a0d71eac4158730a0d316c482447c790861f1a833c7ad20cb20743a048179056205a831c64d0cf9413e827873ea0c31b6c37850518016000427890510731417e41a87a88fb7210c3ed47cb8e721fda391c7230f951dc641c8770a0bb11e4201505b8306251a82cc9ed0306253a82bc7af0fe61d7a82ac00b00020e64829c4ed20a31ea4827c8350fc141363c188310e9d412e18086cc8dfb1b7437e5049801600042c8839b208f1764822c7a9106a202a821c16501b541060f6824ca03b15c435c483da03a20f281fc5c50d7140f60c98195065140ee0f68220a0730c3c12642c586b20b123a6c79d0e7320e43a647258e4a1ce281bc1a10692086a81ac79d0f0320e43c05033871e0e4428d503183da0d24194502f82ba14c40b642c584f20b12816c5a7076140ae3ab877b90661d8a06fc0df00320382393c7270ef540a638888010add211e11a88470ef3207c3bc477790861dda813c1050051409624284b2a047069c0f24837907220da420c843108140861a4821ca03f20244198800a03b1c943a9501b82ba02bc0b7901981f6405e3a688390e69295605780b114a9) (ReplayFast.packedGroup 6 0x39ba34ace6b0e2e3e62219c5910b6210cc7d085d910121c4441486f70d2910ce219868b8d9a1bdc55d4433909e39ca002c2b701e203cc042805b00ba017c02c80570012000400284330d163b246f48ead1d3608e40c881c90b5e072c7668aab9d1e164c2ec880b0e2a1d640ce82070c723b3a345c2b700b6017402c80570d163abc74e80b720e11a2e15b805b00ba016402b87e51d323a5c6f183f520e6171c2e58ea51d5218e475180e100ba016c7508085044e1a2a3f2c05b00b2015c2e790711d16379c7554433856e03c4079808500ba017c02c80570fca10cc71c8f7f1e8608e40c881c90b92072c0e881451fd23f9c7848fb51c2639f2219c7e500ba017c02c8aab1c12037c078805d00be1f945558f27000a10cc79a4e118716063c02980288867017402f80591c1208fc7a58227056e021402b80db0042050c21984d51e9a18e47a4868b1e8d10ce15b805700ba017c02c8e0901b600840a1814d0022297411f8f4b047a089c1c58c29184e02147a38433099e12147a6868b1c223d22219c38b09b2146c2b3843304da0624380853f076615c42ba85a70d9e1ae2713c4850a352aae3f282b701e2021402f805900ae00240008191155607242d780df1c3638f4712c1cb1bf6164c2ec880b0e2a1d640ce82071c6d2aae3f280f100be01645558e1b00b2017c11d8e411bbb017c02c8145029a37747128e269c6f18e471f4e25810a017c02c81cb1c7a37ec709c2931c252aae11c8247044e2aaa70ac4350bd1384e00480010b62164c7534aab80be1f9407880051ede3e1c15b808500ae036c52e80110042050c25d805f1f0205341c58c49188e020c7c185b11c26381426a8f8b0d163e142d18435076612442ed8aab09d93816702851a9c270e2c26784851f161a2c7c28e118b4610d41d94e0589760e2c21985db03d2203c2d5871b07661f8c24884ec8fcb001415b80f300ba016402b87e520e2381406f8e0a9c0b0adc83880df1c0e2e9c5d28ddb87ea0e3483983c10ae215ec26984cd1bb6146c215840f00220eba6edc567086611fa3f2c7e5044e001407880f3010a017402c8145029a376c79b8f291c1639847998f4f047e3d546168c2b071a0adc02b80db14ba004401081430976134c26b84cd1eb2146c4138df91ea61a2c7a84df98b4610f41d94827892212a441382971ead376e113808500ba016402b88011bb6381c1fa808500ba016402b90731c1e171c2e58e131c2a1a2c31c8e109bb7089c1c682b700ae08fc06d8a5d20860044010814309a6135c2668ddb07ea41cc2b883af086a10cc28d8c39186230f43458c349bb73cfc79d8f410d1618e479e4801871a3c9460f8e0518420fd406d8a5d20e60f04008857109a613341d783b10a76146a3f2c00501e203cc0428059010600240008145029a20043f28e1d1bbe38a411d81cb1c92391c6fe85b11e611f9611c8f711cce3e343f28f8e904f001c0008fa68e7f20d439f47e58472091c7c98f670b9e089c0f485ab00a6312c626838d00ae0f1c52e84bb09a6135c2668f970a361a2c7c8843d0766124425484ed1f2a1f9414b858f0c92197c38f88269003015c2e7800501e2021402c88010472376c7458e329bb7173c04280f1000a20040e58239047605340a280591bb52f365e78bcd0a35376e1c680570012000483983c707ea135c6ed8e351c4a37e471b85b91e63164c1498ea78bb2067c74fcf9b1015200602b85cf00b2200470c8e8b87ea41ca731c5ab00a60eba400c14d028a015c0c885cf044e0e3402c8083000e0004121824701b6429452e9073078e00440f483f509a6135c2668c451cc63d8c7bc8f750e063df428d85b90ace1a2c7bb85a50bb62004366880b0dee062456d871502ce0b6439f8112900341b484381ae8d1716e400580090b1a177c2ec88090e22200440d856f0d1618823d7c7f30f5d1d062e383c6800b001415b80f300b6017402f80570e823a2c76490711d393a2e07880f3010a017402f8057028a3a2c7bf8f431fca06440e485c903963fa47b58fe69d1703cc042805d00b2015c8388e0b1e9e398406c8021028612ec38b4741800a0adc078808500b6017402f80571e621d047568e9b032207242e481cb1da23b343b08e8e8e830adc0028f3100b6017402b90711d4203c474b8e9f0e823a9c72ac6371d491d0602b82b720e2016c02e8e9f1d4216440788e97010a020c0058009000e00040ac8e55092e0e743d687af0e361c7c3a0875f022a02bc0ce81d71d153cc60a28f3101be3da238bc497000e000438b4fa7822e413c2764f9b906a1d627b5c2a10ec2125c72d4f69810a017402f805900ae382471d8ddd0322072424b85c91c820a8471e4f3180ae41c41c6808500ba016402b800b0002037c7068dd71c1e125c2c882a1073a384c3d485c70e2a0f1c3f084bb09d905ee0bd83289d4f021402d805d054241a43b08495083a3a2c7538ea3031e013c2d28213055206ba3b0c5b10b22002400090690bb202cc409819d0e431c843b040a582ca0292711ce13109f125c150c00b000216442d88e22800b001407880f3010a016c02e805f00b20a8405b8145109e3cc471c82391e853cc602b800b000241cc2d785cf1cc23d3c7a884971cdb1644711c5d9208a0e72427c3930106100a38bc4ed20aa1f8441a80b10e7e0452150c39300ba017c04180572141)) (q (ReplayFast.packedGroup 6 0x6ba253c4a70a3538fe04d80c69c6f193433f4e258c9a169c33f412f871616ac0d7811f025e00a405d83b29c470dac1664e1b8b0e00a270cc799102506760c58037040e067270ac09b01b1384e04d80ca9c1f041404d80288d7f193434146bb8d7615f435f4e0d8322382e2e681c89c130e2c299853507651e1e41887869c0f087411281ef0191381635c86b70596136a6f8c09b019137be0b28161019137b624386589bd7026c06d4de9832607bc0144de7857a06e26f2c01d0b11378e1c2806b077120963ae881d1049377e0c885c90b1137763bd87289bb70c4428d482b906a1caa3bfc82b0efd37662eb81b71baf1dec4044aab8f6620cc394495983da092a3eac8310fa9209e02383b08ca7162436f86530a35206e1c1839a900320cc3d947e5831606723b0c6df0ec11e361c1859107c20e6a3b0c64f0a351d6614985930076067a3a1c59107ca17623a0c18d00ce0aec0db871f85ba1c6e3b188330f11034633d86ee819b033400880d08d671b742ac86b30dfd1c5e23c86448de319dc333858889e71b741b485570dfe17141a385370de2178438844298aae1c52211c42309e610a238ac6dd06d21c02389c5410de11c4636d86ef0de219342d085888ca309b431e462180a20eb21e3c0210036036a121c00d0e2a1c4a120c5e5081d038603e80e0846f1b7434b86ff0a121962070c38d09ae172c1e3400b86de10ca004c59303390016002805b0016017c0788ead00123b4407986371d910026002805b0016017c76685b1001102de17886cc810b0db437e4009800a016c005805f00ba3a6c0788ead1d9a03cc7648085001200040e58aaa8017001407880f300b6017402c805700163abc6f580b701c105ee38f874280170014078805b00ba002c74b8e5500ba002c002805b00ae01646f180e100ba002c002805b00ae3a842d880f11d2e0214113817b1d320fd431c90731d46172c2ef858d1d521774404871110361bdc310417b80b601740788e97010a41a420e86391d45002e005800500b601640bd82370c6e37c211bc17b000a002c02b805900b6038411c823b1be105ee005800501e2016c75b800500b603c402c8de500ae091c070400b8016072c002808500b60164004800102f637b46f085b10b26176440587150eb2067410386391bdd05ee02b80e1001608e40dd800b000a03c4042805b00b21f940e58ded0ec23782005c5cf071a0014078805b00ba017c02c80571bca41441e383f51d6612ec7588eab01c2001402d805901e237940428241048616c45fc8bf70322412400587610e2e107424a8e8d1cae3ad475c804f055216840d781bb042e0ca40838650800b03c4079805d00be016402b817b000a38e47bf82371e8512a61a98188894b1294254851a8e0715740c440058e06015c02c805f00ba05ec00280e11c111c0e0bd805d00be0014078826b1e4d00160bd80f100be016402b8191000a386c3818e41047617240e48e3d0596390c2d9805f00b203c470d8e3d010a00240008e248e0705ec078805f00b200146ee8e1a854317343664005800a0a8226ac5b10bb50a8602b80df01b600840dd8142800b015c002823784720382002c4bb02f600140788085014e017c0a2814d1cca3e0438b8f6f01be0904123805701b62974008805f1f0e3d9473280831f06384c77785ab1f0e3e0c2d8838b1f023d946248c47097606440df82371c0a159426a8f8b05420b7c16e83730516062484781ae85431e243c687110e3620a4407823d8d2615b42ec42378716122c24285891c2a0eca005c00b000239b20bdc17b01e6021402e805905421c0c705814d028a398411b823c8c8f14ec223423d9e660e3402b80df078e036c11e823f0ae216042e5801100423d547a881431c260b3c774827d04c606ba11bcf4f029a3ccc0a28e6109761c5c79b84cd09a612ec6168c2b071a015c06f80db14ba08dc11f80110046146c7aa88271bf23d4c2f48f51071a384c4ac8ee90c8e16ac2c483bb07611c0e0bd805900ba1c0c70681451bae1d0402c805d174a2e9c1c6808500ae376c1e38e0f1c0e171c711474182f6016402e87031c1a05146eb8ba5174e021402b84bb0e2e376c7034703854209ac06f42a1828a05ec1c680f101e6021402e805900ae3ca472f8f2b1002125c79682a10e2e3cbc25d874082f705ec2e787028f173e6c3c549598b62002c00485df0b1a15bc80f85da82f725640bd80f3010a016402b9071047208ec0e581d11c5239247238dfd028a384c6ef49598b9e1c0c0bd80f101e6016470e85cf000a015c8388247048605341c683c709a6135c4ac4a558e361f8c27649599f2610cc3458f968e070e3402b813f078d05ee2e7838d00ae05ec1e345b994aa25fc059895882f705ec02b826b027e41c2219c6dd0e0505ee078805900ae05ec5d58ba90866376c70c443380b203c40bd85cf010a0e3402b83c71c3e12ec0a287171bb105ee2e78191071a0014078808500b2015c06f8a5d214a41cc1e382470482090c1fa84bb09a6135c26684331efa3de4622851b027e159c7ba85b9188a036c010814d1ec6176c404880f0e221c6c414878d0d260b7c16e864706e60a2c0c4828902f525d616f884f901e1a5640e878c8867015c2e7838d078e037c1218247027e135c26984bb000a03c40428059028a05344ba85050e061a542198f9d0e2e) (ReplayFast.packedGroup 6 0xec2705c07320e537f604a872c909f0de416f884f0bb9376601e823c9baf00840634d8580e6346e2e39072904f01cc83d47978b463e1a3a9c75306121ff43cb47e38f321db21d8c72d02a20ec21cdc03901660e6a3f0c1570e591ece0c6822b1bb1002e2ac800a87633c2478a8f1307b239742da83850e5a1f8474884c107721ecc41987df09da124424c84971e363c0c2d3838b008e02541d847e182961cb23e9c5e10b111d8e01e8743208a08f23a4cde70e8b375c2ec472d9a363c547a58002895701fc83941d18fee072641c87d28007346c0e88ee900ba07243a48e5d1ec607447748f150b6e176c68d84ab0976202440888330fe61d143968089000604d23a4cd1b03a23ba478a85b7215d07460e881c8847b0e0c2c88eb8847300cc04441c98fc23bc468d81c900ae017402c8ee91bfa08e40028e151b09072670581450e92072403f81e483933c547898eff0e92346c748823d1e3a39cc2e58e0b071a07248548f151d3a209c78141c98e923c5468d8f131d2208f478e85cb095612ec3f08ef11012203c4088833103a1fcc3a287630fc61cb475784ef01123ad4774855d1d4e0adc0e4817304d20622739c19103c9382e3a48d1b1e2a12ac72e908d0e5e1e64409815909ae3c742d985da8957382c25581491ce512ae7488e0b09563ba468d8f1300b63a2c7be474d8e9a0dea745cf150b6e1cbc39687990fe6204c3b585d91d56163c78e8e8b1e3507463f081d11de13a2e78a8f171dd216dc397872d0f321fcc3dc876b1d160adc73685cb1e123c661c290ba9e2f17341638e6c9c17382c0a28e729d3b00cc74e87429ce7346c2558ee900ba3c542db90b69c17346c77f8f151d22016c2558ee90b6e39cc757423d898608f2255d0a10e910426084851a894f12ac25348279e2a176479b858f1e2e3c6c76885e109aa3c623a4cd1b1e12017c3a48e91104e3c542da90ac8e933c2478984c11c1508f615f87490b6608f21cec3830739413e0c681b89d5f06342db904e9c173c542da83851a36017c1dc87b310661ca404480031d4920be03d81910596382a11ec813105e08f23a4c7990e5e1d2475a47e19a363c4c83a84bb04ae078c7578f0900fe1f82854c56b0bb93abe78a83f1070a16d402f8eaf077141d6854838d04ae41d40f14827904e022283ac07f20e942a668d8f1304ae3c2485c81e300be3c542da83f1217a397401780891d5e1cbc2df87991e3a204c85450bd80be3c542da838507e205247578e91217713041dc50b984ae07a285bd0af1cb93cae0c68f2aa16b16dc7a850b380f241e2858c5910b62175a857c02f011242b639787991026176a855c58f1c8542a62e682c71cda175c2c78f1aa14301fc83b509f81360f1c014509da08a390a70cce190e5d3abe78a83dd0b6a1edc3d987f31066204439480891d5e3cdc78b4f8589a23e1284dc76d0ade1e6440343c3871a0f0a842c38d00fa135c1e24e6b80ce39aa38dc71b05bd0f0e1e483c2906b01742e09084902b20d440a5099857a1c7c6f35097840a165c20e85f69d9f39ac767479190861e44184508f8202125c01e81169ea306347a8508d805e0222834c4c1070a41a2845c34d055541a62e19069210f0aec7a950859bce19247b5c6931ed61db225cc6a705a512d625a8501097141260359048a0db1a9c26f506b87160ec2834cf3f07714156288850b09b1414684c80d8a09f0aec0dc4f87871601347c350498b7e3cfc6f3c18d1bcd1f860788d8501d637ac6fe47a98f52125c41a87e109e117de2ef85f6a05b05cc064501f89761aea7f4c101026d3ed62bf858100513e9e1c282c11d463d4c79fcf3f0f6d3e7602f80889f2f01740444f938f5220d47c8c72b01113e1e21f83ae9d5f03c46c28033005e3c0c72e843f1d5d3e16265851a9efb054c044802f1cb93abe02480eb1d5e37f27bcc8350f523ca27bbc6970b113dc602f85be9ed71e644174803906a200c2b74829906620a27b4c18d00ba379e2e08de69ecf0de41704f65870600cc1ce4f6382923a42415c82b0f513d660be81309eaf00cc7944f55831a170416081b89ea706342e181b89ea308a40db4f4f844e038a2dfc3850b7e12fc1dc4f4d80a205627a5c3f11e253aa6754876c9e833d040444f498b6e0aec7458dd71e6d3d0e3d988330e5202227a0c72f0f32204c2eb4f3f8fe61daa797c7b71e5e174a79ec50b08813cde2c685d89e6717143608f318b0618c2797c7f310213cb64008808904f00bc4134f2b845606da794c3830b3612541ce4827828a3972270c38d07ee209a26fc4df0a121382793c07f20f53c9624284dc9da319342d385889d9f054472e4eb9892e0e7275bc38b20593ad602d813700060222759c0491d5f05cc6f84eab85823a2a754c79910261752753c031005a3612752c385077204d43a387b49d4716fc26283b89d43390c02f8e9d9022022474cc7f30e590b562e5807307890b4e169831505a93a5e0208e128eb3062c3ac4e8b831a39ba73ec18d057a06e4739cdd70bb537760c681b71bba0222737c5b700ce06e2736c64d0d861af21dfc38d077d39ae0c68101057606e409b8e618ed21d1e40e8746856b01e41e142b1856a0c341584e5f824a14fc2594e558a0a13fc1b686fe8d0f1a8404246818d0e15d4340470186260c2c3804e4990761dce40f87729c8716d42ec4e418b56))) (q (q (ReplayFast.packedGroup 6 0x346c8094eaf82a23a221cdd0111d5e3f8c8348eaf1fc6076479190111f4e37440e9839a9d5f025402381d91e4640447d38dd1006e164c0ee8fcb03a63d8483a8e891e26051c80a8ee1052a019c0cf902b1d5d41d60ee8fcb20220764791859320ea1d647cd880b0ba941ee2e18157029605447e58ee11d9e3a2283ac5b720e3074c7b04e8f9f363a3a80dc0671c030aec700439b806e164c7b085b71d4a202c82f8f9b07361f927d3c04101363e9c80281d303ba07647b08f230b6e41c47f183e1203541c683883eb201541c62c985b71f9601b42eb880b1012203c7cd8f530d2a1d647fc8e8907ee3c4c80a8147052a0b7415d8ee09f4f026c0368fa7202616c40ec8f2320e23f8c21b8e9704c63852838d01b20d30f94805501b807e164c2eb880b20be3e6c40d87e5082207ec74b4fa7847e03727c3c1d91e46164c2ec4f7d847e38527b8cfe32016394c03185b702ae3f2c70084e105763a240a38ee09ec7055c7e5444b80ba4232222c4450a06112a1ccc03d07313d4e2e1806b0ef63d3c0db4f4b848e37de2e490889be737cc2608df69e933ba46fe4f3f9016417c235878c826b025409a4f1980d23c62790c6610b113c763b983089e371cf43fb4f17850a37b278ad0450ad53c4626186929d1f202c2e945e7895a0eca04ec5e7013a07e22edc5db1d1d20d62e1810110690e6624b83989dfb296c3da4ef18b7e12fc7784efb8a6e1baa778c7b51dcf296c2774ea18b8e41e274ac0671d5d3a4e3c9874a8f531ea43d24e5b8a6612c2700c591037137fe2c785d89bfb00e47504dfb87020c341664de18b360e726eacef309863bea09acf0f1de2052c09a8de11c0237fc6fd85b5098201a472d83b8826b37547878ef1026a08940a881d3089e37f272dcf2d0ad537f67868f0b1cb615ac405905f0f4a3c043cb86449bef13147904df39d2612fc74a4dd582ae3c3c7788135029605446fe8de11baa37dc7008df31bfe3c546fd4ecf898239aa6fec2251bfa113c77e4dfd9e22113c7868f0b1cb63b9c7a48ecf1bf93c462278e8e9e0714242b44e038962144422145db8982130c78841358296176c7788dff026a38022eec5c31cd504d66f085dd1bf601a426085b507721ed43a381511baa040409a45dd9bc201cc16a83c51c0637cc16084c315662bac17882d28bb73c3c112844f1e0515ae2ee856b0bb53c5615d84c110253c4e2568eb69e1f01cc8334f098aae15a2781c0e91b053bc61128ef100e6210a77fc40b0149306660b8c190a3500363a3800c9de3089483388429dd341147524ed19d4a164401e880b20be0e72767c7971e1d3ae603190b49d4f16dc0db4ea58b22175a751cf3f1d213a8620c878c9cfb1b3c32686cc9c0b168c1d7484390863c2c1ea8f1e9bbb14242594dd98f721f8c0db484387d60f4c78643c58b9e0f1241cc5cd1c0920d60348ea4906716dc73e483180ba3772416c3dd1d4104be0c7812e90470cec80d47b38b6e1eca1cdc383073520862db85da8e9316dc3a4481f80ba426240ec06b20d11f861c587e0900f0f648554805857a20d23fec05d1ea11fee1c58ed08fe701ac7d347f1870a3a8a279c06b210d00260c5800881a31b6c068442989e610a20b6c15d02d91b9e36986e68337062c0cd4199831606620cfc18b033d05be0ae816e82e305740b8416982ba05a20b5c15d02d50e5e1c1839687330e0c1cc439f87060e7a162c2d9058906ce0c681b287730e141dc41b7831a06da0dac18d03691be636a86f88f4b0f946ec41038f4a040a3aac7a50ea91cee3d2873a8f9b1ff43fd47c38ffa1f323ccc7fd0f851e3e3cc878e8e5f1e64397471d8fe61c723dbc7f30f6d1f0640f87c08f77207c3dd4737903e1cda3f6c8310fd91e0e41887828e7b20e439e471990721c623dfc8390f7d1e4e42187928f0b210c3c247ef903a20b2387c8330e1d192e411864a8fdb2084325456f900e15ba3f5c8050add13f63f884fc8fd31fb427e47958fde13f23c9c7e909f91cf63f584fc86131e5418447198f260c22081c73d0205003638c800c8e1f1c3c006471d8e3a003274ec5c7077d3a460358f5285ab0e3416a4e8b87b63dc215ac38d056939060c78e409bdb1b7c6f6419d8b320672380c5570e0109061c782408e271b6c3894621871618826fcc38b1bf104360b1810c8cb31b7c32c41f9832607e237dc6dd0df51bfe36e86fe881f0e3c207418182c206020d7c18f035d0eb61c583ac87670e2c1d945e98dc217a2377c6db0ddd1bb636d86ec8dd71b6c37543c5871a0f12144c1950511123e1c8848e8de71b6c37943af87160eba1d5c38b075539be2e590848d670db43594e6380fe41c2730c38b1cc537f67738f010b6e13823f0c437075d1db60dd80de8e5b121426c42258e5a052c11247638b9a0ec2270c3e50ec50ec632686c0837316dc0c6874503710896396876d00e23a4411280691e12173c6fe9072844b1f84396876d00e20ec427085cf0785087e10f830f044939761fb90728edb1f843b6481380ce06347f48e611cdd08f61f2823c8fcf01cc1e0c38d09760f023b6c72d1d223ba403383b11e2a16dc77f84e107923c4c767838d1d161cb2270cf131d220ec41c6872d1e2a3bfc72e8ee9031a16dc15d8e6f0eda1e643f388130e861764781858b07ee138424884ed1d1712ec26182d51e3939766fe872d104e) (ReplayFast.packedGroup 6 0xe720bfc049026205840bf851a849301d4813420d8b8606da09bc227056e12ec7d24061a00a11440308d57026e017402f8f611ff2091c3b68e62826f04dc7fc901108a2171c8028079078601846ab820d1d1200bc8668cdc820f041c144420d826e3fe422885c7200a01e41e180611aae08347f1803301123a64408901108a2171c8028079078615aa106c451200a01e42e383091e46013c80883c300c2355c6718cdf041a374401680051d32204412485b709563d82124c0611aae337c6718451200a0c24791804f00f208346e8802d2022171c1e190ad000904de1848f23202201846ab83b519c200ac019802f005a3f8c7448dd10b5604dc80a906b21a210dc2004137a02216d40308d5707ba33840168dd1026e089c802809b1022037403a90dd1dc104de80280611aae33840168dd1013600cc7f1838b005e3a24015901107ba16d41848f23031e114409b83b90f6a1ee43a387e30e5e3a9c7b080771e9600a415b81051d6a3b8209bc0611aae33840168dd1005e3a240198fe300560c24791900508a2338c66f820d00ea04dc770420d813616ac1c5818f0052041c08d81af042a0834194824901b933860308d5720220f742da8cdd0e5220048058ce09e9701dc7a54ce1a02216d40308d5707ba33743948801077212ec3bd90051dc233847b08e911d4e0adc809c2271f4b01d48284ce1a00a114412380df2009337603080891aad0c26808900501a6114430c80611aae3374670819700623e947fc805f07ba404c03b8f6103c6095c044859300621cac3948f9b0ef600240cf8ea7066a07ac1845013a0223e947fc90e91ba201846ab83dd006200142c99012a1d301840cb900521d211427d2c197200a114403080791f4a3744874c09b1efa078c873c24701b93e960308d5701e23e92872c75f1d3200127d2d0e51f4900160028088a1cb4014228823f847e037a184c5b700ba3a9c827827906be08d43bc8308a1c701e468d482b805e4234415823ca1c343348464de18936378286fc033105943763db900aa1b716dc3a1476f8f221dbc10550d980fa137285ec02f07ce1d0283bc2930331401683b900508a218dc85e50c38b56430a7acc0491eb112ae2b584510b9201842558d568fbb1f7426350d7809a0eb286ac4d320f1434e2c99074a1a316ac02983b2a19f027c120500b9e32402a255c3c907ba12ac7fc50cd9d3220442b550139d3220440308d5707ba390a729c5830ae61a0a228d01308a237440308d57000a394c0308d5708a237440168088a0273a644088e532026135480850c380a641aa816d0451035394e80880611ca6355a228d01100c2355c2288e5387e2402a228d0c300c2355c8668e5300b202248668e53205a3fe480990110b623a644088ea50bae3f8c2c590b708a24012866d02d1ff201e46f550cb84623a9a861d02d1ff201846ab802b006200cc0178f231fc63a242d590b721864012864c12f018d430e0308d5701da03dc7298fa502e6084471f50b787ea1f82816c0611aae017c80990110b6240b4015804d1fc63d062c88f40a05b404c816845b1ca5411e2c890c2a02b12b48058807202940b604d80611aae411c0188033005e3c8c7f18e8902e640b471f84370422401407b8fa4a08f026c0308d5700be404c80885b1208e3f8c8649005086e40b4744908d0e5242dc7b0807701b543262269012a08f404c80885b10b22411c808859100c2355c02f80a7202616c466e8ce101121ca440083b908a6115c22690c2a18f01d406d50c580be3e4a789c0511e251f8602687e0a1870e7440d90c18a4e120421287958f821e52795c5bd1e5542fe0b98e3ea17b3e940308d5701d6394a85dc4bb20f142e62cf881aa16f1dec85ac1b7215f089c06f50a9881217a23c5c78b05b9426603a8f52a10f125c834508580ea385283dc07501b141de729806101da355a83ac03704021f92838c03d0526067a80dc0670576413a7e5c7d50fd13dc601f83cf033e3a7c7214f6389fe1372757c57120e5376609d810c904f00fc2cf874105261ec4390819e8e83125c1ce4061829601821cdc2930eb21e2c1704061a02201847fc8073073616bc839900b00c23fe41e483f71fc615ac405905f1d5d0e6e0308ff900e61d041cd84bb104e41dc7b048278976209c787439b9dc20e6c7b081511d1239ac7b1482787923dc21cdc09500c2209c7fc40619dc21d047298061201613041cd8f612022073c2da83d91e460ee42c98fca87371304030839b1f4a08a480885c307b237641dc4eaf8f4a3aba7e5cf2d1c851d063a087e71ba13e9e26083d307711f9e0368dea8e833b8480580951f4e3f8c023815702a23f2c7448101006a1d043f38f23052606643ae9065022e124424c906b0b4e40523f3c1511d12055c7e581cf1ec240442db907b1cd61f9c7fc4741808e0e6c7d281fb0402096c79181cf1c823d84808828b0b6e1d027d3c39b1f4a00e47d3907104023c8c0ed81cf20363f2a838c15702a23f2c744849720d23c8c0e7901b9ec2406c80850698b3e1f9482b839c9f4f0f948084f87862e08821cdc39b20e104de260900a801b0404006813694ab29543da4f7187ee3dc21cdc39b02a23a240ee81d920223f2c79185b70eb23a7c7c3439b87920e6c729806302a23a24805901107b216dc7fc807303ba07647e58f230eb21d5c3bd81b70462)) (q (ReplayFast.packedGroup 6 0x31e464385990b6a0f64873513d8a32141c1c983cd0892290a873ce8f0339437e20a8beb184e410c0738b20a12f03d463e4c2780562c74023804500862df48a18b6b16c6309c5c54fe98962125c5274c2780121d7c3d7823d170d2fae078913e963710741f4881a91932eec8738c2690d70594873486190c2014c0238b2c90c32cec0228c1490330c8c18c88192086094240cc81910d60594073886101b22c82430c0f1103321ac20a881910c2450c58e8b6b0b3200ac3f28f9b10162e2c2d885d707e22e1a459c05b1fd121ae048841490c32e4c078809116a5206620a804510322e4c0788b529033141c28c816502c63844224841506220c8c110804f008a05940b18e110056069c8a0881901e22cea40cc20502c210742cb909712aa28bc40c87af10360e7c0888b2507d22faa20ac3110646088428c81630a0e059420a886b031e065c70888610052112458d88b3040a437c8a38b8a9167141c28c84490646058418c8b9119ae45441268c330456231c05a885690d7105418883230442058c18c8165116623248a1915310d609340c88029229244f45c5514982c24522435d143228a0594071816302ca30dc0c8886b0051450e8a5914317212326459841506220c8c110851902c60c64283816508920e2c0148191049a3d3c61b9145229623245c8514b8402081460e4c37a29608b41148c36a297146428785070a2a2e941158bcc9e9f059407148b3882a0c4419182210a32058c18c850702ca315c5b98c59182222cc1038449071600a40c8824d183e451411880e3175110561888323044214640b1850702ca105462b8b7310c2304410388b31e9e1122459cc11040e058c0b29153083610746258c43071600a40c8857922aa0eba430cb7318ae0c4419182210a32058c0b0850702ca063c70880290892310c20e88b3015e2182464cb6d16be2dac11482032289105620a8311064608848a5816302ca2c6c101820516d6063c014820502ca058c1018b6b1c22141c28c844916da0c8c18c904304962d7c46482290be6231a464cb6d06460c4418c850704962d7c114906111912c6e188832304422c6a8a9c16302ca22bc45980289637058c0b2886b16353d3e1c58b1b90ce00a220ac311064608848a5816302ca2e4461984150052063c2c08c1d1e9e322c8a98ca316361d947cd90d3199545561fd81e2a2a741cc8a6c3f703c53d3e18883230442063c60e8b910402058442885190a0e0e4c2248dfd816222ba58dc1650b8601ac58d441586220c8c110914b1722186420a8cca96373d447a7441598660e34651806b0b860e2c645803916360c8c0ad816106320f3c2c8914d0f5e1edc1ce881b1bfa0ee429384150902153c39e87c908c2034c114824b10ae02d4451514d80d6170c0b2876b1d723d3e0db8f4f1795452e28c81630a0e05940c88029071611248a68b91229630748a8c1cf01e22d3a8a5c1610402452a8a6c5070a320e2c224838d21be080c2cc88b3229a2df45c0803f171616d41e7914f9d1e00228a6c1610406452286fc38d0716058486f8205229722cc8a4c0b110a5437e5be8b8116d6165c0e78b1d21be2e2a89ecb93227a451e5c98b910b1a0c44191822116e6058c18c816516da0934115914504062dac0c78e1100522df41c68b8100d60f3c3d9514582c6059445188a1005144f60b18165032244f4014514384062daa8a0c045163a44fe0b280eb01b62d7a89ec38d1702116c8218b5e81a314f41a680d094ab12fc52a85bea27706f40df9078a27302d40b7513782560be40ac5135860a056402781e8a26717ec3028588a2630e441c684daa25f11a429080b502de3454890512d8b461684257479f86a6151488b90610cc219e23c3c7870f3d44ae37091298bca146a1d1c4790746100a893c54d0daa0574292873ca24b121425851238552444a890c52121e519e630185f90b1119a633486790b11447e2be85710d051ffe292911a8e771cec3ff40c18b4e3c4c83580c103014476288850b09b9446e19d80af02dd446629f866d222f0d4c37750f58a8a43d2888c32f04b2444288ac5830d09444e2d481ae84a71a7c2ac86fe849f094c18b824ea22307ac105510f89021e4a886c62b2211442e09284b0a2130dbc84951078c3e08d2882c53720c1211e30f88470df1440e246810ca2030d1c83050ff8a02137238ac5590e291c9e11a872708c143f635086fea1f706ec12650f98b52169437950f78be614b437350f586a64182879c405084943c633786ee838f071c71150ef8c0e17f42c4502786a2409a876c1a1055542b633690aca1d7142c22350e98b4641aa86ec511088d42b61a885370ddd41d6202841ea0a304ac25950278a6e3c8a80ac5a7075d4046315836f049a01dc128500b891204323ecc7550fb1401609182ae9ff306841564fe3890a136a7b0c08b03d13c8e30590609dc3172c1df4e9b890a12ba744c317043938167308db69ba30d9c1284d5784f21e4268fcd150841345e08881708f9f34540b847278e4e1f3a68ac7c10ea1338e2e58e0a99c3103c28d4cdf80a2381266ec6810b5206bc33f804f0c9e12c2555c1bb04951ed603e90668edb1db43da806b00d234523dac76d1a3e019c68b476d80b6017402f8e9a895701741ed85c301122aac1dc44518b3e41d21e1c49709e2296c01e87ad0e810c2624b803d20a6) (ReplayFast.packedGroup 6 0xc440b08319063e2cdc16682bb09e6258c3b580af01621edc5198ab5077208841e68435167516ee22880e300de01c4039806d118616ec46284c102ae05444ea80e7175e2e942ee8b9a93ab2de45b685dd16c523164628b8091872d9c0738b9e8b77425c5c3445181c6143c28a8b7308a22ea40728b3300de01c40398bf7188e313c26d84c102ae16ea460c0d5136516ee60f8bf706320c7c61f82cd05762752228c06d00f201dc03a8b33188e307c5fb802d189e0b1e26084aa81c7038c04a805501c6437c517816302ca0b1c0c7804500520e344298880858f23042dd841100aa038c86f8a2f058e039c4618e1b1c3200fc2cf913108a1230e46082c701ce015407190df145e410c5da8bc307ca2f1a460c05501c6437c5178b7d16d62e1c4608b8716fa055c0a88b79104e2d8a460c3e51715215e26e8f0e8b77038c04885ba90a7215c42983cf07ca326a42bcc79190e0f646404853a27a327a2ddc5bb02ca058c4608029071a015407190df145e0b1c1888319118618cc42b81d5039e0e0442991231832080460d8c13079e231e1bc88e090a7058442980b122a5215e1918161063209347a78c3710ae451405a88c6918716ec0b28163118200a41c6805501c6437c51782c706460c4418c821b039e2e4c4618c790c6609346478f4f08b62ed25c9c633071a327c1918319049a333c7a7845b178d230e1c68323063218cc1268f4f186e230c1e788c581ce2eea2ddc16502c62304014838d00aa038c86f8b81145e2df43198b930b762e2c1e785910bae20244008b871e32052c5b348c180aa038c86f8a2f058e0c8c18881610632063c0c8821b0c6609347a78c37228a230442a88c5224602d45c583e5170d28be2d1804707f628ba89ec3cd197d44c682b881aa247448c5be50e585e204fc35382d09833146428785070a2a2e041008c18a1bf4394163904321be03bc5af50dfa1be4392891c2011829439e0c78045005143965c282c701ce410c5df50df81ea0b1a869d04317993fa6330865881c7038c1638b8b01e22d2a657d02b036d1f4e027912281c7015407186330fa632bc5a183eb168d32be1f883ef195d038e3e983c9058e3fa41f883dd170e326c071909781ce2f0a7f4c7d307920b1c58e80e71642038c59f83d9168d1cc61f883e91901038e191831902ca038c39882b49c37410c5d14e19a0862ed262ec5830c2d1f4e1638c5d0fa603c45c34c5d8fa62d1a596c06b0f651f4e163816302ca1f4c70c8b1d1676384459690d31f36317270cc2c7227e4334002c02d00091f4e3e982c697d7017c1dc47d38b22058c0b08beb0bb21384405881120be3e6c74c87d3163a2c9401c8451073a3ca4596849116ae013c630c2a902612fae5f58c5d901615aa5f5c5b70b6a058c0b2905f1f361e942b588111d321f4c58e8b3f165e2c942288191165a013c1c680288fa700cc002913e861317846ef42c780aa2dcc6298c4f058e30fc1848b33005a0fc4002872b1d32417c7cd88110fa60e2c1c68c43188e16d43a147d397d6310c2c88f2921b61d0c7da8c5d183e16bc2d88c610b4219340c887d318b12fae0b181651c222fac60880290b2606442ec85b7183d0c2616383090d7f063c0c881e08613314c62782c7187e015435f8e1902c60594014838b071a310c623859102a2052c5eb8bf709820c2270cc047008a010c6218c11104e2f5a35fc3e5212e437a163c6bf18a6015462782c721be05345fb816302ca055c70c802907160e3462383ff120313044804e19831e06440f146bf858e05340b1850f02ca44c4014818f0322055c0f142c7989e314c5b980550a1e14540158c271fd2307c1638c610d7e137470c83c907b20f146234e19984e386c7da46bf98c2053c59983f1000a38647da42c7984e00ac0ea85cd16660fc435f8c43058e05345fb50df87920f941f58c431896168c5174fe99fd20fc41f28b33212f011c6214fe98b6e309c5b985d31c3700ac405881120be3a6470d800516651afe0e6800518221cac82f8f9b1e520e740cf8c5d09220a2c2d086c30d7d0b1e02d83f1184e00ac00a850f0632014c0288c1117ae42343958e991f3620440cf829918ba3ed463086c30c9a0b1c3fd86b90bc2424a7dac5b30bb1386e023804318861e945eb4c278b22164c621805318212fae029805118221d645eb4be782c605942c28e1a945f10d41d744158cda1bba103c16302ca3ed2102c57b0c2d015620a820518ae2dcc02a8c43008e2ccc627820707e2314a103c0471666014c608802b033b43940ce4055840a2dcc62b84150056165c02a8207182201140278b3317ae313c1f390bd0f621cbc00240558a0e14641c98449040a2dcc62b841d082a0c44191822100aa013c5eb83930a0e14547f48c4e80ab141c28c8393089208145b98c57083a10541888323044228bc02a815303d128be608804317ae28bc1498157187d28be188831f145d2f864a980b1148525561e68cc2840b08145c880e710c3410c5e548199056330a102c41506220c8c11085190a0e145440c8beb184e437c0238045008611242588be1040a2184640909707f2439a102c205083a293c4aa80e720862e6a5f0c5150a0e011c02184b10a3211240228c27040a450420e8a4f12aa2f9c89e8d1b17c125560b0895506220c7c0888a2f945e055c1555141808e21846408d1b21cf)))) (q (q (q (ReplayFast.packedGroup 6 0x312c21d80cd03f600243ab875f10021ebc1dc845708a6411a228c00d0a32143c283851501d603dc4138835179a32e4228807a906b16d40068161106a1cfc6f780cd0056013402581fb182a164c8a748358b6a017c053815b006642c42c8880b1012417c400881b0772104422b84531bde411c0078deb162d209e0068161194e325c21d807b118a0334015804b18f207ec60b90b11d3e002240ccdef0e7f10ec21f8c7c8b7700ac01980311886304421f8219019d11460079042847f164440d423d8c660032103c3f5013310d473040878c66312a03dc43b1bdd015630680c6801b003411f8cb7010e2d3c1fc8ca319960154645807b183a167c1e4909d001a08fc65b8087169e0fe46518ccb19860154645807b183a167c01f83c902c605841ce874109222fbc021813105163dc2043c055191601ec60e803f001a0f24043808901322fbc03d8c1d001a332c02a8c8b0b3e00fc1e483270a32058c28785150e56417c7cd839d1036067c0048491051605fc0598b90813300346658cc300aa322c1e4882b010f015c02c886080f701ec0228b4f001e012c228407b9996003403d8095169d01ee02a8c8b0b22063c00683c902c605840b2803300f6328c1c680291986015c4158bef01121cac82f839d1eae12446308cd880f70154041800d00df0ed41ff4055847e32dc41a823f196e00341fd8b4f1986015460e816502c6384401683f51946017c66585b50792022439488011e32301c03a823c80ab08fc65b800d07f62d3c0168ccb0b260fd44168ca2801b0154103800d179601e40368818801b081c02a800d180e01bc03e8818801b0034103807b191608fc65b8087118a2d3c5c880350b75003602a873f169e01cc6518385104e30cc0c6807b1916015c11f8cb7118a2e4404c815702a2330c6378bef09820aec0064835918a2e42413c20700aa01fc03888199946230c5a7420780aa081c03b88191795081e1038b4f00f6322c02a823f196e30cc40c8bcb00f201d44628ca3180e2e4401682c7198520661038b4f0e7f01ec645823f196e23140728b90840f0154287851500e601bc6518c071986136c26089f280f7081c02a807b169e01c4039806f1866328c6038cc3098220d42ddc15117dd01ee02a85bb186600cc103805701121ca44008cc300aa01ec603807f19463c642da8cca8b7700cc103805500ae330c0448e991022436c6654207840e2d3c1f38cc2840f0154039895519450156665873f191601541f28cc280ab081c5c89043179601540728b4e80ab015439f8c8b0a0e1464103844917220c8c18881610a2a010c0228cc309622fbc111849712e62b7405a8a4480ab410c39f8c8b040e2e44665832302c60c440b28bcb00aa0f3c1f48ca3169e0e3468d80290b76088c40c40558e7e322c1038055172203945a7815703b205446618c6f183a209c5f7473f840e2e44665832302c60c440b0816507163844111873f0052410c66188191a36328c1ec885d015e22b240ccbcb032230cc19181610632335c12a823110aa02bc450473f808e2d3c10384519722410c11ec0e51795081e665823f196e231464584511946346c66b8207005601040248b4f17de0fa439f823d19851cfe2d8823f196e23147748c8a840f332c11f8cb708a2328c68d8cd70b620e344628c8b0b22058c0b08165040e031c4ea8029056a07ec619818f179630740318231007e1cfa228cccb047e32dc4628c8b0b2205840b28451120220642088a33018e07ec1088c1d007e42e43d887210fc928ce480823f196e231464585910056010440d90c5169d2066480823f196e2314645816102ca03240208049169e2fbc02f8818918b01344624901847e32dc1ee83cf169e322c02088c5886e37ba228cccb047e32dc462843719160f3c62b83b506460c440b0850f0a2a05942288b4f0082031c661814b043a301c26d89010b752316191831102c2059406480cd00960872461c3db1985114682180eb179508fe11f8bcb08a2113c6514451918611445c8804d118a0fdc039820720e523165a7823f118927560b18165032201fc014496380820322461c4650a0e1464220823f179611445c88def0082230a11fc963047d1cfe65787e4847f1cfc62b823f1946113466b496388a22e44232873f18ae258c0b2807904ce036239fc73f08a22e4423283230622095c10e89638a3205842838165019a031c02684408e7f11445c884650a32058c283816500961cfc2288b9112c62f2c4ea80ef18ad2756025816102ca27524b1c4511722012c0b0816512c6315c4eac211018d258e03680f7169d23160768bca918703b45a7473f9c2211046f7445188a203cc5a7445181d211445e545bb82c60594873445180da410a121c24308a203940748b4288a32c740768b8484872c845af80f3177d0456319825081571a7c26c40a988a216ec05480e701d62c72054c5bb01c602a458e8b5f00f201dc03a8b8116da2d9c0558b79170e0f6c40e40ab81560b1c5c340ab805e054c5b140a98b7611440788b210b7611440788b4708a203c42dd80e300f22cfc03b8b2f0b8606341c280751652015c00783230622058428785150982136c4618153164a040401a90b50eca1dac39f82430f6e02a405583b9022a255c1e483cd092208848748b3a9187114407885bb1652130459785c301ea2d0c07180570646) (ReplayFast.packedGroup 6 0x19cc30b81f5049a025489d83ff21a207a257ac62b03da2bd48088deb206d310e1ad89b4987f02540f44c3785021962619c2810cca08da005c69f001530ae13f8028984f096c0f5833d0a5a17cc0598bc70eea1e645e54c1f85f2271260ec54303011ac631586428d571ac43554c1b9822003c0239079080128ae12e825f145530661ad835914e52bd61b79080930b26143d98af4982f15d42b886bc982b03544da4c13809a0eca608c40307fa01cc83c4c07874211025fbc62f0b111aae355858897df035423580fc97bb06ec5ebc09503cd2f360598bcb88d643ca5e3c5f3173d18fe315826b0c7d2f0e2a1834f018a054c0c04bbf8c56099c31e4bbb812a07925dac271034221841554baf83e217a25d4c53122352e961358b7d0c792e8e1d084b48d4b1a6c3528588973f02cc1054b9b846a1ddc3cd4b9384e202545c8c1a103d12e161a48267035a07b410e4b7d8c4a18a42c44b79963a33725b9c053219110d62a0843492e709ac4b948c986ce232211ec03b04792db62db8f3696d70cec897419d87b63e7201bc03703392d9e1f08f488f530f943d4412f80a204ba060c5a701812d8e2c78fb496bf12148854b5b88d244825abc34b20092d4e1a48ff888970fc42254b4f807641da5a1c05d21951d0601f90688daf00f43a0415f80c63d42081c15f0205192e36b864a8fdb1b5c3f64b1984c62c6258bc33b162d21ae1a6886a90bb0cfc42e4b3f807e42e2106c06b04192cde1f38f56966700f46f04b2f8b8e4352594c33d21ed1fc603487f08db3169436c40878b4e021a4eac38d13a92c961a391049643151488b43c580fe0f1258ec0531c8110d636d84350856376c8304b1986de18bc0df9040962f14bc89c474d8a5e1d3489c4ab58376388a555c55706da1bfa522c53508f615a2519c32f04be0dea060c3ab0a8603024f9c52b22351ece29787b292e706f40f0495592aa162436f8281206125560df8629208124065c48b870a3523261369039070123161b58aaa9187101429384fc915b13fc284867520a121ae33786ec90c30c7418681a104392176298816e90ab0da44ef4835862e0c2c138860d044120ae34f86c8904f14fc88546158c2a1c4a40cc12503011ece058816e8f1b0dbc31586fc8e8b0c14366473f8d3a3dda08fc2ab023e37a2398c30706b20dec390c2b904651b660258219035d10f6217843d0a35179e01985911059143e1b780de89331b5c36c9028847b126414c811681530174753408780a2179a03dc3db07e238f203bc00f20e5015e3a281b680ab0aec0dc40038006015403b8b431666015c0778b2080ef01dc001805500ae2c845a380a9001a2d2c11e8b530b62116c59f838d13aa1c840248b3b09c22c9203bc00300aa015c5908b47001a2cbc0318077167e116c3198b5280ef2cbc0548b330e4218cc59d8b53169616441f287b280af02a40068087001e01ec0018055010e01e459f8b4700ea2ca403b8b2f0b86143c28a84db00ae2d0c1e9844d1f4e1fcc5a987b90f6e2d6c3f188110b8a3a4427982b7166e39b45ab88071695015602a80a88a33055c0f04055801a146402a45bb8296137228cc00f0082038a228c03f0b3e1f920adc0771bd5033e00f8de4810f37ac07140098b3e41c2001c00d0152000c1e487970e620022001c003001302a46298009001e03ac6f58bc68013003407b807b1965000e0548083001a05840b28009071a1144043802b006600c401789d50e7e056c06787210432000a043c451015214642dd80870152002422885190b760e343c689d5009a20623c6c0a90012114428c85bb001a058c0b288191c221c841128cb9189630ac2c9878c9033410c62180eb17691c862d190b68b77003439f800f1bdd146622880090152003428c800f00f201ec415451988a21464043c087047a410c4134087810e003228cc7210b2211440548519183e312c02e8819009216ec5eb481980f6003228cd04301d62e9428c878d80ba1eca390c45100120e3405489d500961e3403f87208f1b0e344ea804b009201fc435878d103220ae625882781d62efa40cc00d02c210ec06681fb1032016407585ba90332e8c8438bc28f1b2f5c0758b9a8e43020c19183192086094473182ed03d1146628c850f0a0e145486945bb9056313a228c451001e03dc07690a488af16dc2eb445188a202a422b800d02c2059407b80c70e42415c3c644579bde02a2228c0a9001a03dc2dd415b982a2f742d28219035e0a8c0f34009815211440ad8009005600cc07b881900190026041800d02c2059400480f7019201ec063882703f608643d884570005209e208823f0e7d0026006800f0012209c208883520be08fc07b873e8013012c00781fb106a3e6c00480eb1c3520d67c8816500be017402c88c8904f0584066415b82b6311a3c6c411087610fc625878d18851c8600681fb0432002460845bb82c205942dd415b80be00340b081650b7600340b0816502b6032403d80c7082210fc62581fb0432310c3c68c110f62115e390800882b716d458c80a702b60584026804b184e310c6088457019a07ec00487570ebe20043d783b9103610142a7846b208d115e0268c430b6a003421d8c4b1e7e3a92228c0a9001a11446238c5900be0154015845680ab05840b280550191115e2da8b19014e00340ad8161009a012c6218c11089a)) (q (ReplayFast.packedGroup 6 0x47e298833f023e2172697c023002a0322681cdab1a5e03947144bf78c5a2fda680c019001e032a66ec025002e031a66cc3bb0801335e1ac837a80f70e4c213400b80f609ac005407b85f201ea667c3a120fd2c4688486fd0ab2173435e407b962201ea665c25102b6093265cc1bf049d31be34786f89623002c1a0908295af012402582b0957f0d3487848478a76389a412c847161d03a6074882501ca03b46cf4847908e2c42005c2f9001529f6326901d0cf926161b690fc92d70aac2d482ae92ab0d8c06a861f0aa611ac2028726908f1c1c56b400b801601ee03d89e68cf7154c423407183c207a40389088866707ac64b400b8306002c3678a18841731bc105404384ea330a005c955001601ec4b5400b801619ec1a689550f0a0ccc021833b015e096c0f589850ea21dcc10585eb00f60d34830851d04b61e1456280d51971010e021807b147d0cce03d8a7c80172554021828b00f62b6453e8a3f0a622ea412d874b0eee332c0058abf01aa0cca665ca3f14fa096c0f5836301aa441a64bc33d165239245e34c158b961ae24aac9550cf60d0464b89b504b61e1460a8949141228042958cb988d6208a4c2c33b13e6261264bc0430cde29924aac275136a0d041c0834104ea0c5464b819712a9325e0218ccb143607ac12d833d1972325c63782089997010c4d0411f8eaa047a661c369070132e64d080af129132de31386fc996713fc25842c388d6049e06a80fa8087010c09381a106920be409182c2977307b4131821c824f010c5dc804305f2049a657d01701fd329e3058ca39d120e02629c36920dd20fe305863c86fb02c40b5412d867e1eca021c2f918a604b40218a1b15ae0d2418a81a105562d4c33a8ac90a52196c0d083170692048c1be896b0eaa0cfc41f86e70bd609c410e437d821e048c4b5833f205d04b6021837d008604b418a83490342255615588ed82a207a2332c48b0d32199461b41df8296137a096c37f0087010c4aa8c53025a23b447781de993f15648844c2b8692048c04e495584ce010a0efc1ed0692068410e85eb00062552096c2f50259070613e82cc825b010c1328c9e80870be4021411f907e1b9a021c27118a60d2465188ef11da010c0d081df04fa07041558189025a047a0efc2711946010c0d0818902ce30ac0f4404398a6328c47688ef04e206840ef80430312022c08fc1a10692047a651c271193f0d241c04c2b834206441a48071008642242bf8949023f30ac81b831d023d20966808d5f01e63872074cd0119de03a4693404383420d240218041104930ae05f834902e602e461582aa970b368469480e51c3d25565c285fd12a9326e0f481e1191701c47064c7d80e237da629c37300f52e163038b84904b40dc18e82aa8cbf209432f4b9f83d62e7a619c5eb179530761a68784983319bc3674bb9869a1852161c2ab0c160b0a5abc5c50d812bd60d08271043d01ee50c818900f6299e3378b2080f701ec50d4a2b8cde0bf436749738c1621aa498c60b21e922e68198710916f02c480c47bd862e088a093c34d04e206843058e0710c2049c15547858c121c4a390c3310f6501ee17c870700f508be09e83bd09bd01ee03d872103121b8c145800b024609ac117825f14ce22e445b8a6506de18ac3c2878c845f2874135834b0c561e3488484ff0ab20604770822e8f0b30cc34e86430c7a44cc23f422f93ea08bc2368f7f0c7a10ec23f47218e0e01ec0f6834904ce06240918721034240dc4b982ab017202fc0ca8c2a8e43099c57a89308deb13fc87542778c1a37c20fcc6a70d9906b637081f1065101ee03d87071439033e63e86cc813b031460e407b80f6033c0d6827d06da188c36e818902c20d2c0918b57065240f4155809d03f216a40c080250d5639520d6c9b500f6033c50c8c190c4e1b8c14586f5001606241a5812313ae1b3460a8a2b0d3e1c8413b40cf98a601ec0c481230692189c3118a19035a033c18a90ec819f30cc067908918f106b60d68673056101ee03d868714311c863ce87210f410cce236882280f73054371828b0dea002c645818913ae048c1a58a2b00f61bf437d831509fe0aac0c08197014e26d419987848e431efc39b87208f0b26844fa81eb08da0824398c0fb0e4b1c943ba407b983201ec50c89b50d3e1a74091834b04ef28ac06f83bf04ee1ccc3de872193ea26842368bcd01f628040538c1c84ef0ccc36987770e62268411781eb17721e4203dc9b514321a7c34e879d0f361e143bb8a2b18320ccc36980df077e01ec4d0822f03d62ee43908718845f27d41db8a1080f71a24091834b1c5a385c5d6822f0e3209dc15581d913ea38ac03d8d02992f26845d48948991f11b41db845e991731f4371828b0dea002c37e86fb062a13fc0c483490246060415580c504320844320c47f0c8131f613881a118f23d847064c7984e231860d081e0983f121472f42c384e22182117c307045e0b0a005cc1f138a002c6304c6f8ee61d42630ca190d9e1b3433a80950312048c0ac80e1105e0ffc20081e508f2434262cc4790c1a18ea62bc09508011f0e3e187a298a706241a4827d024643b2627c67d055d312e27f81808017002c50c4bdd84d62f72623c3a10889002e50e8c1f138a09ac0054bcd8a5a17cc5e648ad804a036a005c62b2212002c1b786430c7a11e457a88ad0d9e) (ReplayFast.packedGroup 6 0xc045258b790dca373a1bac61904ba0ddc12f8375041a290c4a98a270ed61ecc31587b70e96293474588411c0d213e1ee916085cf11ec066847d05ce213c2e38d1b077e00640078555048229dc5c68b8b1b8e0f9c5248db494ef0fa41f885551b662e245c38a49875a0ebc25388ab8b4e4522427cdbd07e236ea173c03108f60334319847d01d60b9c6df90e31ad50b9e07580830aba0b9c87185c7077e31e46b484bb16da203c773912085cf03ac6c88dbd1ac601742c690af00ad00c623d80cd0c6618dc23e8f2722ca00c46ce8dbf0b1a36ec1f882e71b52213c15b80eb1e96358a173c0eb1ac63d2c17781cd14ee2922018c47d08f618dc31980cd22ca16d41ee82e71b4a16342eb88111d3236842f380311b3639846c042e788fa11ec31b8633019a45941ee85b5070a119430c80eb05ce22ac2c685d7101220045f5837d0406458c6ad85e71cc23582455c0830bce38140f442e781d60f744558d6b1e960b9c1778a4904be2b02455c0eb07ba16d41c286190b1a175c404880117d60df40e68a7686fb153c2eb88091156290c4a98499080a14bc78e815d0f921ce43df873d06fa10842408ed094ef097c101825b1ab63d2c12382e714ed45966d180eb1ad2458e12380dea2c30f6c6e3515f8b6e1754404877b02be083467490e319e1457617b90a69c8716441e78e4280af16dc02b50f1869a14dc8784f41806616d47a0431f863e0c6416644d189a23b8238fc71f1d21378e2e18de2a2b70c2c1868e6f078a0b328acc5110a0612ba8abc5551fc545562998f03095d454e1a082ad0701454629d84ae99470d0c651514f8f96158a8a5c5351e7a15a28a4c5332049451e18186cea28b18241474d5d868e1e1267fc36f0df917fe2ff90a882db0cdc0b64c799aba03c467f483f84e620fa1bec52f06f92f7617d8c78833b0bb45ee403180620672308c3510c212cbe03e8b2e8e9b0cec3a65135812244d269acd3507c2352a8a1c33b02dd41b609f906c85a30c2c16849158b961b0213fc4e909d6245208dc11b04fd45062d383b2a27f03a407580e701de33ca07ac0f701ea33a289ec019001e031a89dc5cf0b1144e650a84e5141944c627289e2a25f01341d74f8da25e3e325c2cb852243448468480f11acd304e21f8c1283ef07dc2f4509da13a44bc07b8d08a25f42747225123a1da43ce69a90f31a95448607380eb19e9445e12e825f14590ab618a830b0559442e0108013019543de0c790f6a213151437949778a4614944bb510787d23f52882c525104543f6026906a86630cc40b750eda1da3f6c1e88feca1ef064c10e50f3879e34fa876c3dd07d23f3a873c5210a3e2b0a545c5210a3e2a2a56bcad71c2509fe246827ea1bf04fc0e050d39cc20eac31085a70561432e5c480f116912b36291851f159943261b283671cc525e629285210a3e25e2862ca0b09ca284a85cc541088131762ba8c5c9ce7063c7394dd9816224e2450c25f04ba228213fc27f1bb108162b882049303148c2928521130137b618a8deca16b122c35484dc930f148c292851f130d42c67f28ffd07ba3512852c5a30755304e2d18c1285670c5418582b2a13702cc057894296a7264484d486190c20be45a950878fb6421a4a8c0b112a129ee12d8a7a98c30be4630509d81d603bc6a2509b932e096c4d650978afa15c433e499184be09744c84c4f92d6313a843c549098d36ae00d800f0261198e3318daa851f14f414748b982c2151445c50838b5219fa5afc53f16bd42062d48684a0ef16940d75071963a06bc2d28440858b0d64162506f8022003c06d46118c2241a633586eca0af19541445051860a1b3a80bc55301aa405a68bc3370a56345a146c53d095d08262d0868482e30574146820902e102761a7809c84cb0d9c1328e40a09b055c1ff504782ae1b322a8c3610aa1410e1a382eb86ca0baa6edc2791bb540e61a38414853b0cb414e5035831a426c0da502f8d3240ba819c65b0d8940c634c86a321dd40be35191328ca7172c3294c478376311a4aac1eb04b62552814c1eb066a1c6280bc61f1e391b9e19c86e6a00b15c42d280709ff315f4798455b8ab6146a061c1a301853e9e0d2821e858b0b641624f9d834a07827c8c30503cd376e19b8ddb1bdd3dde011801d01b13dc671284b29aaf0d7c6ab4f6186be09e43a940c38186086a7acc3691c813d5e32b848d05113d4614282ce9e9f1c1c50d426384c606ec1b5904098df1b341d8c3b10d9d15462a88c6e853709e416c829a8c2b0d4430a4f49834602440f44f3f834a1a12790c1d902b10bae1758380882b14f420a4f1d880a11ac2304ddb8222376a774c6090dd520c61ed85c31061183e2a0860e9d4f0c3c665430783c20c1c0f34e9f8c9a1ae2744c52f179539262f5910084d30d9c1348e4186020e02716c2ff198538a61a386ee8c1f183c713c66b0dd51c4e2a087130dde17fc3078f209c370d9417383809c3319b4367428f8cda1baa104c293051e3c741044dd78092375c7ac428d866a0a32148c2910411311e0f081e7060e1b3a3c8c35b14651dce1ac8a32851b1d2c3a887910ee60a32183c04522250a36183828d04111e1e23c8c46858b1e1c1624e078aa61be23c3c78706f537de33886ce9bdf0cdc295811102d937962b8867e85370dec81a829a9bc302c408f4ddba09a0a726d5c6710b11))) (q (q (ReplayFast.packedGroup 6 0x130c15f8095156513b628c838d0dc21b7c0c783770b1230942d48c3b09da30f415f86490d26130c61744ed8dbe1b7427686c08a330e3437086df0dba063c2d785b306ee162461e8c250b521b0461d84ed897630bc24a84ec89f3172c26b86c089e3171c318445998421dec6208e9502962fe21afc1d910120d7c2b58c5486bf20243d381db039e15ac6368c3106be328422c9049198111660e781d903b620242b58c310f4e0d7c65085c300d6335422c81b70ed61edc6f184bb09f2171427844f9864a0c6c1268cd108b6037c5e444f18dbe0c6c36e83210d8212660a582cc88b333540e78c310dc21b74113822b19a20f0e2e2863086ef1b8436f818f071616ac2c443758b2a125420b839686bf073c61881db03b21b841928517064e143418d85050a26063c1c6835f19120dd466a86530b1616942d481a5198212bc6668cd3092a3ca41cb80390822105c5c68cb51d2e0fe41258bc904522a121bac1cf03b2076c1af8c8907060e346188c6d0dc21b7c18d86dd0642063c34485c1057a0b3c1ba85890b1616942d48ccd19a619241bb8cd1078611561138630878730c415e85c100e606d43b487ef21761a4a1bbc22b0bbe40d21bacc31057a0c9418d85c7049a3344115809514dd0d7e1c68c3118da1b8419285170dbe0c9c286831b0a0a0c840c785ab07ee194c2c48cd5059e171c15e824d19a208ac537427b8b6a16dc6144235998a28bc658420d841a2ef45d38b2d179d08363bd8eb91872116c614419b994232241e88b4c82ab16442c78c9280cb170c0af902b08a100c623e847b0c6e18cc066803100ca37346d18cf71b0a36f40cd8d69041a36241018999019a37346d18d89040616640aa8dad06f209ec11a8db5075e0eb42d385331b9e1bac37282951482454c518427b808e08d46da415582aa07546ca41559b46170c0af87651f361f9401d8154841b368c23d847d1cc236d41068235879a371a106c1cf1b2a35a42e1815f0ed61edc0a58de31b8e13046be419b80ca11ec066847d006233dc6c28dbd0c6e368c3198dcd0aba458c1bb8d951b6a165c6e383cd0336080c6c481db1b5a20741e18d7d028e35d20cdc3cd019a066c6c4874103c2125c0aac1551ae9066e6d181db1b5a0de40c38a3680cb00c423d80cd0c6611f411a819b00ca083467490e304f5083667c858d041a09ee67883d919e908367938ced0452457a032c03108f60334319819b19f2163411a847d00ca33c48718f2719d20d7c6764065806211ec0668633033633e42c682350b6a0834674835f00ca33b42e48cf50ba6202440083b91e3216fc25d8ceb19fa20bc165862b0d761b040a68e7c841b00c423d80cd0c66066c67c858d215e08348b18cec841b01ac02b419b88f60334319863708fa361413d819b06ee11541ba8dbf1b2e36dc2da85910bae083440443758b1a033422a837706ea16dc2eb880b1012417c1068daf1b761b5c0a88d72841b1dec857820c86eb36442da837488ab0ddc20343b184061f921bbce610a31066e13d847d1b0a11ec0668031046a18cc0cd8377080e011c1d783b10b1636fc6cb85b506f9101e20383cf07b236ca203cdaf07ca36ea1d8c58d1b0a0ec46c885b706f90ec62da83d91b260df67548eb886ef358c1ec8d66833711ec066847d08ca0ddc2c9837d0b6e0d7c2eb8d6b1016080c7cd819a86fb164c6cb8d91040616d4747819a86ef11ec23e83771b2e35ac6c5835f1cc216446db43778b1a0ddc6c88d6306bf018c1af43778b1a16d41bb85d7101220040a58d671e3235621bbc5b50b1a01941af83759e5e052c6c98f191af10d7e114805684f711f46c2847b019a00c411a863322c6073c13d835f0b6a0dd46c5858d1b0e174c40488011e32052c6bb43758b6a0e1406684650316164c2eb880b1012203c82f8f9b1002126452d819b04062e3c6b580650772115422c8375007e0e748608b3e86eb15746db8dc9008e0eb424884f08337290c4a9819b0fca1144202852f066e00ec3e7842086bf073c6df8d631b06080c2b5880d01aa07543bf8da905cf0de4130427b839e09ec1ec83e51b7e360c6d78203008e0ebc1d685a703aa14cc6e086eb0d9e1b94534427b839e36ec1e78dc91b66011c1d783ad0b4e075429986eb0d9e372c3728a690406361a11ac63708fa33bc6c28d9d046a18dc23e8d851b3a18cc6d2858d04f636348b18d5f00ca0b9c6d085c90b6a174c4048801077216fc25d8da7105e0754165862b07621aea173c5b505cd09ee13d8da11b0a36742db85d31012200478c814b1af50b9e6bd8da11e5e3c6213dcd851b3a08d61ec8da0806311ec06686330c6e11f401882e71b4636346d2823507e2368211ac6190aba2db44078a5b046a36742e383bf097613bc6d042358b6e01745b688090ef6413c400880b0b1a015c0c68465070a378c2a7835f102a163406a837d03d608d4393877909f2101420385f510061b9413d868d0c950b9e018847b019a18cc31b847d08ca0b9c4278375019a020c2f387c504ba0ddc0f18e611b1d1f162f38a271486254c51b84050a5e108459287c514961d540964a2784b60ddc6cb8d8f040639846bf4377841a1dec404882086eb11f423d8633019a0b9c427805f0062020c31b8dcd1b2a159c6e3837506ee096c101820d1b121dac7308e99047236d21bbcdcd146e079c0f18b2505e6) (ReplayFast.packedGroup 6 0x15aa1e0cc6d058e31941bb85af00da2ce4611805d00aa0f740f383c118d215ac404877b036e113c1138bb300ea38540798b7a87830f741e08b6d0c7231c21e0c3dd00ba2024408877b1d3206dc113863718e6116c5d980751c2a0dd60028b7a858f308c0368b39058e319c2e183d106ea31b2163cc6d1846063c02a806d167201741638c770b820fa41bac5d71d490b1e1c686e10a2e1b7c193850d0a0a1b7473784d70b96194c1e486c10b160adc0dc8c6c80ab01b422c80551672308c6368bfb00ba16dc1ba8c7707820b1c63285df8ada3a922ebc05d0adb204474c84ec858f01b459c8c6d078216dc3708517064e1434282818f071616ac3298c67058e20244008f1918d50b1e286818f071614143708517064e16ac3298c6700da2ce463683c10b6e15b463a82c704263cdc638456d900e31aa163c50d031e0e2c28286e10a2e0c9c2d5865318ce1f4c5ed802f058e31aa1e0c3e907ba319463385cb06ed0dd603680551672308c02e8bfb18da3aac3b5877b1d3220241ba82bf16c631d43e9908d17b50dd61388458857f0fc46354235805a163458d405588b201b402a8235057e30c4602805d0b823da43b58e9906ea322401980890792066c40f828b078209c488981af19a615c440284bb077d0f06007804f17da0f047354375986209c458e828b103d0afe22c805506ea16cc11a8271057e15ac2ea83ef07d20f742b6858d05ba0af47b487690fde1bdc34842dd985a3094614820718690afe404880f10221dec34a8e991ed22fd402d82bf05ba13b41458b1d18490dd602a85b308b208d4344832106360b3413882750bbe2fd461c805b057e18dc31a8c2d186a0fbc1ba858d0bae1b1c40887d31d3242345ea45df80ba20cc1f883e907ba13c664e8c85198e171c1bb423580da2d345988b2b1d561dec40487690fde0af42db806d0baa15b434984c31691015622c806d046a01545a68b3116562d742db8e950b961dec1bb8809167a1d0c5a44055871a1b8428b83270a1a14140c7805518622fd461e805b0b96194c1bb85a9184a30ec2768c2f0bbe1caa02ac05d00aa16bc2e58cd5181e3a543b5877b1d32202427883f1199113b61f4823880ab01741c686e10dbe063c1bb85890b1616a4276864b0b6e017402a85d917fa303460185df1015192e2768c8919a600cc2fac0890e5633042efd05f166d13b6276851999120f9c66044ed87e20fa4642423586420c6c166806d09da0ddc11a876d0bea14645a68b311c022cf228cc5f50bbe14622fac6df0dba30146078bff17fa09ec36084bb07723cb472145df8576177c2798e951941177e36f86dd0ed21dac3a38e991d6a022425d80330d82325228ccc311852179c61244ed80da1db422c85af09da30c45988bf518520f742ef85190e51177e1ee800501122dbc017821117aa1f4c61d8dff10121466400851889db16bc036876d08b213b42e28cd516ba303c65683dd1d2a1dac3bd8e99101213c600280891bfe2e640178ce704221f4c5f944ed80da1db422c84f105762cac6028bff18160f7422d8ba109da204474c844d1802177c5fe8053000a2da404d8211086e032a2efc3dd1e8113c62d7904f0ef62024278806d194232a426a8b410ba70fc464e44f18b5e413c3bd88090ed63a643b486950ae201b413884f10ba6138e5a683d909c5174e03683dd05ba066c1458b1c89e301b42b58b4d05ba0224145802b035d13b65958c0518160f7426a44e399820f745a4445980da079a22ac2bd06eb1b6c36e8ab115721c1c55d4235846a2d2464e83d1190908d611a8b3d07b631ea11ac3cd07ce2d02036c1cf03b2076c03683c906ea052c2718ce306420c6c16683c9008a0c9436f850d0dba144c13d84db08aa1b042d583af0b8a09342788235189230a45ff8ca9193a0aec11583eb14e2326423d84e914e508d61ec83d5185e08d422c84ec89e331ac1ec8c6689db01ac2798bf91e56302a271c14b06ea01b40ed81cf09e2143428984e304f60c8418d82cd079211542768c9d2186319c6148bff195a0aec2618e6b156e2f8c25686ca89e3052c03683c90a1a144c42b44ed87b20f546178c6b199208d40358de708b31634754445588aa0f3c1ec8c8488ab32741f28c7a86eb052c0e78c3103b631b460283751942170c0a88cc11d9e2fb21bac1d918aa073c618806d0792076c0a58375045608a466890e317910dd66188c6d180a0f241ba90e319a216f40a88cc117da39ac25d84c305aa33521bacc3118da301415d832106360b341e4832504960d7c668815117da0dd42de8e6b09760b521bac6dd14ea1bdc66a435f8dc21b74278406d839e07640ed806d18aa0d7c3bd8c6d18620dd40a58c0486eb1b8436e806720360aec79585af03661154668406d86be1dec0ed81d9039e1b8418d86dd064211642b5880b20be052c16684ed0b6e3ae42e986df0a1a1b742898bfb1742300c03685df181e0dd45ff84db00d61b0479585c518150dd63708517064e1434282818f071a172c32983770b4a16a45fe8c09181a0dd460083f90569177e601850d0a261a2415e904909ba06d45ff822b1d42302a2e9c06720363aac0db8f2b18e631dc11383c289db073c0a5835f10022fd4276827b1852146678c8c2e89db052c0e78bf503b6308c190831b059a0d7c2b5880f14b620a4286851309da172c61e8c2f09ba)) (q (ReplayFast.packedGroup 6 0xbc5c68e0f17d900ae0368b4d0a3200040368b4d03ae04bc0158ca082670be458e412f80da04dc5a64105860a000202bcc55064a0c6c1268cd108b62f2403a80f11c2a2e32015c5ab18aa00ac5c690b700ab03dc65a402b81e23152000c06d00aa0afc000805703ce30c401586cd026632241bb85c519a21434097818f0a0a1b8428b83270716194c65086a30d4a066c22d8bc900ea04140a1419b9982116c5e48bed005e404c4184133825e01b41c980330336069c6608f970e56417c0dc8ccd0b2e04cc85e87d317d906e637086db0426185c3e9841107322fb20d3c06d0726066c09786e10a2e141436d81a7199a084c30b826b0c7232d422180ed210a2f220cdc3c91cde066a0d3ccd30b3604bc18983210266069c0a282ae834f17ac66983930a2e141428981af009e012c5f684b7171a112414b849b083a2a9a099c03300ba08445c6841d1f26206a097c5a920a100ae02b8001057e015437086df0dba063c015837719120e0c097838d0b12162c2d285a9034a3334669813309ae1ada099cc31031a0c6c36d8321059e33542e082bd1ed219243f18ab9146a17bc2b7412f800200ac1bb8c3100da32840cd81330dbe1b7435b86b909760adc031402b80ae0004618805d00da079c02a86dd0b5e15fc09985cb0b8a3284668802b0d760adc827876b1d3204bc5c68005026f0f6c660412f99a23284097845b179104be025818f00ea427a015c4bb198212ac22d802b006600b40178bc919122e345f68075042204bc71f4133800230c403681e7057e0c6c19082cf19aa09d422a40639d46378a02bc00100da2d3201cc381118d000615f805500da0c6c1908057026e2cc459e85b70b2200e45a081330002018c59180e1059e2d7415e85d500da2d742c885b70dbe1b6c405880920be1dec41481b5044e3e9425d8693169219241f284e116b20e7459385a9087d04ce0368039168216dc36f86dd020620243bd8de7209e2d7415b84f8820701b486d8b48807301b47218591079e01ac3a48b5d070616dc0c68b1502661b4436e880b1012204482f877b100206dc82783b9044e0adc15c84bb0a9e3ccc5aa845b08a6186c591880300ea38547a98483163e025c01c871d073a206c29388c30fd2040c59987ec826f015c15f8055026e179c1ee805f184a20cc64a856b07ba017c2da86dd10121dec40081b7209e0ee411382b709763ccc648845b1f4a2eda09bc057057e01540c781a7184a017409b883307e2321209bcc7b0dbe1b7464a813709ae172c737858b0d820f2415b81b8834f0afc02a859107d2069c163823520be202c2ec845704f6038461e4235857e069c1f4859105ba3a64408845704690b7615f81a705ba08d2163c3e90b2216cc2ec880b1012417c3bd8f69046b30ec59b8c2e834f0fa42c880330dc21b7c36d85a9058e16cc2ec880b1012204482f877b1d323d9440d8f690922104434281a70342185c61a823501122dbc02c8e13174d0b1e2d483e90b221b8428b86df064e1434282818f058e0e342c486530b5e17644088e99078110fe24882a90d090b1e1f48591006630a422b88111d320b1c64e43c1987a0b7602e84ec826f1b8428b83270a1a141464a8c7b071a194a02bc2bf00da079c02b813707820b741ee8459087e00b48668f9687830b7425683c0887f01b40f385d106ee1b6c2c6858f172e336c108843f0409174615f806d03ce015c09b82dd08b20f7402f83b506ee16bc02a86dd0e9206e422b82b710121dec40081b70772035425d85d10d9e1aea2e8c5d117322f4c03a8f7c88b30ddc6178459005a2dbc1088b1d0fa630ec403880910023a2c61e85c51872116c2268ba7185a10dc56b445986ea20b4109858f0fa630ea16ec3dd00be0b748708bd485bb0f7402f837705ba11641ee802f17d22f948248bf30b8a11345f842dd87ba0ddc02985d7005e0b745f48211086e41247098bf3173a171422d8bf08baf0f7402f8459a19a02221e0c3b50b56014c03683b3218611e42004375986a163441642dd805a00bc5b2413780ae01b415f8055166201ac03683770b5e2d241ec904916ba17145aa845b0ad62c8c404877b10023a440db81370771015e2d5838b00da0afc3708517064e143418d85050642063c02b8b311682194c1678b5d057a0ddc2e38b550a1a16ac0c7838b0a0a1b8428b83270ca62d7436e868a80af0ddc03681e70db6015c16e8ca50426081431c843f193203cc5c142dd80ae0afc03681e706ee16ac1c9838b0dc2145c193850d0a0a1b6c36e818f0ca60dd41098207163a081413a828b087e1b342b482dd103e332465e856110490b7616e80f316dd0dd661a8061198a01741f8883280af0afc03681e700aa0f041bb85c70a1a16ac0c7838b0a0a1b8428b83270ca601f42c685af00ae0dd42ea8c2f10220fc474c800516de42dc61680ed1bd62e9a02bc58d06ee16bc61e8ce5199201741f88f3700ae20441188e9917a6112c0028bf308b22e621e0c58d057e01b40f383770b5e01546148375195a171465483c1101220443bd8e9916862ef403a8c9d07e2112c0028be317061166108809b16e50f062e98b6c86eb3aa47b442c787e23e5a15fc05500da2ce461182c718ca0f0463383770b8e31cc636807d00a60e2c0c782bf101220443bd8e9916862ecc63583f108962f6c082802901360dd215fcc6d057e) (ReplayFast.packedGroup 6 0x12bc24a8b3516720c4c18d83810d9e0de4565402b800201b437086df0a1a144c1da802b169a16d40168b490ad620244008f19165600e459e838b0b560ddc6ef81bf038617345aa84d9005d00e6000806d00562d2401681cd076a1414289839307fe00e42d48b59095e12543678ae6807301b40158001039a0ed41c983ff005a072c0c78b39166a1b8436f831306360e041bc88e115820a842c4402f88b63e94591402d80da138c015c02b026e00040e5802b18aa017c01783770b9a335401c87b90e5e02240168b8d1982295424880f721a210dc65a40398056000401783770b9a335437086df071616ac6ef8cd1038606fc2d78beb08b61fc425d8bc91f4a3012017c3b500be00ac0008c890066022439488010e56417c0e581cd18aa31b403686e10dbe0c4c18d818f19820ffc59b8e8b19a633542d485cd00721622015c3dd0ad6000401583770b9a070c0df86e10dbe16ac1c58ddf07ba16d40e5880910022fac25d802f18c6316c3f8845b17f23e945d5402f87ba017c404880110223a6407b802f1d1642340028bf3197a2e6407584371d662f4a017c05f011200bc02a814517d1015660187f1199100ae2f3802b19260f742da805f00ae01545f540578f721edc39788110112001479b802f16fe32345ef82a90db1015625d800100aa2ff402b8c951d16321202bc6df0dba173416586c080ab1304642402b87ba16d400081cb005631146ff88111d3200145bf80eb02b62eda015c3dd00be15b4855400180da000401580551662015c612805d0bce30a202ecc2f071a0fa43708517064e1434282818f00ba30f432985a918763c5459b405d87d2164401986df0db616cc7da84e110162f5482f82a3025e3ca424890811875015e0368055166200040eb8c2106ee015c61485c701ee30b4103863c80af01b402a8b310002075c610805701ee30b202bc055000200ac0eb8c2100da2cc461783dd076a0ddc2d783250636015c016802f16de2f5421b80871876163c403880910022fac7458f19097630f45fa85c5059209347d2820c80af0154000802b03ae30840368b3100a603c40758b6f174e10dc709821906e90156000830500da00ac2db80550002075c59a807510121dec05482b71002202c02b8b590b1e2d240818b4101ba0f241f283eb167a2d1404c805c81bb2d6415b810516ba19241c68b4920be063437086df0a0a1b6c289818f01ba0ddc2c48b3d095e16941c1849516a2200c58385ed072d037615b810516ba2cd4192831b0b8e09345aa80dd04560eec54441058dbe1b7460a41038dba01ac1ec85bf1bc6407c5ae40dd966a0c9418d86dd049a2d541158a9d0d1e2a52054c1b51d22089c1158b4106be2d5202bc6df0db6015a03ac02b0ad601540368075167a00ac2db83c90baa16345a88099168a0fac5a4407580aa040c0154055805601543bd880900ea0f74410407580aa1dec404876520be00ac00080a900ea0e4c06e8cb109e20fbc26a40a9815201d6082815500e9041636f86db054a16a43428491020a04be2c883e91ec9041664280dd87e22082054c0750b1a15ac1e483f10132331203ac5b70ba901762d583250626141428990c30fc212cc110819a80ab0174015800103ae01541f883e907ba314479584f080ab00ac0008055015201d441040a98066037202ac05d0056015409788111d3213b403ac05d0002075c0158055020a03c44048f2b1d7202a41138c91176e2dfc04d81491d562ff403a835f1ea631ea0a4cc910dc21b741e18c94825f055422b41058b6e01742ef8c4481bb164436f86db054a16a43428491073a411422b4055805600040eb837700aa037408285c709aa316a082c0dd189242ac62f90cd0b561b7c36d82a50d0a12b45ec844b18a103761bb88091002037462d85c70b8a31246318e8b18a10376054822716862eac08280dd189904164088e99101216dc082800516ed041640085ab216e026c6288c491e323d4c03a8bf881bb03cc5bb809b089a312403c80dc80ab01747958055020a03dc65d4105805615ac01580010b6e01748278eb900aa0ddc2e281050152089c0978eab01e20adc36e88091002378c25d868f02920bec0d082f314d6096456d41498002075c0d38fa502922d820d3cb6902931b64322412f81ee32f2082c3770b8e03dc64c4057854a420a02ac05d1e5600ac75c83770152089c2db8055101203c402b85c70b8a04145de8cad17063aac04d907b17fd04161bb802b0b6e3ae402e8f2b00aa20244088e9901e2015c2e28801000201b40828eb91992432c5e28eab0136426460141058b6e3c642258e8b181e05245f94057900216ac5e78b95216e026c6638ca91ea63c6403a8c0a80ab15ac015c00103ae01b40c78c55169a30c4082802b00aa069c1c5805306ee16bc2e385c5194233543f98c0503661dac3fe8bc9025e015a0d9c7b70365015e02e86e10dba015c66a85c1036e089c31885c719423d0c0d9ce8b1981015e37086df0dba171481f8631056e015a0d3c001191200ac082806d169a0be40198c3100ba1b7c36d90830bea334a02bc2270365015602a802b000201b45a68c3100ba075c62a8cd11e561dac74c80570472322202bcc3100ba31546688f2b0ed603c45c687b70b7a16ac85b8cc119423c6402b8c0480ab00040368b4d03ae015462a419b85462c72097c075005a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe347c18f471f7201541b381830296337476681c11b7a0aec42d80af114d01561c6801f004a036471e822910dd01061c6806507ca3e0c7a3804103ae38f4114886f06ce2562020c38d00ca0f9402e8fb919420e2c42981a7036e05d409b814b02a223bc76684e9057623ac0ea906d11b500fe1c6806507ca05d402e8fb9007e3d1c00b81a703a63e0c0128041036207ec1018055019506c61c683e51f7211443ae9065071a052c0a88ecd1d020a4c8474041871a05d41e481a71b7a0e340e98f8301ce38f40a581511d9a0104740405d82ae05d201fc1b1007e167c0cb8065036e05d41c682d700ba1d743af86950f5e081c1cf81e108220e3403283e5002e00941068ff3083a36f413880ca841b18e40d3420787ca125c16f8e810576051c766405d871a01941f281a702ea01740a88e808403054473b41b782ea055c0d3806502ea06dc0dc41d580ca0e341c5892d124a13ac036891c83730e2c0dc83cd07b23ec20dcc38d07163ee41f28faa836f0e341c58379036e06e40e2cf8307ca3dba0dcc38d03b2074c0dc83e51e1a3d1c0a581511d9a3a0415d805d05261e2a0dcc38d07163c047e88f350296054476181c51ced06de1c583cd07b23dd40e9814b1e763b1c0a885c3098239ac73d41a780ca0e340d383cd07ca0f7c7f341a780ca0e341c581a71fa20fac7e641a787b20f4c7eb4065871606dc03281a6835714dc0afc5550ad1019610081b903ae39340ea8f5b036e05d40328f990c6e116c80440658b860e2c7ed8577002e057c3b4869500ca07ec0d581af03b60a2c7b38fc280cb170c0af87670efe08a403282611e3e0de40ed8fc283ab0e2c7ed81750afe007c0ea81d3039e3f0c7cc8f1f06f206ac228875b0eba1dfc34a8261044e422415b815105b60a4c741420183ae06e40db81750afe007c1c585b5079e38c47ee858d04023c14103820d1e7207540e98faf1ee60844109822721120adc1bc89750ba908461c581b7079e05d42da81d71c6206e47ee858d04023c14103820d1e7207547d7875b0eb20842109c77f05cd08360ba838b041a3dcc0af87651f361f9401d821182a239e2106c38b0c6e09c41358fdf0462228a103c1b7079e0e2c0ba81d71c6206e47ee82011e0a080c7b9863708b63f7a100c58d0b6a07640e78f7306fa3ce20dcc017004a06e421d80cb0c7218cc0fd821903ae06dc0ba838b040216d41e78e311ee63c147ef822d0b261754404880d0ef61dfc75c82611e720de40ea8fae84033f6c7cc90091e3e3934228822d00ca1d6c7ad877f03aa09841bc8fc2837306e431c8dc71f32075c0738e4c83af007c45641b9836e0e341c583cf080e06e431c8f72837306dc1e7801f0716009407380db1c6106de0ba838d036e3d140ea8fb703a63e040e78f0b1fda0de41cd81b8836f0e340ba81b702ae3eda0dbc38d036e3c2c0ba8fed029605447658e7f038b3a5481587588373054473f41b7871a0e2c7e781751fda16dc2c881db1f6e052c76581b59d523a520d9c3cf1ee506ae78f8203200d069e0d38fd5079e3ff20d3c3d507963f6a0bac38b071a05d40ccd0ed07b60fc41f38fd0831b19b40c64175871606640ba819b879a0f6469b4175871a0e2c0ba4199871a0e2c879418d87160e44146417b84fe248c27389188157156405541759a62056e1f28d40826f0e3c1c8813682ab09d4720414984d618f209bc5670aca146a097c2e321bd045e1378f5882270d048ae40ab871a0e4405541038162347a06ec38d071602a604a83fe8133155c52240899f42131475840758b661382036c48519663f8a02ec2930076067c00485991fa228bc7f9404186f23fb4149803b02020174020817b1b7a1d7c100819880bb040401d908f047a045c7e88ff70922015e0238eb6808301040fd82031d2e015621d8ff280830104149803b169e1d6c3ae881720ca1a54089805502ce3d2c6f88ff5082210dc21d8fd11fe6167c2fb4055856e0b6a01cc4b1202a12ca019c599076100be29b8e28805b172c3fd402b95e21c1457740078cea1b3a002c4db0d750006000800507923c9c002802b00da2d042e98ca0800b00bc0158001039600b465081cd000a01b436f86db0072001c5c8856b1016204482f8e99025e01542488bff0d0a0514655849b17c5001e017802b005a00040e58c4901e22e0c02580eb177a00146508591006606bc71f8e130516059c0b9841117c6206c3d687b120ca1cbc089800709d900e6017802b005a00040e58c4901e22e0c02580eb177a00146508591006606947098411205a15aa017c005005a00040e5818f00fe00bc2d481a5035600e202ac05b09d900e601c8c5501e203ac5c68deb179100e6019803901e203ac02a8b971bd62f4202ac0330ad6202c82f823f166e10445c48e13178900e662f856b18a23de44054005800a00b401580010396063c63d8c4500fe00bc0d281ab071a0c8428980f101d62dfc5db8e3f013605cc01490c70219001601c802d005600040e5850d0642144c0c785ab06ee00bc0df81c3038a17346508c49193213642b588111d3200140758b83177a10dc759809b1f4a04347084039800201b401c85cf06ee11942e7807f02e900e6016802b0002072c07b8c48805f1b8436f838d227500b60158001039a072c03686e10dbe063c5a0838d0b9e0ddc2c485a916b22cf428285131692) (ReplayFast.packedGroup 6 0x1ce44258577866e1eca25cc195031e422a199c3330971009e01388928adf22dc390456d8c6618e41274027a1e2009a28cd0ff0ad1143634f86cc89db088c31c821a866702bc6fe4191912613b424d802705fa026444c819117ba2284367865b10ce21b419988828a0b12040bd44f38c6218ea276c8990e0e2272241c3050d7d07fe2a08ee8803b1afc18286bf05f213cc4788015004613b406386bf0a0a054c0a6801d05ae16040c88587031e22ec46e88d509062194197825f06b21dcc13c8b7116ee36046c68d6f16ea35ec3a6879d0582044438c890f0e72369c48d81ff0a761ffc35e84851b4a24ac2aa843d096113b635f818502a613cc2768b2108b513b62bc80150b0e008c33f83530a8a13b40c0450585da1afa103c46f040d116e22d892a89f3155452240d98a8a0362279c89306021afa071c92b01c624ca278c479180d038e3828934803b005400e802302c2031c0714027860a061c013889909e2095c35f44f190ee13c40c2884a89e321c4383889d0aae0e5c88684f106b20d6c45f44f18672155c1cb84f10e721e741bd82d910e913c60968a451105009e0c2802689db1e1406544b990a202cc42f4027860a21c40c3887709c612e401384e11105009e4258015004e02c4390852f080a11ac3a887c1084a17ac1478887026204446b844e3802a008c06386151a5d138629b8a4508f6182487544d59be6176c78544b985ae21c429b8191031e212c25c830b082a1bbc443865b030e21dc16c8875096e222c240817b09ce2eec43e44b9830e0b5c43b82d910ea06440ca82cd029639ca25bc13f097112b6336902489570a4c38f44a185261e2c3ac449b8aae443224ac30b0599120e43280af1175116e478870b1265116634e869705960a3a22bc5f908ae424c27f850b20c20c3c2f4445786160c5c83085030bd11156193808488a71abc1cf40f585b2376a074c0e9227e03d468380f11ac9114605980b112b5112e12882fb0495110e0cd8d30887f006400780c8838f09f40e3443b82564522214c27d05c60aba02ac0550f6510767348e570982399220dc1f50bfd105e12e8126880f1a743178cfe80df101423587370f821c8c07c842108be020c1c9806e87871e3c16f43c18d5e1aa415143b181be357a105c0af04161ffa0e8c4e50902158c0e884a0873f156437d439d869a1bba0bdc52b022205ea1cdc093011a00a2024c6ef09fe141c37f903d0611005e04d8049002d0e662e290610bc20a921cbc6a115550e4603c9066871f17842e382a2871b1054147830d061608dc37e862705950a9e35080b6842b012c10a82a722250e2e0268c130766169c37942498bc6027c2074017802e09221bec0170cc50dde00b902e86eb005c818436d802e1c4a1afc01717ed0c9e00b86aa8613005c39f42fb802e0c2217bc01721dd0b9e00b8b7c85c3005c5d242dd802e1a92094c01702510b6e00b879e8597005c33c42c9802e44ca163c0170cd10afe00b8de8857b005c37842b9802e10a2152c0170e210a8e00b85888053005c01442a1a0e615ec20742978ab21a7c37d428d80e6397213fc049217d041602383ac800b143436e8513020a001213dc6df0a0a1b6c289867f0d02169c258405f80be0f6c7784259a0521e72126c5710d6d08fe00b8221043a026c851423d863a0c3c1554239847208f46e184171b6508f620d841d1fa908e67ff8dc908323f7211ac2f903cd08c62ab86fa84570db4849420386d2080a114c2751c35084e1b486fc829f053c26f4211868e4242106ce6d0dfd081e2a5856284070d1c1c041b7868206da100d14f1bdd076e2b181d78f821fe20eac3b708b9039e1b780e68373035478e41b785ee0e020d8c60921e9069e1a8860b0dd906361a88f2282f737bc3ec84a082eb14f409bc60b2201039e315825081bb0da412940d986a60602055c541157d02261a682ae80db131476e40658a7a12c202ec1570d9d005e06e801680ab3c743e3874a802f005c44040418a6e3c2201fc6850d9d00960448f80803f155426d4017802e061c01f4017807e019400b83d9079a05d41c58391004a007c0bd8183008213a4431815120fe24244b180b11b690106032801f002e0f641e681750716248c260814b1d8d007e00f84bb02ea052c0a881d4803f00fc032801707b20f340d381b702ea0f242bf8577071a007c2c2838b00820c0c83681b90d9e052c763847f1aba1a14145834105c245743c490890ef613cc79d404182ea0e341c5814b02a201b201fc017036e05d41c68391007e010402a88eb0296136a02ac3b7002d01062aa83b711d500fe0db8065008223ba00bc1b700ca05d41c6838b002e3f4401f81dd03b2074c0dc8f011e6a0e6c73b81471d863a5415d871a807f06dc0d3838b071a214c00b8c7b007e01740db8065007e010627484eb11d6239c02088f4807f005c1c6838b007e3c040ba8065036e3f4417f81b90736080201fc38b071a005c0ba8065034e214c7e88c7b072200940ed81cf03723cd42db803f1b5e015409b814b02a2060c7618e7712c639ac83f84bb02f501560db81a707160e34429801718f623d402a805d826e23ba02ac1b700ca13a427588eb11ce0106055818d11fa1c1447c403f87160e3400b8f6f01ce075c7174017871a01941f2803f1e1a017403283e5036e05d42bb8017039e076402081af10f6)) (q (ReplayFast.packedGroup 6 0x2d42518b168ba3000c2ff45b385fa001a251c5d10ea10e3e1c782530616226c20a8888871f247c49b828f085a180c2fc83858d461a6407141f18c46115a081c0a907060e2408884a28153040c054889083df07c40f78ce0815302a442641db87424172054c1db0cf202a41c287090cd10e160ed867901520e140c1870911ca13ac46f4385815219d42d9889b070a19e42d9889b0362114c043904c870b0eec16440a9913e076c2d98679113602a433183530a8a05842ac90f5070a0eec2fc82c71642049c245876109ba092433d4385a1ea15642fc860316420e641cf85c7071e41cc32790d881530d4c3c280a9010e040c1c1838508fe15847e640a98362021c054467b828a036233cc5b3112a446444d467583061c24479466d8c460b9a334c183082102ee23c80ba8cc722342728888882323a427288e483b710442bc870503b517d61c183890a3e127a0edc4110af2153442685f50cc6060c47488f711e606c422988e302a611d40ed46638af21c24208445385921a8c36644118822225220fc62708a5104642685f50822107c2ff888d0cbf037443c4653924e037447b45ff91361c2c2bc445d870a0e1c2a5845c883f17d44268411126e040c49781830e1623ea208c41121ea107c3048910883f104420f81b1120d107e1a98415164243d420f8785010d107e33085a107060e1414b838f1f9d1046208810307060e241c390f522322c8416485eb0bfe196c329849d0fae1f0420f8469124217dc49746539226247c2fbc627052d17d642685790bee22142fb85490bea11d429081db024a021c1c18389070e158c6418c7f1e35076e2908383070e076c06c464b88d610822ffc1030bfe245c293890c8bff147c29089048bef06c42fac579113616ce0c1870b10f115e6081889087170e0c1c483870a3e16ca043c3530a8a0e2c06c8051010e0ecc2d1857881130b9404441db814e076c2104103830e040c43c45d387120e142e945af87060e241c3815d016216ba2f7c2c1102517b689e90668bbf155479245d78cc20b7229cc04d1d6d040e44a8539020614d423d8a450a16175c30491450c1e17b427045d78bbe175a081c103110917b687e84408bcf0efc8338571001e0eba2f1c3af0861170e1df8ee10b85178629985690a1219b4147915519be12ca2efc7071135176e1d683ab001e3aba081c1850a722134081887e8ba70e6c3ee410388e6040a2e1c627046116fe2b9840e8b673f2c24f453988fa174c29c8389070e057444d85370082227c36a85c3110a15a430a85090a8e21a42d985bf1111170e2ed85c28bb314dc2b445398b861c1c29c85d90b8622142edc46b0205176629a85d79e12227a29cc5390b861c1c44f45398aae15a429c884c8ba7061442645d18f82109a2e1c18710f1040e1c183870e4214bc08145bf8a563a4c4f945bd8c1218ea2d9c3a1199e054420145af8f2a10822cfc40b0251166e13881a503d1022613e80888b33099c16e863c89130d0c0aa439b870e0e2439e40bb874214ec09288271c06122405d839b08050ab657584eb1605070615681c08b2728b43848a248b232abc582865d161d138e05981eb04b61cc414e44838a5e208a22dc4c3097e3af222ccebd1d8212fc75f419f8532067a1c6c6491e21067e32f819e8007000c1c641958006065222ac00308b1005e00180168783000c22a439b80060e6a1c7c003071d0e6600183c086fb000c1cc423f800608fa016c00300590dde00184e286eb000c1be436d80060dda1afc00306e90c9e001836c8613000c1af42f780060c9a173c00306110b8600182f685bb000c17342db80060b82165c00305b904a600181288593000c16d42c780060b2a15ec00305910ae600182c6854b000c3fd42a380060af20c8c0030571049e00182a481c7000c1514029800600a2063c0671ea9008e202833c803b13c42888cce802b155483c40038906031c0c38015003a0d0c87b85eb0006049c01180e2818f005400e80c708b6064447844838906005613a8015113200542c8819110ed1646447870b10ed163e0d28bb88b131ecc3ff8a568b0f190c2f08644808b079c02281e08b0b0a0c88145818ad2054c6ee442d8cda1b1204fc09f085a09022bfc267207515e61a9910888b31a1c17886a10c46189c1be86c8871b1164336838c85370cb414d417d82fa375a121c46f048513c629d84f083370f6c0cd437f84e60dfa0afc53302bd12de17884b6895b14f425644318a663a6a124c4310491141e1fc8d8482e30cec0b844e38db622e214dc359053512e61b78b10858b0cb4162437f86a2329a19ec54f191d0a7619e8bc684470d8c33d41f985e207e20cac55907821bfa0c9c2850cb1063e092809c82ef0a0c09c8e22818f0d4406341278326065436e83690651032e16c82790539031e30590f6804f11bc0934015802a008e1a88193031e182c11190f509c5005600a8023004e031c06581770f090cce0a984b08487096c25c4027804e0ccc0c483530f0a090a199cd5d04871b6c00e83330af20d1c1bf903d0a0e440431c826d1eee090a2bcc333004e062406c81531ce512e606a91048667054400e81570106095c01384b901b20ccc2bc80ff0afe242c23b809511fd15fe23a8473012a240a2bcc333004e1cd439c857f0af2234c45287ff10b115fe485885f115e14948a145798e6a) (ReplayFast.packedGroup 6 0x166630581a70c2219842cc44fd84d606fc18281e08847044c2118615036213f44f287091426115c50b44238846062222bc62b08ae443427f878d0d3a1a5c14882c71c4d174e30882e68b3f1d2c278c7c7202d108e08990f50c0617e44f287090846285c3c682e71425108e87a85eb0a8a0634251899f13fe26cc05986750e4a444216dc52109d60e542b181d7084500763c384f1003a44f42cf429185ce33fa116c771065a0d6c0f582912051081605f8028834b1494290897a8227044c50a4115963218ac1b78bbf0dfa1a5c1704113822a044c0d2818704ae128c10284a309362b4c12f868c840b126c182822d1cfa1b3c366867305b60b74321847b0c2e08140fa86c106d643ea116c3051cfa1b3c11686cc8b5f173436044a38b5e19ea0d2c113030e069425181128af306f40458f9087070c147a441a5822a0694569825d1529069608a825702260e0c0d2870713c90e0e18286cf0d9a39f41cb869d019e0b841ba86230c79069656a825d152d033e18286cd019e1b3c73e8f3f1935044e5088a13022a06941c1841104ae1c1450b862b0226190a1c1ca11022a06941a1870504ae0bfc35541a5831204540d289e504be1c2c52f41a5834a05840f6834f0af2174c3838b0b0dba0dbc1c145d38e1615e62e981a5822a16bc33d81150cd2045412b8ad10af22b4c18286cd1cfa0a9c34e8c9b05c20694336863c8cf728a412e8a3c8cd309743858a928bff0cdc0b7438984e60d0c716438387120ca208aca15022a061c08a83830947126c2ff89e4870704544f284a3070617fe3838a1687070264460838313fd128e08a8185128d10861ca8420871f1cdc161438388d61a4a08aca110e16128c4f28a110706060c2378a130e0a04541c78a16822b09a4187826d06ce03343528d9f0226262c5318afd0cd217cc06981151b49044e1368269061e044c181901101ce17fc06d91470022444c61f45ff871e11fa1c1c34304d20e0c2ff464f8cf61a2a2e9c5d315a1128e4f284a316120bfc3578a950c9e060c4c446af868609cc66185fe8947284418187050d5e128c82d46b7905e1b32357c34304e61aae6618a168d530c141388f9c8d4b1a9405980b112ad1a9652880af12f51a8606a846b04ba1a4e05886688d2309ac322435d86ba285a044c0890ead1a363838a6281130224387468b81121faa33dc0890e3919e639087510e6e02c412e82c28cef11f4784445d84e611720bdc34302f519d616189b28a5314a432e86e6853b096c0f5829c8cd3406442e466387fa172c60845d38ba615e232fc25d06b607ac5cd8a328cab11e41d086430c523042329c6811f3d193e1218a608bff1c14586422d860e17340dd86c081f303fc11680f88beb09cc0db45d386de18ac13390410f1a2b4c2e6869705c22efa2e8c4750ac516be12f8a7a8af31c143858ad489fb251c251c9b30486267a22ec60d0e2d10464cf825b13650e6e2a28136871f18ac3c6869d0d2e0af4328438b85ba09421c4c1ed06de18ac133878d2082332c32a85cd05c215fa1c1c36f20f905ee13982ea82db15641858311212644ac0ca41038ab2121429e86db0dd6418433b830b062206548949092816b169c1d540a98a7a0a8c3754089912a05ec44f80890af21c1444d4089811240e40bd816d0eaa0e0c3a787d5016a02a432c88d68153247c05485790a4a040c1c3c65b228d0e0e05485790a4a05741c483870daa153427e416d811240e4054816d1aba241458b88b512e615dc467416d82f602a46f7816d11ae21ac55f854112222c5c30588bc82db02a42bc85250a9a1b546f78089207235740b685610bea16bc32c88cc82db357405485790a4a0e1c1c4854d02ba1b543c987d1224e1fdc1c18563093a196c0d3816d223622c20b6c4750af102260bd838f015215e4292815d07120e1c47d86d50a9a1c143c988f70e9605b4474838b11ca104404485d30d1e23621c5c0a90a7a45140c688e3162e22a2044c0a90af214941c3838902ba1e4c3e8874b07060e2c6f7849d021e232c32d808882db02a42bc8525070e0e240ae87930e960e6c05485790a4a034425688cb021e05b21cdc8e51bde1964465417b8af2152c1c7839b02f61b4c1c784bb01ba194c00184a311c905ee1c7839b0da615e443c889b20720124331817a8737197c054815d0af214941cd87c9070e0e243c987f50e96223423785af0ffe158c22e888510d213a430c8c5910fd109e35089850a120a1472a86870c4e188c1638e2701c50a161428fe8871f15e438480a90e161494213838f0bfe193c32c85d111ad1966332886b0cde0bf416386a30d91193e21385ff0af21c2c384838f09471a7c05485790a4a01244398def0e9e1f548198102884f15e4385889b094615e43848427016905ee444817b10e5109e213887300931b6c55f886b069a19bc28084ff0c0617e402482e7062a196437d8627058d17d62fa8a2b119d17d62bc84e5145623422e8cdef0e9e1f54081865b20a1109e2bc8663111205ee2bc80a91bde04443a787d50be902d62bc80a90712247c49484e5084e22f405a89110a82182455f817b0dd5109e0548389034e25cc0bdc65b02f6235a05ac0a90af214941c18387016a2c5c3a8874f0f821f5421385f50bd6044443588d6894715e4384870b015214941c183870ba224dc29e828f228a06342f58911117a))) (q (q (ReplayFast.packedGroup 6 0x25e218dc0b31bb10afe18d84d8814b0afc05241d18a9207420d1c275034505f62bd817c81270dac04944f784d615e21c1c2710705032602a80c8850b1a6c14241d18a3e0742105c33b0415128e292856286ef0d4c1bb42b983e20d3425182b90a021bb430182c7073230da1bdc37b052d128e1a682b90ddd0dee2fb862306f506b635381ac884b158c39d840c84df09bc540440d8166096c161426f8e0a2a0a0fbc5210e6a1cdc3df87f9084a13dc2b141df8cca19cc071404f881a07da025c1af009e012c06c41a3812a1c6208bc47f0d5d030e82b8116813f02e40b9910280ab01541a19091013d02f670f80ed1a51027e02a834304de386c0ef809f05fe037c1c08315062e030c251860d106a02f40d1863d06d21c7438c90c909bd128e0a581510116440c25141df813e01540ef8715107e05fa2e4ce2522490bee36084de84a303544db41df80aa1bdc04f83431c360bfc1c08183062e0da438e8ff904a20bec38c871f03bd0bee2e482fb0d4a422238fc5070b8e1bc238ed03f0b8a3cc238dd0610dda14f488f471985fe079a032c48500c91c4e27f8f3c821b0c7408682be8e23122c21e470f8aea407237fcf8f1a8e03ac72346fd8d6a0b4a360c48b0d7116160d0823d206d10e62e58e9e819f122c067431b905e136a132cf2719c60b4a0c9c50109fe180467184da828302e40b981410b09033e3568192813f01541a182650d8201541a1855d0dee0bac04f86150dfa0e0418b860b044210fc35786cd08fe38345eb409f80aa0d0c37b86fd07020c5c36082eb0d9a0d7c3518221013e117421f9089012a3e4204fc0550aba1bdc1a186c10dfa1b34367835f194616a406f86450c7a0e0418b8221013e029c30c804b0d120d5c18d831905d6037423f87e1017a10e40d18f85019e12142588fe3021e05442a386ff12ee157c89146ff8da21bfc38087050df2211439c816b12991c0606a89ba8dff0664684819b1a0919ee33d86ce8dfb0c0c02a46f784e6015233dc3fd0cf61002362c6cd0d8a1b3a33dc0472281145628a867a8de7398c70684de829f0eec366814f07fd1bc632185870c611b5e4dd870513711b464fd870513f100fe73e803e8d8b16a41c246c1830601522d2c3850d99086e11085a5043519ee2898f570651029601480b9014906b61c290570359156e0538af4884707c41cc80e30c4e0e7a02ac0550c1643d4381405580aa080610089e8843b0b8421142018e16287a02ac55d0d820152083c52509d6080202ac055043a041c02a89ec84a3181c2b9857104e2163c2ad41078aba1a7c12880550aba11bc0c485f7052e1b14311869f0ab2038c24581070cf51b161298559221a037c35f869f020e215423f86c50d9a391472385a702ae1b261f883e51a6501562ae80550d8324c40c4405580aa1a36385870914450156385855d0d3e0154128c25103110dee1ba868c84a302740a986cc80ab0a5c311861904a60d5c34f85f70d66156488680550cca038c33986c480ab28144e489b904a20cb42a580d500aa2532128c4751392276c128832d05b2152c20280d504ba0dec3e18460825b1f2c09646bf81aa26b235ec55922191ade306863c8d5f09c432246ab86922ed2352c43f044101f624284d900fa3c92346c69f0d8911a62a5840508d2117a345c9e3137a37bc49f467b89ba136409e8d1a843f430c10f4675a0e636ac0ac466d957a25946f78aa08cd31a14362450f958e02c44b643a5874a0ffa251c4a3017a00a225bc2f91725091e1a780290172091a219c34f01720afc123c1210301041e34f822f020e046e0a686cc820f1a7c2ac86dd069e058430084dd223a046c245848d017206040908029057e029428780df08660ca412384b7020d06960d28a0a8c2706841389020840b41b479384b682370d3c091811b040918062808f628bc317a407145838c26180407144a3894600a22adc6310c79153624584dc89470afc77f41a3827a068a102c181017302e410242ad8a3e0ab2249c58f05b9120e20785830af61ae2211c2710c79104e0f6826704350d7628f852113f90ab62908af884a324c44dc424993da087638289ea834b19744e341a3827600a20bfca210e0a287a08bc2bf0651032608b8113009a04dc29e850309fe1404139860b047218540d283470db6386c83e831706d2087411081a1034610fc064802102fe050c4c482ff15f609240ac80950559092623a82490ac6153458641178226069c026834702f6198408b883f16ae412a124c7f70e7215dc55642398306013210ac2490ab5084e3198e1c82fb0b9c3138212812706ec1768f50809b044c211809314261e141a685370c121bac23d90270c1e451433084e1229608540be804d20d618ec16e8305012a079435b81588127044c21190270126279412f899e8127128c0898423204e19a406689e506ba285c4ff86d5204e267c4a3874d14261c843a887c10e6e0b5c3a590270d4a094411c86cf1c321b3433586630766306c04985cb080108e629b85690a8e14bc0ae85e11d1217ac375866b075608e423580ff1b62104c1f3879309262b8a128c7210ea21f0429790270d4a14dc23280310906034c4608c3320c20c2c187826b04a1128e0898423204e19a435280cd0936128c46080df1abe01048138537006218e438090608cd30614211441586a21052211c4231421) (ReplayFast.packedGroup 6 0x94c0268327084e000c2e9845701fa2a2c4d582d9132226c421084e50e521e8a07ec06f08ae037c129804d064e109c00185d308de03f41ae89d3132a27440edc4e5084903f606a825d05b210843d08737082e03f405384b90106022487a8d030c72385a037c2010516157403780ad860a143408a878d0c56101c0a484f704d61a5c15e90790d6211fc04a83ff163a07a2037c3050a1a0b14089806f09d2277c18482c500de158408984e5060a1b3c73e86cd0d3a02544f589e30d7e0dd40ed862313c2138c10e899680df044c182806f02261b3477080df13be1afc1db406f860a02542a486cf0cb6037c4f585230d7e11bc2b18e451c9a34243fa87f70ff211e43e3883713c21b9c234806f015a17c441642c5854e037c3858113060a108c274830913f20c1404a86cd0d1209742af870b022615241f9913905b20b1421080d503b612f43ce8bad17622814202873c876f0edc71d442381be0c241f982d901aa38aa210c32d19ad0fce4e6870b13b50c2623889b884ab269c38289a484a717dc129831506160954184906908450d4632e82d189ca14120eac30d05a106be4a787051299035e4e587051391016e0388045200a06bc0079088806b26e45068a05112e27e42408395084210140ea83b70992131c83a849d093e0fcc01a845f0c361874080805b0b2a192406b864e841b0da41a381370c16069c27f871b0419065664f862d032908de1a8860b0e360bda054c23701510a4629d8290895b14cc2c044418c0a1c5a1e0c347214d02ae25d80aa851315ec1e042558d321b020bec57102f9037614580dc8217042c144419f8076067a0c5cba3199e121c33f414f8b4219fa09cc6a3029d02260a980d8807b04942564009807a062c0448008823b0c2c75340e782720472054c62b06de1e140ff80a901ce0c3c333844104a90e6629285211285039e073830f0731058e3848af8821304c40b181088e87049429f8e5f096219c4897472f9dae40042608fea8d931b244c341f585fa048c27b826b069607d48868deb18951b260c18acc863b28ec2728a3c83eb039c3c6831d061e07d44b582e68cdf0d0417a90a689730c6c84d899a87a30f4424e438b84d60e2a251c4770335110e4a7911b134d110611d84b883371cbc25141998a7645448ac8441090e0af20add123088606640cd815a8af30f5c7f640bda13a02f47c644118a0243720dec5af0d99023e76a84c51fc902060de808f01010bee17d84da8417277438289da81bb0324055866f036e044c0c1899f128e104410585eb10d6284a055c66f015606dc02a80dd0e86060c36487050af11b264a78a23134e096c364474380aa060c32c873e81bb015406e82b9030615e461389a28e83096c4114731857e068a055c66f036e1d0402a873100aa03740c180ab0af21c144d38243129d1d0602a81830e7f268c121894a8e63266c0c182431285010e1a080428cdf013433782970cb2092215fce63057d19be4f4870904020ae451046178a46147c50641b7935226dc30b81b70cde1b8c36b466f937219bc8a341b78c2e26dc1b48275036d185e30b84718e1626b214bc2fd0bee20ac14b862303bd0b6e23882da8c2f26dc4d689b90e1201244dd455b8ab629fa179c2e3027e1ad416985cf09bd09be30b826e80870bcc021472f8f961ffa395c57d1bc913c627887f48513195c144404583c2011483b47298f9a081a393c4e509d22af2364c5f3041518be12d820a8c2f1c243858a9e8ab71c2454e454f94d21ffc4c6420b83d6082a27ac7f5076e421a198c7f70e72156c198449581a64412225ce370b4218f20a1c4630895004e009800f02850d561aa832888c7118c364859c88c70f7c1f583ed1a6d11866a390b107b234f2225cd351a89111602883ae883f306c8a0441b90860892199c1531ee20cca20cc5a1222a185a205c5c501c50ea618b831d05da0b321ccc78d0c560bdc2e6824e864f150430486eb0cc21e14185860f03e20b9c65b80e2847b08f48394283861a125208ec283023a402a184c5f90c060b1c1c286c0815307c41e080a88523111422383a9081600a2116c739228605a427a822c846f0dbc3078291064e0c3411b83090836038a11bc661046d0a462bd862f0521012e1a9854521f2012a140c315063a0a0422542f783e21e3488684ff024d01ee3cc807a8547101436a852f02ba044424084670e7a1d2c3e888450f92345c37c846108c6106425f849e820707c40818423032a0e643338dec815307c405482a30c060bdc16342b9883e0ae2081c48502050bde17b8f1688cf153c88744218a4e1014233842083ab153c202846703a91c9629984b2843308640f1472388fa191238fc2c720c109661ad82d904f209643c8471d8a5e0cc2313c3af0022003c150459d9fae3ff41f38d468887448c0cc8442847b171c793824e841f083c11e419f8b3a067a1e0c5710c4e0f0237dc7051409174e0f8818d034e18442e984ff0df51b1e1a18c5285cb19bc43582e50c0617e416586c68e33182c35746fb8cc21bec31380e2885b0a3c21686030bf20b2a38ac61f136d040e29e912d02051bde29e8e4916d51bb65e68b128d83122c7f4462984d618a465c46a594d61c1453446738c52190a124c68d0491109623a854b084919960ae875322350cee0ae911b06761d4a2bcc94d0486269226cc9812072)) (q (ReplayFast.packedGroup 6 0xc3487280710e0a11bc064847f010a2692064c269061e0c0c136904b1bee1a6416e8dd102920254837907703d10216057826d1b3e1b5419b89db140a09e41b08b6b03fa1992038c05b134e1ffc3a887c114462f34503406382fe0c0c36786cd1cfa19c41b682dd0ca100ae02d8071035e00740158981066e1c142c48237060612ec02d812d010900ae02d81af0e0a0074136852500560c0c29284bb00c602143ff89a4810b1ce43fb830913f100ae25d801d00b6153c39c87f706121954015407180b601c482c8981003a016c0428549097611bc06484e9134e0c0c3ff87510f8203ec096d04b1bee39f416e88c9033a16ba07dcae1179a2bca064c19b0ac629b40968a58810b016c35287ff0ea21f043768b0080e3016c82c8071060612ec02d8063010a13a44fd408580b611bc2a4819b134d01c6292801d04da016c14586a522361ce43fb8309005611e41d084410ce6062c0cc87d305fe30fa031c47902f9007602d801d00c60324038855b04de24c420a81a70cb602143848a9105a22582042c95d05a229e2038c0630192016c042870906a6069c305818d0c2a196c87a851d0a7a253c12e82d100e22be2042c0630192152400e805b06a6069c305818d0c2a196c87a851d0a7a021407d84e505a2259c27885d081f725a4561859f0aed02164b782d1159d018e00e805b010a018c2c9826f02e21c2488b82ad12c244640d890f515222a342f580b301f601340fbc30508a503ee23a84e503ee1c0407d42ad80c605c4384805b222e00742c9852522361ce43ce831d14ea09bc04282ad085a07e45468a91009a11d407e431d85b2108207ec54901f90ab60b8870900b60074031826f010a07fc8a2865b152203d4168833514e905c600e89ad00c7016c031817104671c244d34171803a018c4cb416794760c742758139146d018e0b8808500b6059c3848353223206c41568a07141e0d6c0f5825b01aa103421287330e6e139427587770f8e1e8411984690f220b64031416782e2007402d83530362059c4aa89e082cf059c82c4353803a0d4602d824883a30744026407188ea02c406a8070866b07e40264171803a1c0a042c01d00df01bc38489e880df016c510401d80b6157400e806f010a05c402a81750736069c064865b066a0b160bd82c4866b257c1688a8e82e301bc0b8834705160c0c13a822905ef1b3c36683071936322c41787d302b105c64db808580de0d1c00e805b0aba08a4042805502ea0e6c0d3865b02e20b1638c828908fd05c6064854912f20154162847505be15dc4a5408580de00740c180cd068e09d402d82ff07020d5c17b903909b202144a1893912aa253a042c08502e21d2c3e3899b202e269a17bc0cd129614944d1817184b607ac0578d9916ea05c216fc7390fee43142b142c592fe0b4457b40858aee1ffc042406f80b61b5c0c1801d1302016c0378055068603241148237051206bc16f870513f20b1450242df940e27ec162c5770f960c22144d04b228e1d8c0d1406f803a09d41b9805b00de05fc162830105110b1603781eb04b60cd4066898100b606bc25c820b02ba446c5ba8f60851326040bf825b019a0adc0fc8113035e12e488d8d991b461ce416f87f70d2a0c24407856a80df016c12a4027804e1cec103401d83060a246ae805b003a044c06486d700b606bc19b852503f2016c16286d50e0a0d8c10589a504f201ba162c3370a4a05740fc805b134e110c1058a2303d61d2c3698d56803b357402d86d70512357402d801d035e357402d82c50e0a28341c382d0858b288c1a88a0e803b357402d81af0512357402d8525003a0d0c139848908ba183418b8221014e17fc39c87f706121b4200ecd5d05ee1c144d285490c5e17ac00e82c513f10bde02d82f7134d0c26274820685ef152431785eb003a27ec162c4e909450a266ae823780b605fa109c2f1041b0b2c366417d8742198c366415584ea18f2093c53f103103f6272819a80e340642ff406f83d6199202dc06f06d2016c1a3815500de060c4a5817d00e226dc35e8a1280e30a2c037805b01fa049c038417d851601bc02d80fd024e060c6ae873f02fa084449d417d89720e642ff87390fee12ec10390c513461bdc501412780aa083436340fd80b601bc054c347045102166f78a4e80e3090c4d1405b80b601bc2a5846f010a252c14580710d8e268c0cd8243136e1e34315910d0d7a09b4225850909fe431425784b3163a23b2038c2ff00dd016e153828b0aba02b4037817d05160c0c363827500b601c431e86230d9a1b3c2d482e6810b060c037c06f010a27a2037c08500de094c22b85d300060c9c4d6804d21ce278c4f081db132d021607e8085009a1af44db8085009a1af406f80fd00de0a2c12e80d508de157408181890ab207c459090f5223e0ddc109839e810b03f4037855d01520a2404289b709520bda042c06f01521574113825d01aa037c2378189051207c42a2835321ea049c04282138c6a084a054c0fd058a276423784bb01fa01bc1458237036207fc30a89b70f1a305c32686831346252c054825f092908de16c835901fa01bc14582371406268c290825f01661d343b9894b0f3a43d43df8c32846f08dc4db42c580de157416281b103110b1607e89d904ba03f403782d908421e743d08a030e721cdc390840d129624c44d140fd80de) (ReplayFast.packedGroup 6 0x4640448517018502ee011823900c61a64351809f064208740b980c5017e05e4011823900c61a8c0b08631219e15cc7c280bb183e1b0c04a815881770ecc826803e81570d3c280848d08661452013c161004608e41a7806312620214043802709be44743008509077602240c080bf0282027c05c810d0de60a1c17080ab0bd21aa407140ab804608e403184df077618c42b9866916be0fdc046c30502b1022609081190149021e00d822f077a02343538371035a0c141ff85a70d9d0216011823900c6156434f822f004e0534286402789ba4474300848d004d01ee0d28a1e80ab000c54c40238006008c005c18500150126135830520a20c1c73e81bc804706140c180030046012402a805b0e0e02b450e4071965220ec3e08bcc80df098c0dd86a905b9012600180491435012e0018a1a8093016c0118049009613f4164404980b6166401140378bf2084a011c185004600ac01ac003138900ae001800a804706140018063006a012419c86d3188626d412e8023024a1c1c50e845513ae09e401b89a103d601bc50080bb13ea0354015879b063901be0f586d30a5a17cc0598c97053a1dbc32d877509f601ec25a4037800611544eb82d904ba0d3c0c781271402029c210838f0f41008e00189b5006a018c02486d30e0e287401180df01aa0a9c4eb800305b2268412c83051759008e024803500c6000c4da80030e0e2874504865d04ba01bc3ce80230f02280404e810f019600da037c003063a00de15389d68047000c3838a1d0cba09743cd879d0f421f1c41b87370a5201bc4eb829b01aa0b0c5f78023006d01be34389850c32151c0dc4063830a016e0018a1880ab000c4f34049830a000c4da81850006286c01a8003126206c44d08a0121ea02cc2f591110eea1e6450c91191412149c5e5404383d6088a01ac183000606144f34027848e0044052401d869e02e481d400781aa26e2001c003000e007460e80d10086009c3848a21140e283c4b98a670cb211d44d38063129d009e0218007003a307406889e913c2278c4b98a670cb211d44cb8063127d00760018043003a272c38489bc800f010c1248003803a001c001910d0d7a115c27f89c7031a30741a680d11346280c83090c5016617ac042400380aa007400381b704ba000c0248c1d0572034406e8a0306ba43142a484750ac60b7c3fb87210ee2252c49890f5134617ac1978b9e800700740038043138e174c001832704a6264c4e1805b1382076c026400780aa1c2c021801d1392080414b82fd009a009c08a846f000e07d44a6402780aa1c2c00e89c90086080414b85b32272185c0268549004e281423a85630ff21eec3fb81c90f7e1fd43ed87c7036e109401a84b71349009e02a870b003a06dc12e80431392080414b85b32272185c237806f129a0d2c0918543004d01be02a801d00861c2c4e48201052e01342a485b32272185c17e80070ac618341984055803a010c4de8055009227a202ac0430402015408a899713d601bc4f085f301661af4026801d137a02142d9913080df010c02a86bd009a08043c686970d12101c4f58523003a26f415e863f0b6611e44f189df0e4e120427a830880ab11bc021801d137a037410085b313c613942a489eb0a46015403789e10ac616cc4f186d30fea037c35f84051782119a037c043003a26f4091834b01ba08042d989e309ca06dc4f585231856150c5a980278302029c013406381fa013202dc5210a3e2a9a02ac0430e05001e2a489a50336001c89c404380c6010c17a8c1900c6357402180d1003a19bc17a818301ba152405590c5140611d44a5819b00de268a021c05b00c63574021855d00aa00744c9805b00c600746ae89c10086272c1a3826912aa06da037c1a106fd015602a82c480c7010c1b9801d00c60d0433780dd036e0bd40bf85b30d9201bc2fa817b04e60c5418b820b030606bc0388087096e1b42043c54908ee13a418487f50fee1fe442087db0e72072439b885d02d6288c506810f0aa21a3c24082af01f2131c32d83d080e3029c05882210c1a1bec503406f8086060c12a8043003a018c33781af06e602ac0bf85b30d9203743ff87390fee0c2403782890da101be03183410451018e021801d01ad010e0c1804300c60da4244801d132600742ae8063015a06dc121893c80c7010c02dc01d138d00ae3e38d5709f60cf200ec0630056007402d806f0b3201c4064846f046643d42f58b210cb606c488c8087059228e451d81670112029c04240d992a228e2038c05b003a00ac031806f0192166487a85eb1642198432d81b12232021c164854502c21b6c2ae846f0a96036407d8709140e283c04482db221601c44fd40fb8056018c03780c9003a16640d8846f1642196c88c82c913c602246808deb0c510366590865b0362446405380b30112058c5614071827201c2044c0d90112043c22981d08193018c381406f80c601ba042c52116b6075c1034071891e0852031c01d042200ae02d8249046e0c0400e826d00560a2c031904b228e025432686850b5207a2031c01d04da08dc0158269068a0c0402d828b007e1b3c2d0864508ca018c0d7805b0a96041c368406380b6283c3828a0c8057016c124818300b61a340158351003a0d0c02d826902fd00ae1a8802b00b606bc02d801d0226018c4c080cd06ce0a2c2ae823704d2)))) (q (q (q (ReplayFast.packedGroup 6 0xc3477d815d0cc243d402a8645051e15a42a380410356409c0388e9d060a1b345ab810f029605ec0c8c9af02d327bc4fd89551331043e30c82cd03a605ec0ac89410176043c0b4874b0f8e26bc0dc89ee8303033407440558c6643d43718055007a11ec813847d006202ec14781810cd60eac0ae886b0c6e06447938d1b0a0e003c88981e28323056c63e8305060d01560c0866b02ba18cc87a828f0c6e410c0c8847b204e11f401883ab0176065c5a98054832f07e474e40bb83662f8202ac055038a0692021c0bf0176031406a8042832318dc31990f5208606220c0c6330dc63bec0bec03d02eb0bc4367415d8cd6175a08bc0991282045c4fc89ef0d4226ba085c10b06a9045e4a08117093626ba08bc19113be43c44df825d072e273c16c84210f3a1ce46f7815d13e242b44cc41119a2a05f207ec3af11560eb204eceb70b4e0a942528409075d01561da81a5079a0f647ba401d803a0d0c02a8269024d01561a1909100a9007602d8389091202141818227068609cc70d801d02220274366850109fe14ec07e82bf06be068c08b401d8056007408341118056046c01a834304e6386c01e833f1bde05d4088865d0e9e17ac3c1805b0606328c0cb829f04f203ea04ec03d06060d8c3668df7013a03f61398303007a414473e865b16ae055435b85eb1bc203f204ec689063209cc242838506be0274053885d0e96055442086192256151c37c41759bde20f4294413780f23a82065c18300c500f6025803d1aba050a059c0d5024d00f601580b3030600f2059c04b005606241a382ff04ea0f041018381062e02cc0ba860b0442069c21f80cb0e36394c844863103461902065c13709fe1404305827505fe080c1e082c50d5e1cc423f40b3831209d417f80cd01660bdc06f80cb1abe035402a417f81ba096c09340cb80aa096c06540d7813a092a059c31b0166035a0aec15d065a02bc116417d880a192a0bdc17b02fe05f40c08d3e819315d412640b3816602bc064416183f605820d9c1fb063602bc4b840a588fa0ff43668e7d1229009e239831b014a009a0d8c1af0bc5036618d80d9015e259a0d7c43100a245220cec19d1cee3a041f28e7e833b067474183cd1cf506761ec819c835b371c6d983cf1b7506967cc81b31f0106761e78e78833714ac56e4139892e04e20ccc0471e99063e31083ad008e05620c5c18b1f5a3ebc1f58fb08317062c7df83e11f85062e1f283df1f8106060bf83d51a9505fe0bd817d07d60f4c6a0417d87de0fb42bc417b88c242c41f883db1fcd05e622d8fbc82e70c2c3de4171864607ba0b5c5370739059e26784830a35058e852821e82c31144057898281270c8400082aa80df01bc34d80928287018c0c441418b46191209dc35f0a9a0b8209cc3e520a61e92001c0030b21017e001805e825b000c3d44127800626d2092c00309dd048e001870c8243000c572411b8006282208cc00315d104560018a10821b000c4fa41078006252207ec003140103ee00189d681f3000c55440dd8006268206bc00314a5032e0018a648193000c4be40c580062bb2061c00315bd03060018aa4817f000c54340bb8006291a05cc707131d02ae3038fa6814b0eb486b804719e5027e36f86e101c502761858f86811b09c43098277206d002e001800b003901c630481ff0e2614e437a40638006061404689e6807b0614031801d004608e40528c1f007a000c32d809d147e2b640388ac4813b0dec04e408d804608e40318185011a027a052c08d030a018c00e80230472000c04f8a3f15462b2456c8ac50cba01c204fc081013b000c7a78084811b008c11c81f700c5022621b90d6810f050c23180870b3a0f8c7ed408787de441a042c0031439009e6d88dc307ca371200ec183004608e4031834f004e021c00e835f0afe13dc6f5401d810e07b401380230472018c1a7808504ce02240a6813b0172007410d85fd0b4902261338023047202140f6834f0c020f1c6f5801d043606042fe81530b49021e06f8026810b04f403c84de804f018c1a780230472021c34c835f0112009c0f682670afe00740b9813b22060c542c7838a804f022404380230472018c353808506e202fc0c2835f004e027408b408980c613dc0318305010e018c0b0834f0036008c11c80850d4e0dc40d6808b0b35021e01380230472018c1a7808d010e099c044814d027602e400e84130bfa1b12044c23d09bd021e011823900c602341a78087028a04ec05c81810a060e0c0524087804608e40468063004e08140428371015624c41a784df223a18040449073013a06042be8571010e1d0c34281570d95023601380230472018c09e84df223a18040398087069e2f0c062818f0c1a112406086ca810f0614031802708fe02340b9827101d10216011823900c60206182850c804f018c1a780230472009c04286990102099c1af857f003a05cc043813b2205021e0f68315060a02542cd838a810304f41de8080810b018c08d8023047208bc01381ed069e137c88e8601077602240c0809f01720c54143826705c2124c6654027804608e4031834f02c202140438027027e052c0a2813b06e202e40c08503014a02ec26b83a5035902ee013811b00c5009e0b0802304720d3c0318931010a021c01386a30d3202ec10e834f024e18c42b98305007d02fe1a781610242) (ReplayFast.packedGroup 6 0x46c0c28945034a283c0d3809913f9069e08d81b304be09744ce89b1034e126c50741b38e421d4439b80b10dc6046c0d28a0f09360b0c4d841ad830e046a0d3c11b204e06963838a0c83231934205406d832201b480641a3927e02c44f0419d808e03f20cdc22b182d065e280860119c6007a01cc533007102762aa809d1fc5064626084bf1dc506367ba8f8302323e620c5cf7302ba3dba0c0cfc51f6604647dd4125879204920bec3c9077101061f3804082f70fa4020417587ca01020b8c46d008105be1f1804082d70f84020416987da01020b1c3dd008105861ed804082bb0f64020415b87ae01020aac3d5008104a61e9804082430f3c0204119879a010208bc3cb0081044e1f88040821f0fbc020410d87d6010205fc451017d01c60ee807081f316dc0da40f7864a05c2077d0d702c503b61828bba815709c405540938626024a075c16b00550356580870715fd031654e87071535030e7878086813b14cc2aa85df090a45242e584b120e6003c04e40c1887e346a051c3df0081026e0269101022501fe34c854c804b009426084bf1d7500be7fd8ff11da6137c261804d005e044a02ccead004a130c7c540218002014c79383f5039a16ac2e7828d0396016407480210766026c00589d50b9e01fc06180c102b204a405184a7002a0312060c145018214cc062c01d0311030625990d50181030e24290b2813700842d58053076600044ea85cf051a3c9c1fa81cb00b203a403f8b1d0056005404d80c194ba129204dc43b2165008606585ab00a63c9c1fa8021163a00ac70480150ad10086000805313aa3c9c1d085cf051a0fd40e681cb00b203a40d080c1004202840518131013610442c182170cae0ca486480370285026e1fa80e90b9e01fc04d80c309a60562061c43d0a3608fc29a8343031103062e7828d07ea03a403f80da81370fd485980e880b3014c03f805901360f1c01440158b9e01fc00a40598b9e0a3479380590182072c1fa864481831b6489b8c1280b3072c2e7828d1e4e0fd405e83c900fe016406180eb01ee030472340c380b2072c2e7828d1e4e0fd405e807f01861bfc1e480c08187072c2e7828d1e4e0fd405e83c900fe03bc0608d0a80b3072c2e7828d1e4e0fd405e83c900fe01640608d2a80b3072c2e7828d1e4e0fd41e480c30dfe387402c814521c2399a061c1cb0b9e0a3479383f5017a0f2403f80ed1c4203062b5880f14b642ec09240bf82c2296205dc48520aa146a043c0870806010205bc0011cc2430c2158846814b1c4415e4065880205ec020405582b60102024c3950081010e2aa848502be10d403240418082061c086404193be27dc0208043021a012408b4041808227ea024c04113f6126c08640418e0e01044fc4043830a0432020c01313ed00de2808f02805b155428c4013860a004a013c2c71df5004e3718037007a061c016902721e2010c70c8e7d0d9e1b34335802708f60eac02080491cde052c0ad8013009a0e142fc863d04d60642009c4bb0b5e004c05240498dc600dc01e86cd0d9e19ac020802d1c32009c23d83ab0aca061481380cd08ca39f40c390f1008601240268ee10b5e01540ac8083016e18e402240b78dc600f429b902720c218f41958257016e12e407f87350e6e1ce43d0868b035a139c4e9831d138502de05d8caf016d01560a887d303c9012601686e3006e00f429b90f100860e1435185f920c20c3c2f4851109b6382c33a404183e20b9a013c6e3006e00f4367866b0d9a39f470c8185005a409c87880430356015432180410b5e3b841d580bf0092089c06f8169004e07640ad4027831603340f2808302a204d40ce8293004e270205fc0130296029688981e48093010c32186e3006e00f4367902700921f4c7904049805a1b8c01b803d0d9e19ac70c805507561b340d58ee11cfa01042d7902721e207940a8804901be04d44d7819d03160a4c4d4402d8dc600dc01e8537008611f433b81ab00aa18ec2fc83051c321b3c366867b005a029202bccfd098633aa02ac0430b7900de01b82f100860154308818d0a062ebc106405580ae010c02a860f0f0a0c34185830f215202fc071405580aa05d43358212817f0b2c17881c3059d0156021805521ea14dc0aa818880ab43d48808189008641842b9863b00aa0a3c213847d075609ac17786cd0d4e456c038815b032102de4a0866d02de1c740cd407186160c340e9849880af198414285010dd5015631e80438dc601c401e8043006f180c01b4043816e1b8c038803d085a0b9421380550c32191487a825700ae07e417886cf0d9a19ac0ae86891dc20b2c02185e502f6020c13881d90122106c75b90b903160334149802701f1015e02a864504ae43d405b86e300e200f421682e5084e18640fc82f10d9e1b340ae86891dc2010c0bd815100ae0672021c0c1018a04844a08119017e010c2a9836301aa0a8c30a80c2816f015462b86e300e200f402a85c7059202dc30a86090c1e07fc2a0866101c6179417784470d9a44f43538ea0816f171c3718071007a10b402a810f016e1a9c20f8662821f1b8c0be807180e218d43048055204e043c828815d01be06140c0410f80e2043c374805c821f14dc1be904680e3015429b8569008206ac77d90610cc20c341858071060a025420086cd21422cbc1668b5680e314dc830832b0616)) (q (ReplayFast.packedGroup 6 0x291400e40d3a04e0072067ce09003902f62aa801c816f14cc00e40b38aae0072057c187003902a623d801c810b15a400e40838ace007203ac565003901c629b801c80c714d400e405b80b63dcc0bd8d2880b7044c0ba8d2280ab057c00e404b8ae241aa01ec25710c100d61ff805480570dbc0ca401d80b600f4038801d0056050c13a804b01ba03ec17580350306018c187810702e214c441180d3118900f60a1807106ce00740158275056e00f403a81c5015e2ea4720874b0ea200d4031830310821cdc091811d0c321894315808502e2154407f811501061b140f44075803a0372038c07500b5012e01e8071009501d60938013003a00ac0a182750096060c031810701ba02cc0b885310e8101c60548142803b00740a14043891a007a013cfa91f463e7c7bd80751ce1005e7d98fc91f8a04e473a4003802e3e8c73884a11ed900060008003040a016a001c00300e2081409f85550bbe455c0d784311e4e338c021831f016e3c9c0f24001827e0814038805b0002055c13284df0d6a007c2888151039e061c2aa80cf148a0674013807b027e055c13284df0d6a000c03880cf040a060402c81c30c6e18e40e981d9075216b42f0405986f227a2000c0010006159c065805905da02f2062c0371a9d02f62aa813f02b202f400f80550a22144c08440bd9e4e1bf483940598002155417182f320e6291486980548003000c2b381870aaa032c3598071040a04fc00c805902a636ac07581c701be2914869843f04a2015479382d3063e070426580010a360904092850f037a035406280b10c3e263a034cdcb026e33ea02cc13f031900de03d8d131a7604e46a94003827e000c2aa818502be00b401b85690d6a338c29a818b20e6003c6d580fd010d000e0a186b300e2033c102813f06ca0ba40c3801d0006121413a8035070237ec0ea8f2710721ad427f850b095e12cc0a0844502a20af4323806904fe02f2001c05905d20d9401580a904ea00d40018dfb1a5a3e54793815b1f1101661748265005602a413a8035000601647c481291f2902b60568dc680e3081402d8205027e155403881d71e4a3f8c35686b51e4e41cc007804302b204ac141819921060792021c4850aaa04fc792853305c60ccc0a980430071075e1768071027e05640c28f1300aa3c9c16986b520e636ac15481e480e3076c09f815704ca137c35a86ad22ae1acc10281d7058e0664729830d00e1076e09f815704ca137c35a86ad22ae0544359820520c61a042b985a104fa313c038cab50c6201c431e41d7869a06620e7c2e302a210a4158830b039e04ba0d2c26b08f6161c0d241d19e4e0bea0e6c0ad1b79072e0568db48393409c00985b8838b032c08341998a6e1c7a084c199021106461d9808680b300d401580030ca500960128058831307140c4819102ba3f4a0e2cfdd200e04847f741c39f3e3e2408c8f7a837b343472880411c6906b62e081ac83733e1477041b7888a129c0c7c571031e0064839416382f638c40728db282c305840db815d02c635320dbcd4302263fba0b0cd51200e05847f941b3832e353469c81751aa1065e0cb8fdd02263f820cbc17b0082401a0b7c16f02d23f720c8c1891fc1063e2b983a7081d06361768158831700ac299813f0ace14d4171818f010e00ac09f8196831305d408c8ff282ff06340c5812102ea3e02091c183020e0dcc1818d99003a00ac03181231b4621740c4817f0ea209a427b8737061e1eac6ce816302aa03fa091c03d02460adc1e1884880c7004c0058063228e412c3218587088206420c4c0b3076105fe1b380b301be00d46af406380160c0c8a386450b0e06946fb8418801711f4031800b0311018e031800b801611f4015805b012a09d417f81e9163a412c8a383ff2226038489a400b88fa007423e800b031105f629985c92291023e397808f098612fc76441799b7205746e241378082044c6da40d78ada07b406b4135826a04dc72381291c7904de086815d1c7104d67228e3b02aa3932096c12d1c6238ec0908e4c825b04b471781751c7904b608c815d1c6504966b08d6702ea35a208fc0ad1b8e36f408c8db4815b02b46d981211b7502b60ae81751b5d01ae0c38035825a00ac0a1801d04ae0374093803505fe0f040c1804b020e1b4c29880af00b602b43678125010a196c07d811f04f20d84035412d82860074113817e824b0bc40378c468047008c11c40e9a0de03a2035c1fd067501a60348d2702c23dfa034c12902d2349200bc1b5025a0fdc7778ef50b6a005c77981250fbe200400b8069044a06d40be844f089a01ac6fa8ef922c63b92096ceed1dea3bcc0a8812d1cb1005e03484bb026a08940da8ef302f23bbc1fb81371dea3bb477c812d0b622d9c72c8d81002e3a343318dd482f305e47794069836a3bcc1fc83fb1dea3bbc776812d1cb206dc77981b51dea0fec77683f91dde16d40968e59028e3a340928069036506de77984c1028e3a320dacef3036a3bbc0ae8ef4836b382c0da82251de6173c77a8ee502ea052c7768e8d145e3bdc2c680f902ae3baa0dacef3021a3bd20bcc4c102f100de01b801e83673bf40be41ad818e0b047b5417982963a32036c45900da3edc2628fc680db13040bc402f80da00ba0d3c47d0355069636786cd0322190a08dc11b035a278a08dc11b141a004c505411b8dc6) (ReplayFast.packedGroup 6 0x13a00fc01f060a02bc0c189e9007603fc020ca1f0e0e288201dc00b0056032c01d80bd01ba0944501894b08d615ba01dc257024d007e004800b00ca021c00f8159027e010401d8053005901060058065010e16ac016403b817a002c052401f817a0374004800b010e01540288cd9076615cc02086b30076007c318823b001600ac322401f8016007a01dc6b30056032c01d84f280830024005808700aa434404f401d80ae33d2009c0af008e055c0098eb70d9d004e0ab804100b20e9c0098063022a062c06f801d02690166039800920cd012e243864d02b501060238105075e19c402e40338066012c65f8041190d012e089817b190100ce5a58b4702ea2cea006c161001a0e4c0d9400d80b200cc666804b00ce3c9c7af8063001a401c0b490030856016c03080810f6a026c2618ede8103170400684bb017a146c2668edf0582031c3b487470fde22cc1c68e871e26403a033c0590152019c02540598066333400680591fc1019e0b78fd880b3179c05e805901fa00440079073054215c41d584a50285012e6a88033801a012c69c8b511a9a04346a480331aaa3c4c688807f00c610ac02d8f2700c2348403384bb017a146c26685ef1a3101fe2d380b5075e004400785e70542045a019cd4d021a35245a8800d00660184268805b00ef172c770805920e6003c07e405b80c610ac0dc40339a9a04346a48b51001a192402d806308563c9c6908067097602f428d84cd00663462033c09b0f6a130c68c405b96a200347308d1d0bb612440cf8d110bce02f402c404b8096065a02cc1b70c41012e08781131ffe012c2f38391086e393c0728dc88097044c0878fff198a003405e804b016e121428d842b031e189a025c5db1e4e3d740448dc9017a12ec662800d00c610ac28d8f85099a018476d82c1018e1da43a388b301ca3a14727805100960ad2024c0491b8500ce32481ac804f009c019404f80b63dd47cc80411a5501266dd81551b8d010e1d58105075a15c403b8064802f005c0214045815e0132013c0271f8604647d84027876a0484013403380663ee201fc0cb18c204c201dc36b02ee04bc09840339f5605d47db401f805618ea00ec0070e021c1c35f4017802e04340794017802e04a40518fd0802f05047eb400982be0254000808b0122052c0ab8151019602bc07e8085002e1b3c36686a3003a00a4671800903be007c0bf86390c6e013a00fc6cf0d9a1a8c0ef8013017a00cc01d801f027603340568119039900ee12b8081014e161405f80d90e0e0c6c12f8a568067095c36786cd0d46077c01980a70b0a011406c4033817a007c09d80cd0395007e02786ab006100263668ce3003e144c0098165012e1b3c32d80bd00fe03a425d803f0412162c2d481890012074c379817f0c7a089c0f98245021607ec0248033008a0982019c77d0efe3e6c4068067006600ec73d80591ced019e7838f0100b316d42ea40498236012407a404586f23ec4013cfaf02ba3eaa00ec14b003900260138045023205d47dc8ecd1d023d1c786810100ce0022022c0451f863b647418fed0bba3d6a022c59702423edc76580f91e89009e022858d004e3ce47d780f91d8901167d88e7b1d8e3c1c79d8fd1057612aa013c15d0b1a3eac76180f91e69005e046808502a2025404880fd0002052c0ab80cb002e034c06680bd030e00c40a780cf04d6443402281bf03a1005e046808502a2025404880fd01d2055c05784bb0d02052403d801702d618e46718059004d05ae31c816a8293054404a809101fa03a40468681010a055c06580af09760524067807b0c6e005c0b5c05902fd052604280950122054407e80cb0a0e033e31e827104d603342dc814e803b1234067801c811b02140a880950122055c065808d01fa1aac06685b9006205240a7408d9406022c048815702a2021404a80fd01d200040a580cb015e18e404680cd0b72046c4d189e90092097c6cd414f81be0944092408d8c0e083c0d08349011a318415582810de503d64e0811b13c2274407a8942810b0254042414182323f9a079c04302ba05d47e640eb81d6408c0c840eb83520792010c2710041033e05e8ce30b7500ae0158095019d03a62428180819f00ac042c14b017a064c04240a5819e0212010c1e7004207a2015c087005602f402a808501ba05ac8688159027e027e032802d83ca07a41358e628057055c0ca8cd9017a021c03285a3077a027c01583a3057a2f9c052402b85f2055c04385a3032a0c140a68cd90282054c06580bd05da00ac1708271091613740be8c1301d20eca015c0870b4605040668c5d029e03ac1d9906f005a00ac128807b01e500b60a08c5d0d7200b20cac15700aa021c05e80dd2149063605e90b481e735b472580f31a1d05ae0288df8822f02f4252404380863f547e781551fb5010e0218fe502423ff2021c11702d63fb200ec0430039062e0d2801c830f072400e4185a2ae00720c1c1a7003900be017801c803f007c00e4039807200720c0ce5b003905f60be801c802b005400e409d813a00720afc4f90039056e392801c81fb03f400e414383620072016c02d003905060d5801c8273176400e41278e460072091c231003904762e1801c822b3c2400e41099df60072083c4ad003903fe24d801c8133026400e40fb89c20072018c031003903ae8a4801c81bb))) (q (q (ReplayFast.packedGroup 5 0x405e80f70022056c0a181450ae2136c792800520e601dc21f831109d9004605e8485016e03dc02a8e611e26169c01c87e1002213b4188831302da01fc05d81670139002600680af00aa119402880cd006200ac01980d1001203fc1288a1f16a6252c3498a028013001c00f8f13090a014400080bd001200dc002814d0125002600f80070012398400080bd005900ce003801f1e2600242428e6100a2000405e827b006600dc016cf250e5a053401640379e2600e400880b71d3e15ec2e5840f094a24045c0815d171500ce0038051020638941cf402b80121214003801f1cc2000405e815b028a054c01684da801b001c00f8e6100a2041405a862121ae4294084800d005616e40198037056601ea01bc02b212a00c4021403399f6372c0898dce8057429486b8e6101de05cc84a863700850036003801f0756435c028800d003702ac2dc400d803e001c1d58571075a003c839801f0002001c1d580510e1e02d485281090ae2435c08280bd05f60534869807b1ba633ec6e5805f1b81001e028801f00b2016c054800700e2034c06580cd001200d4793800d04ae061c0a78031049e0ad403c80db01421eac18586ef046a447a006c01f0012003402d40198c6e033a003c007001200d2003c01904ae016402880070d02425c00f8f271c1608d200cc05100b2001c84b805b0152007c0048083006a00cc02790730c6e006409e801b0dba06341cf80570cf9006e02c8051000e1a0400f9097001200d4839813d000202f453e84dd091619f42d482f90059001e004801f00b6001c006c04f00a2032c31b80a900b200ac05480ce800f007c00480351e4e016c0548257000e0034065801b0432033200dc009006a007c793825700b2014425d81e705f2054c03d806901e20312003c257003e002401a85eb00ba17ac12b8009006a016c054801f000e032c060863c800f006c12b8009003e01a400f81250bd600d4793805b019618f4372803101ae001a00dc5eb04ae007c00480351e4e016c054805900a212ec0538061019618f468d801b001e16e401e80f1170a00fc01b406184ae007c01a805da1c618f202dc009010d016605b8485095e03a4028801f000202f402d805900121b6c08180330a36051421c911c80b703a40c2814700690166074812b00a202dc24284af0e56007c00080bd1c1641cc0198087003204f403e80a9000a38dc02bc5bf1f0901460af801f00a200240a680538d9a038401a8e6103ca07a4135882e80a3002400f830502b2014412b8f9120a23c9c789803480a30c140ac801f00024144789804f006a09c43e9802c807704dc0b18dc68057007c01590a50c72) (ReplayFast.packedGroup 4 0x8c00380af006a0e4c4a589e90a5e02c40888720800f000400280a9000e0c1436686cf1dc200d4789805302b1001e0ab800501521b3c00380472029001e00280011e1e009c01180a900ea02bc0038009023e03343f3812d0d7e0004886806f0c5231ba004c0a90345001e00280011e1e008c054837902fe09c406684b9023d00160008005000e004c0ab801705aa1b32003c005000201947708744800b0004002800702ae0534004808720ce0efc74e85e7001e18ec07d90e9020e44dc3954009800e055c0324007815e001c0048001078a419c1df8f0f0f6a003c2b8802103ca0564835812b16390026000804d001201940a58171011d00260038065008e022c00480990002032483586bb01ce00a4002800d04d6074c06f8eff02960ea2006c00700ca011c004809900020324835808b0d76039c00282910c1a17ec217800d03c217340dd86f0801b0194023906b00c641c4095804b01c617143214009800e019402380090002008c002801b075d0026002804902f204a40868dbc800f00040618016800b001400480170fce1e5c00381350d220942004c00500c9001e00280650026005a002c001004617b40008023000a10fc83340058c1a000474e863a800302f406e80cb00a2003400085b90011000605b8055090a001c00f8e6100a2)) (q (ReplayFast.packedGroup 3 0x1401180a9000e000c78785e720ce3b8408e87b5072210fc00480af001a00ec2dc80f104e2013a006c01d13d2061c06a80b101722632004c0050152000400185e71e1e013413a806b009d000e00080450012001c0008005004602a400180af02ae009c4f4837902fe18e400c4003800600240038001000a02a40238e61075e169c064814b02a2055c26a802f056201b414a89c68007001c07f8003015e27a412e89b68007000c00380ff01be09440964003800a02cc0048007015200040238e61075e169c0a5815102ae000c31b819b0245000e1588025083a06d460b82b700060a644e34009800a02a40038a030002) (q (ReplayFast.packedGroup 2 0x8436680e1214205643e980ec800f001c07f8099019600244a58a030cf226da003c007001302bc4f440078006002c020813901a602540028087002a001c0f28b1d183a034407540078006002c0208139000a005404a808701a60b5c099914d04d609444d18a21136e1c5432f40058006002c62b40038002) (ReplayFast.packedGroup 0 0x6001c0058001012a00148288305010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29087 : (runProg 6 (evenMask 217) (s29087,get4 s29087 0) p29087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [12] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h15 h20 h39 h60 h64 h72 h76 h79 h80 h84 h103 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R Z7801 u108 108),(R u1 Z3 1)⟩,⟨Z1107,(R (R Z5280 u15 15) u79 79),Z1107,Z1107⟩,⟨(R (R Z1869 u108 108) u116 116),Z6264,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2770,(R Z7089 u116 116),Z2770,Z2770⟩⟩,⟨⟨Z139,(R (R Z4216 u15 15) u79 79),Z139,Z139⟩,⟨(R u93 Z1287 93),Z5540,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R Z6542 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2995,(R Z7259 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z408 1),Z4568,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1457 84),(R Z5815 u60 60),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2314 109),Z6736,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3261 u128 128),Z7522,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z722,Z5163,Z722,Z722⟩,⟨(R Z1654 u128 128),Z6066,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2514 113),Z6947,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3564,(R Z7653 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1145,(R (R (R Z5311 u15 15) u60 60) u79 79),Z1145,Z1145⟩,⟨Z1946,Z6404,Z1946,Z1946⟩,⟨(R Z2809 u56 56),(R Z7112 u116 116),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4314,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,Z5598,Z1342,Z1342⟩,⟨Z2159,(R Z6580 u116 116),Z2159,Z2159⟩,⟨Z3032,(R Z7326 u116 116),Z3032,Z3032⟩⟩,⟨⟨(R u76 Z496 76),Z4675,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1495 93),Z5958,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6813,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,(R Z7550 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z5217 u15 15) u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1749,Z6108,Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z6975 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3617,(R Z7671 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1186,Z5462,Z1186,Z1186⟩,⟨Z1971,Z6452,Z1971,Z1971⟩,⟨(R (R u120 Z2890 120) u128 128),Z7141,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z291,Z4382,Z291,Z291⟩,⟨Z1380,(R Z5714 u60 60),Z1380,Z1380⟩,⟨Z2198,(R (R Z6632 u108 108) u116 116),Z2198,Z2198⟩,⟨Z3051,Z7351,Z3051,Z3051⟩⟩,⟨⟨Z554,(R (R Z5063 u15 15) u79 79),Z554,Z554⟩,⟨(R u93 Z1527 93),Z5996,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),(R Z6850 u116 116),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3417,Z7595,Z3417,Z3417⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z5238 u15 15) u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1813 u103 103),(R Z6141 u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),Z7006,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3675,(R Z7706 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4156,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5496 u60 60),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u39 Z2001 39),Z6486,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2973,Z7219,Z2973,Z2973⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4516,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5760,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R Z2240 u108 108),Z6683,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7390,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5114,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1566 29),Z6032,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u64 Z2452 64),Z6891,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3496,Z7625,Z3496,Z3496⟩⟩,⟨⟨(R (R u84 Z1037 84) u116 116),(R (R Z5259 u15 15) u79 79),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1830,Z6198,Z1830,Z1830⟩,⟨(R u113 Z2708 113),Z7054,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3726,(R Z7754 u116 116),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3793,(R (R Z7819 u108 108) u116 116),(R u1 Z10 1)⟩,⟨Z1116,(R (R Z5293 u15 15) u79 79),Z1116,Z1116⟩,⟨(R u109 Z1905 109),Z6276,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2774 120),Z7098,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4227 u15 15) u79 79),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1304,(R Z5548 u60 60),Z1304,Z1304⟩,⟨(R u109 Z2116 109),(R Z6548 u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,Z7285,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z441 65),Z4600,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1483 29),(R Z5854 u60 60),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),(R Z6741 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3274 64),Z7531,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z5180 u60 60),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6076 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6953 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,Z7657,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3850,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,Z5425,Z1154,Z1154⟩,⟨Z1950,Z6416,Z1950,Z1950⟩,⟨(R u120 Z2820 120),Z7120,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u8 Z249 8),Z4327,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1353,Z5620,Z1353,Z1353⟩,⟨Z2179,Z6588,Z2179,Z2179⟩,⟨Z3037,Z7330,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z500 76),Z4691,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1499 93),Z5966,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),(R Z6822 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3351,Z7570,Z3351,Z3351⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z5222 u15 15) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1756,Z6122,Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z6983,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3633,Z7685,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3892,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1194,(R Z5470 u60 60),Z1194,Z1194⟩,⟨Z1975,Z6460,Z1975,Z1975⟩,⟨(R u49 Z2895 49),Z7148,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z295 u72 72),Z4416,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1396,Z5733,Z1396,Z1396⟩,⟨Z2211,(R Z6648 u108 108),Z2211,Z2211⟩,⟨(R (R Z3101 u108 108) u128 128),Z7362,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5068 u15 15) u79 79),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1531 93),(R Z6004 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),Z6858,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3430,Z7600,Z3430,Z3430⟩⟩,⟨⟨Z988,(R (R Z5245 u15 15) u79 79),Z988,Z988⟩,⟨Z1818,(R Z6148 u116 116),Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R Z7017 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3682,(R Z7720 u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4195 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1232 84),(R Z5506 u60 60),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u39 Z2032 39),Z6504,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2979,(R Z7231 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u8 Z357 8),Z4531,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u76 Z1445 76),Z5774,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2247,Z6713,Z2247,Z2247⟩,⟨Z3202,Z7493,Z3202,Z3202⟩⟩,⟨⟨(R Z692 u16 16),Z5141,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1583 93),Z6040,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6895 u116 116),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3503,(R Z7636 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R (R u84 Z1041 84) u116 116),(R (R (R Z5265 u15 15) u60 60) u79 79),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1834,(R Z6208 u108 108),Z1834,Z1834⟩,⟨Z2731,Z7059,Z2731,Z2731⟩,⟨Z3733,Z7772,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R Z7835 u116 116),(R u65 Z20 65)⟩,⟨Z1133,(R (R Z5298 u15 15) u79 79),Z1133,Z1133⟩,⟨Z1924,Z6354,Z1924,Z1924⟩,⟨Z2778,Z7102,Z2778,Z2778⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z4235 u15 15) u79 79),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1315,Z5571,Z1315,Z1315⟩,⟨Z2136,Z6556,Z2136,Z2136⟩,⟨(R Z3021 u60 60),Z7312,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z478,Z4619,Z478,Z478⟩,⟨(R u93 Z1487 93),(R Z5867 u60 60),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6759,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,Z7537,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5208 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6082,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6962,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3589,Z7662,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,Z5441,Z1167,Z1167⟩,⟨Z1960,(R Z6428 u116 116),Z1960,Z1960⟩,⟨(R Z2839 u103 103),(R Z7130 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u8 Z262 8),Z4335,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1357,(R Z5660 u60 60),Z1357,Z1357⟩,⟨(R Z2184 u108 108),(R Z6604 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3043,(R Z7336 u108 108),Z3043,Z3043⟩⟩,⟨⟨Z510,Z4708,Z510,Z510⟩,⟨(R u29 Z1503 29),Z5980,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2339 45),Z6839,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3375,Z7576,Z3375,Z3375⟩⟩,⟨⟨Z936,(R (R Z5228 u15 15) u79 79),Z936,Z936⟩,⟨Z1762,Z6127,Z1762,Z1762⟩,⟨(R u49 Z2576 49),Z6993,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3641,(R Z7691 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4130,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1198,Z5475,Z1198,Z1198⟩,⟨(R u39 Z1987 39),(R Z6468 u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2928 113),(R Z7154 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4447,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1409,Z5738,Z1409,Z1409⟩,⟨Z2232,(R Z6660 u116 116),Z2232,Z2232⟩,⟨Z3105,Z7366,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5091,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1535 93),Z6012,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),(R Z6869 u116 116),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3455,(R Z7606 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z5249 u15 15) u79 79),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1822,Z6160,Z1822,Z1822⟩,⟨(R Z2626 u116 116),Z7029,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3707,(R Z7735 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4202 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5526,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2041,Z6516,Z2041,Z2041⟩,⟨Z2986,Z7235,Z2986,Z2986⟩⟩,⟨⟨(R u8 Z365 8),(R Z4542 u60 60),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u76 Z1449 76),(R Z5787 u60 60),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6722,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3208 u128 128),Z7504,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z696,Z5148,Z696,Z696⟩,⟨(R Z1604 u79 79),Z6053,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2506 113),Z6906,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,Z7644,Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5270 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,Z6220,Z1838,Z1838⟩,⟨Z2751,Z7064,Z2751,Z2751⟩,⟨Z3741,(R Z7779 u108 108),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,(R (R (R Z5304 u15 15) u60 60) u79 79),Z1140,Z1140⟩,⟨Z1937,Z6368,Z1937,Z1937⟩,⟨Z2787,Z7108,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4246 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R Z5578 u60 60),Z1327,Z1327⟩,⟨Z2152,Z6572,Z2152,Z2152⟩,⟨Z3028,Z7322,Z3028,Z3028⟩⟩,⟨⟨(R u76 Z486 76),Z4656,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1491 93),Z5907,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6774,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3323,Z7542,Z3323,Z3323⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z5212 u15 15) u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1734,Z6096,Z1734,Z1734⟩,⟨(R u49 Z2529 49),Z6971,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3613,(R (R Z7667 u108 108) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1180,Z5455,Z1180,Z1180⟩,⟨Z1965,Z6436,Z1965,Z1965⟩,⟨(R u120 Z2882 120),Z7137,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z281,Z4352,Z281,Z281⟩,⟨Z1362,(R Z5705 u60 60),Z1362,Z1362⟩,⟨(R Z2188 u108 108),Z6614,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3047,Z7340,Z3047,Z3047⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z5058 u15 15) u79 79),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1507 29),Z5988,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),Z6843,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3397,(R Z7590 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z5233 u15 15) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1789,Z6133,Z1789,Z1789⟩,⟨(R u49 Z2586 49),Z7001,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3651,(R Z7699 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4138,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1203,Z5480,Z1203,Z1203⟩,⟨(R u39 Z1995 39),Z6478,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2942,Z7203,Z2942,Z2942⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4471,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1414,Z5745,Z1414,Z1414⟩,⟨(R Z2236 u108 108),Z6678,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7377 u108 108) u116 116),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5099 u60 60),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1554 29),Z6020,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z6885,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3489,Z7610,Z3489,Z3489⟩⟩,⟨⟨(R u84 Z1027 84),(R (R (R Z5255 u15 15) u60 60) u79 79),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1826,Z6188,Z1826,Z1826⟩,⟨(R (R Z2652 u20 20) u60 60),Z7041,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3715,Z7743,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4211 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z5535,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2068 120),Z6534,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2990,(R Z7250 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4548,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5801,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2306 45),Z6726,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3237,Z7508,Z3237,Z3237⟩⟩,⟨⟨(R u80 Z712 80),Z5158,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u64 Z1624 64),Z6058,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2510 113),Z6919,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3540,Z7648,Z3540,Z3540⟩⟩,⟨⟨Z1091,(R (R Z5275 u15 15) u79 79),Z1091,Z1091⟩,⟨Z1851,Z6248,Z1851,Z1851⟩,⟨(R u120 Z2762 120),Z7085,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3761,Z7789,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R Z7803 u116 116),(R u1 Z5 1)⟩,⟨Z1108,(R (R (R Z5282 u15 15) u60 60) u79 79),Z1108,Z1108⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6268 u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 Z2771 120),Z7093,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z141,(R (R Z4218 u15 15) u79 79),Z141,Z141⟩,⟨(R u93 Z1292 93),Z5541,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2095 45),(R Z6543 u108 108),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2996,(R (R Z7272 u108 108) u116 116),Z2996,Z2996⟩⟩,⟨⟨Z429,Z4570,Z429,Z429⟩,⟨(R u76 Z1458 76),(R Z5840 u60 60),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2315 109),Z6737,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3263,Z7523,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5164,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6068,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6950,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3566,(R Z7654 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3839,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,(R (R Z5312 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1947,Z6408,Z1947,Z1947⟩,⟨(R u120 Z2815 120),Z7116,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4316,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1347,Z5603,Z1347,Z1347⟩,⟨Z2161,Z6582,Z2161,Z2161⟩,⟨Z3033,Z7327,Z3033,Z3033⟩⟩,⟨⟨(R u76 Z497 76),Z4676,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1496 93),Z5960,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6819,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3335,Z7559,Z3335,Z3335⟩⟩,⟨⟨(R u84 Z921 84),(R (R (R Z5219 u15 15) u60 60) u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1751,Z6114,Z1751,Z1751⟩,⟨(R u113 Z2554 113),(R Z6976 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3618,(R Z7675 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1191,Z5464,Z1191,Z1191⟩,⟨Z1972,Z6454,Z1972,Z1972⟩,⟨(R (R u120 (R Z2891 u116 116) 120) u128 128),Z7143,(R (R u120 (R Z2891 u116 116) 120) u128 128),(R (R u120 (R Z2891 u116 116) 120) u128 128)⟩⟩,⟨⟨Z292,Z4384,Z292,Z292⟩,⟨Z1382,Z5718,Z1382,Z1382⟩,⟨Z2199,(R Z6634 u108 108),Z2199,Z2199⟩,⟨Z3082,Z7353,Z3082,Z3082⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z5064 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1528 93),Z5998,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),Z6851,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3418,Z7597,Z3418,Z3418⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z5240 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1814 u103 103),(R Z6142 u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),(R Z7009 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3677,(R (R Z7712 u108 108) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4168,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1228 84),Z5498,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z2003 39),Z6488,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2975,Z7228,Z2975,Z2975⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4519,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u76 Z1442 76),Z5768,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2241,Z6684,Z2241,Z2241⟩,⟨Z3158,Z7395,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5132,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),Z6034,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2457 u16 16),Z6892,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3498,Z7633,Z3498,Z3498⟩⟩,⟨⟨(R (R u84 Z1038 84) u116 116),(R (R Z5261 u15 15) u79 79),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1831,Z6200,Z1831,Z1831⟩,⟨(R u113 Z2713 113),Z7055,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3729,Z7761,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3794,(R Z7825 u108 108),(R u1 Z11 1)⟩,⟨Z1119,(R (R (R Z5295 u15 15) u60 60) u79 79),Z1119,Z1119⟩,⟨(R u109 Z1906 109),Z6280,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2775 120),Z7099,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z4230 u15 15) u79 79),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1307,Z5552,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6550,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3012,Z7307,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z452 65),Z4602,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1484 93),Z5856,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),(R Z6742 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3280 64),(R Z7532 u108 108),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5182,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6078 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6954,Z2522,Z2522⟩,⟨Z3582,Z7658,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1155,Z5426,Z1155,Z1155⟩,⟨Z1951,Z6418,Z1951,Z1951⟩,⟨(R u120 Z2822 120),(R Z7121 u108 108),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u8 Z250 8),Z4329,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1354,(R Z5635 u60 60),Z1354,Z1354⟩,⟨Z2180,Z6592,Z2180,Z2180⟩,⟨Z3038,Z7333,Z3038,Z3038⟩⟩,⟨⟨(R u76 Z501 76),(R Z4698 u60 60),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1500,Z5968,Z1500,Z1500⟩,⟨(R u45 Z2336 45),(R Z6823 u116 116),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3352,(R Z7571 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z5223 u15 15) u79 79),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1759,Z6124,Z1759,Z1759⟩,⟨(R u113 Z2558 113),Z6984,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3635,Z7688,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4122 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1195,Z5471,Z1195,Z1195⟩,⟨Z1976,Z6462,Z1976,Z1976⟩,⟨Z2916,Z7149,Z2916,Z2916⟩⟩,⟨⟨(R Z296 u72 72),Z4427,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1406,(R Z5735 u60 60),Z1406,Z1406⟩,⟨Z2229,(R Z6654 u116 116),Z2229,Z2229⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7363 u108 108),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R (R Z5070 u15 15) u60 60) u79 79),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1532 93),(R Z6006 u116 116),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6863 u108 108) u116 116),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3451,Z7601,Z3451,Z3451⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z5246 u15 15) u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1819,Z6150,Z1819,Z1819⟩,⟨(R u113 Z2615 113),(R Z7019 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3684,Z7725,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4196 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R Z5507 u60 60),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R u39 (R u8 Z2034 8) 39),(R Z6508 u108 108),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2983,(R Z7232 u116 116),Z2983,Z2983⟩⟩,⟨⟨(R u8 Z359 8),Z4532,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1446,(R Z5776 u60 60),Z1446,Z1446⟩,⟨Z2253,Z6715,Z2253,Z2253⟩,⟨(R Z3205 u128 128),Z7501,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z5143,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1590 93),Z6046,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z6896,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3505,(R Z7637 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5266 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,(R Z6210 u116 116),Z1835,Z1835⟩,⟨Z2734,Z7060,Z2734,Z2734⟩,⟨Z3735,Z7774,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,Z7844,(R u65 Z21 65)⟩,⟨Z1134,(R (R (R Z5300 u15 15) u60 60) u79 79),Z1134,Z1134⟩,⟨Z1930,Z6358,Z1930,Z1930⟩,⟨Z2779,Z7103,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z4242 u15 15) u60 60) u79 79),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1321,Z5572,Z1321,Z1321⟩,⟨Z2138,Z6560,Z2138,Z2138⟩,⟨(R Z3023 u60 60),(R Z7313 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z480 u12 12),Z4651,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1488 93),(R Z5872 u60 60),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6761,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,(R Z7539 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5209 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z6086,Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R Z6964 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3591,Z7663,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1169,Z5448,Z1169,Z1169⟩,⟨Z1961,Z6430,Z1961,Z1961⟩,⟨(R u120 Z2869 120),(R Z7131 u116 116),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u8 Z263 8),Z4336,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1358,Z5666,Z1358,Z1358⟩,⟨(R Z2185 u108 108),(R Z6606 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3044,(R Z7337 u116 116),Z3044,Z3044⟩⟩,⟨⟨Z512,(R Z4722 u60 60),Z512,Z512⟩,⟨(R u29 Z1504 29),Z5982,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),Z6840,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3392,Z7580,Z3392,Z3392⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z5229 u15 15) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1763,Z6128,Z1763,Z1763⟩,⟨(R u49 Z2577 49),(R Z6994 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3642,Z7694,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1199,Z5476,Z1199,Z1199⟩,⟨(R u39 Z1989 39),(R Z6470 u116 116),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2933 113),Z7165,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,Z4450,Z300,Z300⟩,⟨Z1410,(R Z5740 u60 60),Z1410,Z1410⟩,⟨Z2233,(R Z6664 u116 116),Z2233,Z2233⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7367,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5092,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1536 93),Z6014,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6871 u116 116),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3456,Z7607,Z3456,Z3456⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z5251 u15 15) u79 79),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1823,Z6164,Z1823,Z1823⟩,⟨(R (R Z2649 u56 56) u60 60),Z7034,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3708,Z7736,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4203 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u120 Z1242 120),Z5527,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u8 Z2043 8),Z6520,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2987,Z7236,Z2987,Z2987⟩⟩,⟨⟨(R u8 Z366 8),(R Z4543 u60 60),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u84 Z1450 84),Z5788,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2299 45),Z6723,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3209,(R Z7505 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z708 80),Z5150,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1606,Z6054,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6908,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,(R Z7645 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5271 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1840,Z6228,Z1840,Z1840⟩,⟨Z2754,Z7082,Z2754,Z2754⟩,⟨Z3756,(R Z7782 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1142,(R (R Z5305 u15 15) u79 79),Z1142,Z1142⟩,⟨Z1940,(R Z6378 u116 116),Z1940,Z1940⟩,⟨(R u39 Z2803 39),Z7109,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4247 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,(R Z5584 u60 60),Z1329,Z1329⟩,⟨Z2156,(R Z6574 u108 108),Z2156,Z2156⟩,⟨Z3029,Z7323,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z488 76),(R Z4662 u60 60),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1492 93),Z5935,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6798,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3324,Z7543,Z3324,Z3324⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z5213 u15 15) u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1735,Z6102,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z6972,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3614,(R Z7668 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1181,Z5457,Z1181,Z1181⟩,⟨Z1966,Z6440,Z1966,Z1966⟩,⟨(R (R u120 (R Z2887 u116 116) 120) u128 128),(R Z7138 u108 108),(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩⟩,⟨⟨Z282,(R Z4358 u60 60),Z282,Z282⟩,⟨Z1368,(R Z5706 u60 60),Z1368,Z1368⟩,⟨Z2189,Z6616,Z2189,Z2189⟩,⟨Z3048,Z7341,Z3048,Z3048⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z5059 u15 15) u79 79),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1508 29),Z5990,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z6845,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3399,(R Z7591 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z5234 u15 15) u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1799,Z6134,Z1799,Z1799⟩,⟨(R u49 Z2587 49),(R Z7002 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3656,Z7702,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4144,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u8 Z1204 8),Z5489,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u39 Z1996 39),Z6480,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2946,Z7206,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4472,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5751 u60 60),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R Z2237 u108 108),Z6680,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7378 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z618,Z5101,Z618,Z618⟩,⟨(R u29 Z1555 29),Z6022,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6887,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3491,(R (R Z7612 u108 108) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z5256 u15 15) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1827,Z6192,Z1827,Z1827⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7043,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3716,(R (R Z7748 u108 108) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4212 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1267 29),Z5536,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u120 Z2070 120),Z6536,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2991,(R Z7251 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4551,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u84 Z1454 84),(R Z5804 u60 60),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2310 45),Z6728,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3258 u128 128),Z7510,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 Z713 80),Z5159,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R Z1627 u16 16),Z6060,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2511 113),Z6920,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3543,Z7649,Z3543,Z3543⟩⟩,⟨⟨Z1095,(R (R Z5276 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1857,Z6252,Z1857,Z1857⟩,⟨(R u120 Z2763 120),Z7086,(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3762,Z7794,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,Z7810,(R u1 Z8 1)⟩,⟨Z1111,(R (R Z5283 u15 15) u79 79),Z1111,Z1111⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6272 u116 116),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2772 120),Z7095,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u8 Z148 8),(R (R Z4219 u15 15) u79 79),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u93 Z1293 93),Z5544,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),(R Z6544 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2997,(R Z7273 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z434 65),Z4595,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z5844 u60 60),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2316 109),Z6739,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3267 64),(R Z7524 u108 108),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5173,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6070,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z6951,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,Z7655,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3847,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1147,Z5420,Z1147,Z1147⟩,⟨Z1948,Z6412,Z1948,Z1948⟩,⟨(R u120 Z2817 120),Z7118,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z244,Z4318,Z244,Z244⟩,⟨Z1348,Z5612,Z1348,Z1348⟩,⟨Z2170,Z6584,Z2170,Z2170⟩,⟨Z3034,Z7328,Z3034,Z3034⟩⟩,⟨⟨(R u76 Z498 76),(R Z4684 u60 60),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1497 93),Z5962,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z6820,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3337,Z7568,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z5220 u15 15) u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1754,Z6118,Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z6977,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,Z7680,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1192,Z5466,Z1192,Z1192⟩,⟨Z1973,Z6456,Z1973,Z1973⟩,⟨(R (R u120 (R Z2892 u116 116) 120) u128 128),(R Z7145 u108 108),(R (R u120 (R Z2892 u116 116) 120) u128 128),(R (R u120 (R Z2892 u116 116) 120) u128 128)⟩⟩,⟨⟨Z293,Z4386,Z293,Z293⟩,⟨Z1383,Z5720,Z1383,Z1383⟩,⟨Z2209,(R Z6636 u108 108),Z2209,Z2209⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),(R Z7355 u108 108),(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5066 u15 15) u79 79),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1529 93),Z6000,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),(R Z6856 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3422,(R Z7598 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z5242 u15 15) u79 79),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1815,(R Z6144 u108 108),Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R Z7010 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3679,(R Z7715 u108 108),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4178 u60 60),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1229,(R Z5500 u60 60),Z1229,Z1229⟩,⟨Z2030,Z6496,Z2030,Z2030⟩,⟨Z2976,Z7229,Z2976,Z2976⟩⟩,⟨⟨(R u8 Z354 8),Z4527,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1443,Z5769,Z1443,Z1443⟩,⟨Z2243,Z6696,Z2243,Z2243⟩,⟨(R u64 Z3169 64),Z7489,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5138,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z6036,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2470 80),Z6893,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3500,Z7634,Z3500,Z3500⟩⟩,⟨⟨(R (R u84 Z1039 84) u116 116),(R (R Z5262 u15 15) u79 79),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1832,Z6204,Z1832,Z1832⟩,⟨(R u113 Z2719 113),Z7056,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3730,(R Z7769 u108 108),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R Z7830 u108 108),(R u1 Z18 1)⟩,⟨Z1127,(R (R Z5296 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u109 Z1917 109),Z6284,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2776 120),(R Z7100 u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4231 u15 15) u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1309,Z5558,Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z6552,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3015,Z7308,Z3015,Z3015⟩⟩,⟨⟨Z455,Z4603,Z455,Z455⟩,⟨(R u93 Z1485 93),(R Z5861 u60 60),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6744,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),(R Z7533 u116 116),(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5190 u60 60),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6080 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6959,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3585,(R Z7660 u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3855,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1158,Z5430,Z1158,Z1158⟩,⟨Z1954,Z6420,Z1954,Z1954⟩,⟨Z2828,Z7124,Z2828,Z2828⟩⟩,⟨⟨(R u8 Z260 8),Z4330,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1355,(R Z5640 u60 60),Z1355,Z1355⟩,⟨Z2182,Z6596,Z2182,Z2182⟩,⟨Z3041,Z7334,Z3041,Z3041⟩⟩,⟨⟨Z502,(R Z4700 u60 60),Z502,Z502⟩,⟨(R u29 Z1501 29),Z5974,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z6826,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3357,(R Z7572 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z927,(R (R Z5224 u15 15) u79 79),Z927,Z927⟩,⟨Z1760,Z6125,Z1760,Z1760⟩,⟨(R Z2574 u116 116),(R Z6986 u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3637,Z7689,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4123 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1196,Z5472,Z1196,Z1196⟩,⟨(R u39 Z1983 39),Z6464,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2921 113),(R (R Z7152 u108 108) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4435,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1407,Z5736,Z1407,Z1407⟩,⟨Z2230,(R Z6656 u116 116),Z2230,Z2230⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),(R Z7364 u116 116),(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5071 u15 15) u79 79),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1533 93),(R Z6008 u116 116),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),(R Z6864 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3452,Z7603,Z3452,Z3452⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z5247 u15 15) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1820,Z6154,Z1820,Z1820⟩,⟨(R u113 Z2616 113),(R Z7022 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3686,Z7733,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4198 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u120 Z1236 120),Z5508,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u39 (R u8 Z2037 8) 39),(R Z6512 u116 116),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2984,Z7233,Z2984,Z2984⟩⟩,⟨⟨(R u8 Z360 8),Z4534,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5782,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6718,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3206 u128 128),Z7502,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R Z5145 u60 60),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1592 93),Z6050,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),Z6898,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3506,Z7640,Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5267 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,(R Z6212 u116 116),Z1836,Z1836⟩,⟨Z2742,(R Z7062 u116 116),Z2742,Z2742⟩,⟨Z3737,(R (R Z7776 u108 108) u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,Z7846,(R u65 Z22 65)⟩,⟨Z1138,(R (R Z5301 u15 15) u79 79),Z1138,Z1138⟩,⟨Z1931,Z6362,Z1931,Z1931⟩,⟨Z2780,Z7105,Z2780,Z2780⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R (R Z4243 u15 15) u60 60) u79 79),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1322,(R Z5574 u60 60),Z1322,Z1322⟩,⟨Z2150,Z6564,Z2150,Z2150⟩,⟨(R Z3024 u60 60),Z7318,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z481 u12 12),Z4652,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1489 93),Z5874,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z6766,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3320,(R Z7540 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5210 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z6088,Z1723,Z1723⟩,⟨(R u49 Z2527 49),(R Z6965 u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3594,Z7664,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1172,(R Z5451 u60 60),Z1172,Z1172⟩,⟨Z1962,Z6432,Z1962,Z1962⟩,⟨(R u120 Z2870 120),Z7133,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z267,Z4343,Z267,Z267⟩,⟨Z1359,Z5674,Z1359,Z1359⟩,⟨(R Z2186 u108 108),(R Z6608 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3045,Z7338,Z3045,Z3045⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4726 u60 60),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1505 29),Z5984,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R Z6841 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3393,Z7588,Z3393,Z3393⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z5230 u15 15) u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1765,Z6130,Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R Z6995 u116 116),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3647,Z7697,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z87,Z4134,Z87,Z87⟩,⟨Z1200,(R Z5478 u60 60),Z1200,Z1200⟩,⟨(R u39 Z1990 39),(R Z6472 u116 116),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2934 113),Z7175,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R Z4458 u60 60),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1411,Z5742,Z1411,Z1411⟩,⟨Z2234,(R Z6668 u116 116),Z2234,Z2234⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7370 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z605 76),Z5093,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1552,Z6016,Z1552,Z1552⟩,⟨(R u109 Z2409 109),Z6875,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3458,Z7608,Z3458,Z3458⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z5252 u15 15) u79 79),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1824,Z6184,Z1824,Z1824⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7039,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3710,(R Z7741 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4206 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5531,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u8 Z2045 8),Z6524,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2988,Z7245,Z2988,Z2988⟩⟩,⟨⟨(R u8 Z369 8),(R Z4544 u60 60),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u76 Z1451 76),Z5797,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2300 45),(R Z6724 u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3211,(R Z7506 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z709 80),Z5152,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u64 Z1615 64),Z6055,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u113 Z2508 113),(R Z6911 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3533,(R Z7646 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5272 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z6244,Z1845,Z1845⟩,⟨(R Z2755 u56 56),Z7083,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3758,(R Z7783 u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1143,(R (R Z5306 u15 15) u79 79),Z1143,Z1143⟩,⟨Z1943,Z6382,Z1943,Z1943⟩,⟨(R u39 Z2806 39),Z7110,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4250 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,(R Z5585 u60 60),Z1330,Z1330⟩,⟨Z2157,(R Z6576 u108 108),Z2157,Z2157⟩,⟨Z3030,Z7324,Z3030,Z3030⟩⟩,⟨⟨(R u76 Z489 76),(R Z4664 u60 60),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1493 93),Z5954,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6801,Z2329,Z2329⟩,⟨Z3325,Z7544,Z3325,Z3325⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z5215 u15 15) u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1736,Z6104,Z1736,Z1736⟩,⟨(R u49 Z2531 49),Z6973,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3615,(R Z7669 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,Z5458,Z1182,Z1182⟩,⟨Z1967,Z6444,Z1967,Z1967⟩,⟨(R (R u120 (R Z2888 u116 116) 120) u128 128),(R Z7139 u116 116),(R (R u120 (R Z2888 u116 116) 120) u128 128),(R (R u120 (R Z2888 u116 116) 120) u128 128)⟩⟩,⟨⟨Z283,Z4367,Z283,Z283⟩,⟨Z1369,Z5710,Z1369,Z1369⟩,⟨Z2193,Z6624,Z2193,Z2193⟩,⟨Z3049,Z7344,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z5060 u15 15) u79 79),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1509 29),Z5992,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),Z6848,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3410,Z7592,Z3410,Z3410⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z5236 u15 15) u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1800,Z6136,Z1800,Z1800⟩,⟨(R u49 Z2588 49),(R Z7003 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3671,Z7703,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4150,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1209 8),Z5493,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u39 Z1998 39),Z6482,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2965,Z7207,Z2965,Z2965⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4502 u60 60),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5754,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R Z2238 u108 108),Z6681,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7380 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5104,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),Z6024,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,Z6888,Z2435,Z2435⟩,⟨Z3493,(R Z7613 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z5257 u15 15) u79 79),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1828,Z6194,Z1828,Z1828⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7044,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3718,(R Z7749 u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4214 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),Z5537,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 Z2073 120),Z6538,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2993,Z7257,Z2993,Z2993⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4552,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u76 Z1455 76),Z5806,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2312 45),Z6729,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3259 u128 128),Z7513,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z714,Z5160,Z714,Z714⟩,⟨(R u80 Z1638 80),Z6062,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2512 113),(R Z6926 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3546,Z7650,Z3546,Z3546⟩⟩,⟨⟨Z1099,(R (R Z5278 u15 15) u79 79),Z1099,Z1099⟩,⟨(R (R Z1865 u108 108) u116 116),Z6256,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u120 Z2764 120),Z7087,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3763,(R (R Z7797 u108 108) u116 116),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R (R Z7818 u108 108) u116 116),(R u1 Z9 1)⟩,⟨Z1114,(R (R Z5284 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6274,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u120 Z2773 120),Z7097,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u8 Z154 8),(R (R Z4226 u15 15) u79 79),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u93 Z1299 93),Z5546,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),(R Z6546 u116 116),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2998,(R Z7278 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z440 65),Z4599,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),(R Z5850 u60 60),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6740,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3268 64),(R Z7525 u116 116),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5176,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6074 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6952 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,Z7656,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3848,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z5421,Z1148,Z1148⟩,⟨Z1949,Z6414,Z1949,Z1949⟩,⟨(R u120 Z2818 120),Z7119,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z247,Z4324,Z247,Z247⟩,⟨Z1351,Z5618,Z1351,Z1351⟩,⟨Z2171,Z6586,Z2171,Z2171⟩,⟨Z3035,Z7329,Z3035,Z3035⟩⟩,⟨⟨(R u76 Z499 76),Z4687,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1498 93),Z5964,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z6821,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,Z7569,Z3339,Z3339⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z5221 u15 15) u79 79),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1755,Z6120,Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z6980,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,Z7683,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,Z5468,Z1193,Z1193⟩,⟨Z1974,Z6458,Z1974,Z1974⟩,⟨Z2893,(R Z7146 u116 116),Z2893,Z2893⟩⟩,⟨⟨(R Z294 u72 72),Z4388,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1395,(R Z5722 u60 60),Z1395,Z1395⟩,⟨Z2210,(R Z6640 u108 108),Z2210,Z2210⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7356 u116 116),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5067 u15 15) u79 79),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1530 93),(R Z6002 u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,(R Z6857 u116 116),Z2382,Z2382⟩,⟨Z3427,(R Z7599 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z979,(R (R (R Z5244 u15 15) u60 60) u79 79),Z979,Z979⟩,⟨(R Z1817 u103 103),(R Z6146 u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z7016 u108 108) u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3680,(R Z7716 u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4194 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u120 Z1231 120),Z5502,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u39 Z2031 39),Z6500,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2978,Z7230,Z2978,Z2978⟩⟩,⟨⟨(R u8 Z356 8),Z4528,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u84 Z1444 84),(R Z5771 u60 60),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2244,Z6704,Z2244,Z2244⟩,⟨Z3183,Z7492,Z3183,Z3183⟩⟩,⟨⟨Z671,Z5139,Z671,Z671⟩,⟨(R u93 Z1581 93),Z6038,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),(R Z6894 u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3501,Z7635,Z3501,Z3501⟩⟩,⟨⟨(R (R u84 Z1040 84) u116 116),(R (R Z5263 u15 15) u79 79),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1833,(R Z6206 u108 108),Z1833,Z1833⟩,⟨(R u113 Z2720 113),Z7058,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3732,(R Z7770 u116 116),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3797,(R Z7834 u116 116),(R u65 Z19 65)⟩,⟨Z1128,(R (R Z5297 u15 15) u79 79),Z1128,Z1128⟩,⟨(R Z1920 u103 103),Z6288,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,(R Z7101 u116 116),Z2777,Z2777⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4234 u15 15) u79 79),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1310,(R Z5569 u60 60),Z1310,Z1310⟩,⟨Z2133,Z6554,Z2133,Z2133⟩,⟨Z3018,Z7311,Z3018,Z3018⟩⟩,⟨⟨Z459,(R Z4610 u60 60),Z459,Z459⟩,⟨(R u93 Z1486 93),(R Z5866 u60 60),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6745,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,Z7534,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5191 u60 60),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6081,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6961,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3587,(R Z7661 u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3857,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1161,Z5434,Z1161,Z1161⟩,⟨Z1956,(R Z6424 u108 108),Z1956,Z1956⟩,⟨Z2831,Z7128,Z2831,Z2831⟩⟩,⟨⟨(R u8 Z261 8),Z4334,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1356,(R Z5644 u60 60),Z1356,Z1356⟩,⟨(R Z2183 u108 108),(R Z6602 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3042,Z7335,Z3042,Z3042⟩⟩,⟨⟨Z504,Z4707,Z504,Z504⟩,⟨(R u29 Z1502 29),Z5978,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),Z6831,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3359,Z7574,Z3359,Z3359⟩⟩,⟨⟨Z934,(R (R Z5225 u15 15) u79 79),Z934,Z934⟩,⟨Z1761,Z6126,Z1761,Z1761⟩,⟨Z2575,Z6992,Z2575,Z2575⟩,⟨Z3639,(R Z7690 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4124 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1197,Z5474,Z1197,Z1197⟩,⟨(R u39 Z1984 39),(R Z6466 u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2927 113),(R Z7153 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z298,Z4443,Z298,Z298⟩,⟨Z1408,Z5737,Z1408,Z1408⟩,⟨Z2231,(R Z6658 u116 116),Z2231,Z2231⟩,⟨(R (R (R Z3104 u108 108) u116 116) u128 128),Z7365,(R (R (R Z3104 u108 108) u116 116) u128 128),(R (R (R Z3104 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5072 u15 15) u79 79),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1534 93),Z6010,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6866 u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3454,(R Z7605 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z5248 u15 15) u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1821,Z6156,Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R Z7024 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3688,(R Z7734 u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4200 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1238 84),Z5522,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6514,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2985,Z7234,Z2985,Z2985⟩⟩,⟨⟨(R u8 Z363 8),Z4536,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u84 Z1448 84),(R Z5786 u60 60),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6719,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3207 u128 128),Z7503,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z5147,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1594 93),Z6052,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),Z6905,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3527,Z7643,Z3527,Z3527⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5268 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z6214,Z1837,Z1837⟩,⟨Z2743,Z7063,Z2743,Z2743⟩,⟨Z3738,(R Z7777 u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1139,(R (R Z5302 u15 15) u79 79),Z1139,Z1139⟩,⟨Z1936,Z6366,Z1936,Z1936⟩,⟨Z2785,Z7107,Z2785,Z2785⟩⟩,⟨⟨Z194,(R (R Z4245 u15 15) u79 79),Z194,Z194⟩,⟨Z1323,Z5576,Z1323,Z1323⟩,⟨Z2151,Z6570,Z2151,Z2151⟩,⟨Z3026,Z7320,Z3026,Z3026⟩⟩,⟨⟨(R Z483 u12 12),Z4655,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1490 93),Z5883,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6770,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3322,Z7541,Z3322,Z3322⟩⟩,⟨⟨Z883,(R (R Z5211 u15 15) u79 79),Z883,Z883⟩,⟨Z1733,Z6092,Z1733,Z1733⟩,⟨(R u49 Z2528 49),Z6966,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3595,Z7665,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1177,Z5454,Z1177,Z1177⟩,⟨Z1963,Z6434,Z1963,Z1963⟩,⟨(R u120 Z2876 120),Z7135,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z272,Z4350,Z272,Z272⟩,⟨Z1360,(R Z5695 u60 60),Z1360,Z1360⟩,⟨Z2187,Z6610,Z2187,Z2187⟩,⟨Z3046,Z7339,Z3046,Z3046⟩⟩,⟨⟨(R Z536 u12 12),Z4731,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1506 29),Z5986,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),(R Z6842 u116 116),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3395,Z7589,Z3395,Z3395⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5232 u15 15) u60 60) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u39 Z1770 39),Z6132,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2579 49),Z6996,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3649,(R Z7698 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,⟨Z1201,Z5479,Z1201,Z1201⟩,⟨(R u39 Z1994 39),Z6474,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u113 Z2939 113),Z7176,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u39 Z316 39),Z4467,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1413,(R Z5744 u60 60),Z1413,Z1413⟩,⟨Z2235,Z6674,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7375,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5096,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1553,Z6018,Z1553,Z1553⟩,⟨(R u109 Z2411 109),Z6876,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3488,Z7609,Z3488,Z3488⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z5253 u15 15) u79 79),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1825,Z6186,Z1825,Z1825⟩,⟨(R (R Z2651 u20 20) u56 56),Z7040,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3712,(R Z7742 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4210 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,Z5532,Z1254,Z1254⟩,⟨(R u8 Z2048 8),Z6528,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2989,Z7248,Z2989,Z2989⟩⟩,⟨⟨(R u8 Z372 8),Z4547,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1452,(R Z5799 u60 60),Z1452,Z1452⟩,⟨(R u45 Z2303 45),(R Z6725 u116 116),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3216 64),Z7507,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u80 Z711 80),Z5155,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u64 Z1621 64),Z6056,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2509 113),Z6918,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3536,Z7647,Z3536,Z3536⟩⟩,⟨⟨(R u93 Z1088 93),(R (R (R Z5274 u15 15) u60 60) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1848,Z6246,Z1848,Z1848⟩,⟨(R Z2757 u56 56),Z7084,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3759,(R Z7784 u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1144,(R (R (R Z5310 u15 15) u60 60) u79 79),Z1144,Z1144⟩,⟨Z1945,Z6402,Z1945,Z1945⟩,⟨(R u39 Z2807 39),(R Z7111 u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4251 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1332,Z5586,Z1332,Z1332⟩,⟨Z2158,(R Z6578 u116 116),Z2158,Z2158⟩,⟨Z3031,(R Z7325 u108 108),Z3031,Z3031⟩⟩,⟨⟨Z491,Z4671,Z491,Z491⟩,⟨(R u93 Z1494 93),Z5956,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z6809,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3326,(R (R Z7546 u108 108) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z5216 u15 15) u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1737,Z6106,Z1737,Z1737⟩,⟨(R u49 Z2532 49),Z6974,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3616,(R Z7670 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,Z5459,Z1184,Z1184⟩,⟨Z1969,Z6450,Z1969,Z1969⟩,⟨(R u120 (R Z2889 u116 116) 120),Z7140,(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩⟩,⟨⟨Z290,Z4374,Z290,Z290⟩,⟨Z1370,Z5712,Z1370,Z1370⟩,⟨Z2197,(R (R Z6630 u108 108) u116 116),Z2197,Z2197⟩,⟨Z3050,(R Z7346 u108 108),Z3050,Z3050⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z5062 u15 15) u79 79),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1510 29),Z5994,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),(R Z6849 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3413,Z7593,Z3413,Z3413⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z5237 u15 15) u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1812 u103 103),Z6138,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),Z7004,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3672,(R Z7705 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4154,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u8 Z1215 8),Z5494,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u39 Z1999 39),Z6484,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2970 u60 60),Z7215,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4515,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5756,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R Z2239 u108 108),Z6682,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7383 u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5112 u60 60),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1564 29),Z6030,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u64 Z2447 64),Z6889,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3495,(R Z7618 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u84 Z1036 84),(R (R Z5258 u15 15) u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1829,Z6196,Z1829,Z1829⟩,⟨(R u49 Z2682 49),Z7045,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3725,(R Z7750 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4215 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R Z5539 u60 60),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6541 u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2994,(R Z7258 u108 108),Z2994,Z2994⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4554,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u84 (R u76 Z1456 76) 84),(R Z5814 u60 60),(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2313 109),Z6735,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3260 u128 128),Z7514,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z715,(R Z5162 u60 60),Z715,Z715⟩,⟨(R u80 Z1640 80),Z6064,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2513 113),Z6946,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3547,Z7652,Z3547,Z3547⟩⟩,⟨⟨Z1102,(R (R Z5279 u15 15) u79 79),Z1102,Z1102⟩,⟨(R (R Z1868 u108 108) u116 116),Z6260,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2768,(R Z7088 u108 108),Z2768,Z2768⟩,⟨Z3764,(R Z7798 u108 108),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29087 ok29087)
