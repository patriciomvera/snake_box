import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s22678 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 15033983072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106114751783085) (lf 123151745400872) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412305) (lf 7305793433487435923464) (lf 53331750412305) (lf 53331750412305)) (lf 1085498367650955440)) (node (node (lf 1122438) (lf 138546786926608) (lf 1122438) (lf 1122438)) (node (lf 135802505322647) (lf 1144031961552699464) (lf 135802505322647) (lf 135802505322647)) (node (lf 991329) (lf 114358739402766) (lf 991329) (lf 991329)) (lf 66528440393833)) (node (node (lf 1237015) (lf 98967589650476) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 738675561106538518) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 9002839861568947552294) (lf 1925351) (lf 1925351)) (lf 3309863)) (node (node (lf 1035927981531652258) (lf 17046683720) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 126457193447558) (lf 16846340214) (lf 126457193447558) (lf 126457193447558)) (lf 1925323) (lf 3309941))) (node (node (node (lf 1089541) (lf 138549404860456) (lf 1089541) (lf 1089541)) (node (lf 8929043885775664726162) (lf 1135001672419442732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16107962577) (lf 6051171644292049518604) (lf 16107962577) (lf 16107962577)) (lf 136905641320629)) (node (node (lf 112711552835723) (lf 5235081232) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639543) (lf 9150548947436481200212) (lf 8120639543) (lf 8120639543)) (node (lf 2056415) (lf 7674728321559367811092) (lf 2056415) (lf 2056415)) (lf 1040507)) (node (node (lf 3825377289) (lf 112161863598126) (lf 3825377289) (lf 3825377289)) (node (lf 4228309039) (lf 1130537657895387172) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 1044943977013116998) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 3154485291) (lf 117661971955796) (lf 3154485291) (lf 3154485291)) (node (lf 4899512329) (lf 6789041405042750504968) (lf 4899512329) (lf 4899512329)) (lf 16980418765) (lf 3539327))) (node (node (node (lf 13221666949) (lf 918839888039215168) (lf 13221666949) (lf 13221666949)) (node (lf 134702591025317) (lf 9298276001523035996206) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 1044931879969292300) (lf 121510330671253) (lf 121510330671253)) (lf 9298276040563618382004)) (node (node (lf 11678113926) (lf 10469572636) (lf 11678113926) (lf 11678113926)) (node (lf 136351858475188) (lf 828747552714588168) (lf 136351858475188) (lf 136351858475188)) (node (lf 6241755165) (lf 11812388886) (lf 6241755165) (lf 6241755165)) (lf 1148555360443678942)) (node (node (lf 8117414155484147122316) (lf 131953475846196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575609) (lf 138004682637422) (lf 12953575609) (lf 12953575609)) (node (lf 7986798663) (lf 127555697705016) (lf 7986798663) (lf 7986798663)) (lf 3162439)) (node (node (lf 11879686315) (lf 138554572243056) (lf 11879686315) (lf 11879686315)) (node (lf 12248998395249496195084) (lf 6051207670890045292552) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 69826438324303) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 11677319184) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855654) (lf 864791188845625398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 8560036925811680657422) (lf 122609976533143) (lf 122609976533143)) (lf 136905775440087)) (node (node (lf 3556941843) (lf 11543085096) (lf 3556941843) (lf 3556941843)) (node (lf 1564827) (lf 675618011243266062) (lf 1564827) (lf 1564827)) (node (lf 8523604055) (lf 6789149506826970382372) (lf 8523604055) (lf 8523604055)) (lf 3408145)) (node (node (lf 125906229502117) (lf 112163071557696) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 1130517868967493702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 130855843250256) (lf 66528037642313) (lf 66528037642313)) (lf 3375457)) (node (node (lf 11142328842320922066958) (lf 1135006070465789992) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535523106831) (lf 7674593206973476683784) (lf 44535523106831) (lf 44535523106831)) (lf 62129856913489) (lf 12080144436)))) (node (node (node (node (lf 1335429) (lf 16643981379) (lf 1335429) (lf 1335429)) (node (lf 105564995961004) (lf 1135023662652096552) (lf 105564995961004) (lf 105564995961004)) (node (lf 44535388905489) (lf 7674737322161552801800) (lf 44535388905489) (lf 44535388905489)) (lf 16443662515)) (node (node (lf 13624254603) (lf 94563234840592) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925142) (lf 9150548943038434689100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 6789077440436839301140) (lf 761883) (lf 761883)) (lf 8121032761)) (node (node (lf 100065692762246) (lf 112161729380396) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953559197) (lf 1130531059885998102) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 114360350015526) (lf 1990891) (lf 1990891)) (lf 3391789)) (node (node (lf 31338833174565) (lf 123158993305676) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 6051162634893771505672) (lf 57729259987013) (lf 57729259987013)) (lf 16980517099) (lf 3375485))) (node (node (node (lf 4630618117) (lf 819749694678155308) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864357) (lf 8265105209906579554348) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 7231763265011608305676) (lf 16309199059) (lf 16309199059)) (lf 139104933028069)) (node (node (lf 774704907278172292) (lf 1080976068271767568) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 66524279119913) (lf 9150666042126304673878) (lf 66524279119913) (lf 66524279119913)) (node (lf 1728667) (lf 9076897043945958047764) (lf 1728667) (lf 1728667)) (lf 2056427)) (node (node (lf 1261038683465875464) (lf 123156980039726) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953575599) (lf 138000521805862) (lf 12953575599) (lf 12953575599)) (node (lf 1876165) (lf 15570698344) (lf 1876165) (lf 1876165)) (lf 3473723)) (node (node (lf 11611234443) (lf 138552693194836) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 78074452492296) (lf 57729796874249) (lf 57729796874249)) (lf 1135039063198040268) (lf 10939072528))) (node (node (node (lf 1543577607) (lf 1135012670153392192) (lf 1543577607) (lf 1543577607)) (node (lf 6936804533563976614036) (lf 8264961099116549947444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 8560226075896518934540) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023543)) (node (node (lf 44531361882121) (lf 117658213859356) (lf 44531361882121) (lf 44531361882121)) (node (lf 499755) (lf 936833943771676680) (lf 499755) (lf 499755)) (node (lf 16980386013) (lf 101165136543766) (lf 16980386013) (lf 16980386013)) (lf 9408965512754617893054)) (node (node (lf 1835200) (lf 105565330604086) (lf 1835200) (lf 1835200)) (node (lf 12953526449) (lf 1130512370469748792) (lf 12953526449) (lf 12953526449)) (node (lf 16577798375) (lf 8560181070686570725444) (lf 16577798375) (lf 16577798375)) (lf 3391821)) (node (node (lf 97318390243469) (lf 139654889193596) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432139) (lf 7305586267904576503816) (lf 14027432139) (lf 14027432139)) (lf 140203907735783) (lf 810737553593761820))) (node (node (node (lf 13356032135) (lf 589840) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957927) (lf 9150548930943806783542) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 936845489046421518) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140204310421687)) (node (node (lf 46732801187861) (lf 12885426216) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056371) (lf 698140415546802196) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 11812503588) (lf 17114587351) (lf 17114587351)) (lf 3408153)) (node (node (lf 1026915284114751620) (lf 131954281152576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276964839618) (lf 16845946950) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 108807751488355205487820872) (lf 135255500439656) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3514795)) (node (node (lf 131403519221931) (lf 105557948629032) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364581849158054887438) (lf 882802293115224072) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1657386792662138960) (lf 589891)))) (node (node (node (node (lf 1335431) (lf 17046683715) (lf 1335431) (lf 1335431)) (node (lf 131954281685164) (lf 1117015860944044072) (lf 131954281685164) (lf 131954281685164)) (node (lf 62128917192777) (lf 108860778528776) (lf 62128917192777) (lf 62128917192777)) (lf 2007157)) (node (node (lf 1155085) (lf 95662746484752) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 9298167931624653324364) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 82473304375316) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905641238713)) (node (node (lf 117659959222406) (lf 123156845821996) (lf 117659959222406) (lf 117659959222406)) (node (lf 16980091061) (lf 747687708499165220) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 936849889374634040) (lf 1876069) (lf 1876069)) (lf 3522861)) (node (node (lf 57728185999399) (lf 139651667968076) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453641) (lf 7231754255613330292744) (lf 44535120453641) (lf 44535120453641)) (lf 16980467885) (lf 3473789))) (node (node (node (lf 9463472261) (lf 1144009973803499566) (lf 9463472261) (lf 9463472261)) (node (lf 93091568025198314593337380) (lf 963865983540903982) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 792714907673067532) (lf 1744981) (lf 1744981)) (lf 136905641205941)) (node (node (lf 918828892453707908) (lf 136347495546896) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120705081) (lf 698136016694919176) (lf 8120705081) (lf 8120705081)) (node (lf 6510321749) (lf 9076536757075279380502) (lf 6510321749) (lf 6510321749)) (lf 1711436586065559612)) (node (node (lf 1269899) (lf 139649654702126) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 1071947981182058534) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 8560172056890246201400) (lf 15369543845) (lf 15369543845)) (lf 3440961)) (node (node (lf 8633859947400709554314) (lf 136353804124246) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 792714907404632072) (lf 15772262603) (lf 15772262603)) (lf 1135035764260307116) (lf 105564055535632))) (node (node (node (lf 2617434119) (lf 10469212176) (lf 2617434119) (lf 2617434119)) (node (lf 9002857884217955877012) (lf 954862082686779444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 792714907807285262) (lf 1761367) (lf 1761367)) (lf 66528440148023)) (node (node (lf 1225023080250834952) (lf 138548935098396) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 94905178124558540946620442) (lf 1130537656016338952) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832803997) (lf 108861718052886) (lf 14832803997) (lf 14832803997)) (lf 3482023)) (node (node (lf 1368227) (lf 116560447045686) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 1130537659237564472) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 127556503011396) (lf 16040911047) (lf 16040911047)) (lf 3359055)) (node (node (lf 12684992677) (lf 95662746484776) (lf 12684992677) (lf 12684992677)) (node (lf 13758980237) (lf 82472499068936) (lf 13758980237) (lf 13758980237)) (lf 140203773452463) (lf 1080949679992627228))) (node (node (node (lf 2751602697) (lf 14362001424) (lf 2751602697) (lf 2751602697)) (node (lf 135802505339063) (lf 9150593972437638709312) (lf 135802505339063) (lf 135802505339063)) (node (lf 712789) (lf 8560117990604973473806) (lf 712789) (lf 712789)) (lf 140204310192311)) (node (node (lf 117108525670533) (lf 14227767336) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575925) (lf 138000521658388) (lf 4362575925) (lf 4362575925)) (node (lf 15101321425) (lf 114360215797796) (lf 15101321425) (lf 15101321425)) (lf 3440925)) (node (node (lf 30239724216359) (lf 13690830920) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 16846225512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136905372803301) (lf 3178857)) (node (node (lf 131403519221903) (lf 116553870278696) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523156041) (lf 11812274184) (lf 44535523156041) (lf 44535523156041)) (lf 16175194289) (lf 1335374)))) (node (node (node (node (lf 1597579) (lf 105564055535656) (lf 1597579) (lf 1597579)) (node (lf 12148170899) (lf 8264952087519248678956) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353741) (lf 9076842994153359736840) (lf 132506252353741) (lf 132506252353741)) (lf 68727329169461)) (node (node (lf 42334217707533) (lf 954862082686615568) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737953558569) (lf 1144031961552699470) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 7674674278363839266836) (lf 2056413) (lf 2056413)) (lf 1121531563521933496)) (node (node (lf 188437) (lf 139649520484396) (lf 188437) (lf 188437)) (node (lf 1564735) (lf 828752501791981604) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 891820490170613828) (lf 7852564549) (lf 7852564549)) (lf 3522863)) (node (node (lf 57727112224777) (lf 16107044942) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416069) (lf 8781280757807751200776) (lf 5436416069) (lf 5436416069)) (lf 16175112365) (lf 3383707))) (node (node (node (lf 10000375941) (lf 864791194952532022) (lf 10000375941) (lf 10000375941)) (node (lf 134702591025331) (lf 9371909855430677545006) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470319301) (lf 6789140486433576091660) (lf 134704470319301) (lf 134704470319301)) (lf 139104664330421)) (node (node (lf 95667109314694) (lf 1144050653250650128) (lf 95667109314694) (lf 95667109314694)) (node (lf 136902151184567) (lf 738675560167014408) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820749) (lf 91269531746326) (lf 6241820749) (lf 6241820749)) (lf 14093884496544902529086)) (node (node (lf 10478164998020038606868) (lf 12080234548) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1441187619047702584) (lf 101166881923128) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274567) (lf 108863999754296) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 1351104630041640972) (lf 136354475212896) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1679437) (lf 8559955857719852957704) (lf 1679437) (lf 1679437)) (lf 62129856897071) (lf 136347495456784))) (node (node (node (lf 10134560903) (lf 1134992876326060048) (lf 10134560903) (lf 10134560903)) (node (lf 65424767508519) (lf 8265105214304626065460) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667543) (lf 6789140487533087719438) (lf 7986667543) (lf 7986667543)) (lf 136905775538359)) (node (node (lf 12013723795) (lf 7896017197248293535772) (lf 12013723795) (lf 12013723795)) (node (lf 1548443) (lf 698136016963354636) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 130851950936086) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 29140078370853) (lf 136351656640566) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 1071964473856475204) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 127556637229126) (lf 15503777959) (lf 15503777959)) (lf 3473755)) (node (node (lf 61026049810471) (lf 954862082686615592) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832738501) (lf 90169080578056) (lf 14832738501) (lf 14832738501)) (lf 1144046262788374702) (lf 11543273516))) (node (node (node (lf 79791760605864921497911300) (lf 16912449552) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617327796375) (lf 1080980466318344264) (lf 100617327796375) (lf 100617327796375)) (node (lf 794709) (lf 7674737325460087685134) (lf 794709) (lf 794709)) (lf 9372063017957968232630)) (node (node (lf 954848892909928580) (lf 16643981352) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074925) (lf 1130531059751780372) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 936845490657034278) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 100617059360903) (lf 15033172040) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 15973179502) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 136355549880550) (lf 3375473)) (node (node (lf 8781442908838841073806) (lf 138546787188776) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412361) (lf 8560117987306438590472) (lf 53331750412361) (lf 53331750412361)) (lf 16175145169) (lf 14362632278))))) (node (node (node (node (node (lf 1106053) (lf 16107462768) (lf 1106053) (lf 1106053)) (node (lf 132503030849709) (lf 963886874261880872) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434513) (lf 7674728314962298044424) (lf 62127843434513) (lf 62127843434513)) (lf 7986913395)) (node (node (lf 1122436) (lf 139646432772112) (lf 1122436) (lf 1122436)) (node (lf 135801968320663) (lf 963882476215320652) (lf 135801968320663) (lf 135801968320663)) (node (lf 991305) (lf 127552879132686) (lf 991305) (lf 991305)) (lf 8121147509)) (node (node (lf 5838921751) (lf 100067101294636) (lf 5838921751) (lf 5838921751)) (node (lf 8389107741) (lf 138000521674774) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 101166210285606) (lf 1990887) (lf 1990887)) (lf 3326247)) (node (node (lf 1035923583015338118) (lf 13690847308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 5239505895649074839560) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1925291) (lf 3449251))) (node (node (node (lf 872488965) (lf 139648916504616) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 963864884029276204) (lf 1482805) (lf 1482805)) (node (lf 131956429430988) (lf 6124958620587021942796) (lf 131956429430988) (lf 131956429430988)) (lf 139104664576213)) (node (node (lf 95118293049477) (lf 123151745351696) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362543157) (lf 9371909876321398472788) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 8560226080294565445652) (lf 1826971) (lf 1826971)) (lf 2072827)) (node (node (lf 172041) (lf 11677581358) (lf 172041) (lf 172041)) (node (lf 8523341879) (lf 11007123492) (lf 8523341879) (lf 8523341879)) (node (lf 15638241477) (lf 13288996934) (lf 15638241477) (lf 15638241477)) (lf 3424567)) (node (node (lf 3020251147) (lf 123159530176596) (lf 3020251147) (lf 3020251147)) (node (lf 57729259970569) (lf 7231763262812585050120) (lf 57729259970569) (lf 57729259970569)) (lf 16980418733) (lf 89620666875920))) (node (node (node (lf 13221798021) (lf 105564055650368) (lf 13221798021) (lf 13221798021)) (node (lf 134702591025301) (lf 9372080992216517935150) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 11812306956) (lf 134704470204565) (lf 134704470204565)) (lf 9150688575524852891828)) (node (node (lf 9346855575561) (lf 112160655638556) (lf 9346855575561) (lf 9346855575561)) (node (lf 136352328261814) (lf 1130511267736879112) (lf 136352328261814) (lf 136352328261814)) (node (lf 8389369885) (lf 7305739397988488773654) (lf 8389369885) (lf 8389369885)) (lf 1148555360443678910)) (node (node (lf 15101075613) (lf 136351522422836) (lf 15101075613) (lf 15101075613)) (node (lf 12953575601) (lf 1441819) (lf 12953575601) (lf 12953575601)) (node (lf 7986798631) (lf 130854232637496) (lf 7986798631) (lf 7986798631)) (lf 3211591)) (node (node (lf 95119232770189) (lf 139654083887216) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249052440094493458444) (lf 6124994647185017716744) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 69826438094895) (lf 10469531676))) (node (node (node (lf 13355835527) (lf 12080021520) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 9150449851752004452406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 828759097989333006) (lf 135804116066455) (lf 135804116066455)) (lf 136905775440055)) (node (node (lf 3557007381) (lf 11677319208) (lf 3557007381) (lf 3557007381)) (node (lf 2056383) (lf 936833944174329870) (lf 2056383) (lf 2056383)) (node (lf 8523604047) (lf 91270471270436) (lf 8523604047) (lf 8523604047)) (lf 3457297)) (node (node (lf 125906229436549) (lf 12885540928) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 1044943975603830854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 134154378182736) (lf 66528037642281) (lf 66528037642281)) (lf 3408225)) (node (node (lf 11142328850567594852366) (lf 864791188308672552) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 61028331806735) (lf 8560036922513145774088) (lf 61028331806735) (lf 61028331806735)) (lf 1657386792662138960) (lf 12215148598)))) (node (node (node (node (lf 1597573) (lf 16912769148) (lf 1597573) (lf 1597573)) (node (lf 131953275027628) (lf 1008923970718318632) (lf 131953275027628) (lf 131953275027628)) (node (lf 62128917192781) (lf 8560181037701221892104) (lf 62128917192781) (lf 62128917192781)) (lf 16577880275)) (node (node (lf 11476787339) (lf 1135001672419213328) (lf 11476787339) (lf 11476787339)) (node (lf 9076626847213796245654) (lf 9371909871923351961676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 7674521155976508391444) (lf 778315) (lf 778315)) (lf 136905775554793)) (node (node (lf 117657878806662) (lf 11543363628) (lf 117657878806662) (lf 117657878806662)) (node (lf 16980123837) (lf 1130537656955863062) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 127554489745446) (lf 1925283) (lf 1925283)) (lf 3440941)) (node (node (lf 22542605918217) (lf 131955086458956) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 6124949611188743929864) (lf 40136939708425) (lf 40136939708425)) (lf 16175161549) (lf 3391869))) (node (node (node (lf 2483200005) (lf 864785697394393132) (lf 2483200005) (lf 2483200005)) (node (lf 64325255864341) (lf 9150548925446248644652) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 7305550241306580729868) (lf 16309215443) (lf 16309215443)) (lf 139104933028053)) (node (node (lf 918820095354028164) (lf 1135019264605519888) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8120639541) (lf 9372026971011221946454) (lf 8120639541) (lf 8120639541)) (node (lf 2056395) (lf 792723704437309462) (lf 2056395) (lf 2056395)) (lf 2072701)) (node (node (lf 237595) (lf 131953073193006) (lf 237595) (lf 237595)) (node (lf 17114341567) (lf 828753601303609382) (lf 17114341567) (lf 17114341567)) (node (lf 1876133) (lf 15973351534) (lf 1876133) (lf 1876133)) (lf 3350935)) (node (node (lf 15772000427) (lf 139652204838996) (lf 15772000427) (lf 15772000427)) (node (lf 7047028745) (lf 5534689829625983565832) (lf 7047028745) (lf 7047028745)) (lf 1135039063198040236) (lf 94562496643088))) (node (node (node (lf 2617319431) (lf 5235081283) (lf 2617319431) (lf 2617319431)) (node (lf 9002857885867424759972) (lf 9150404814656219037748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 114358605185036) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 69827109511283)) (node (node (lf 1224988445433233416) (lf 123155772080156) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516147) (lf 1130517864806744072) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 107762206408726) (lf 15101304989) (lf 15101304989)) (lf 3293443)) (node (node (lf 303139) (lf 12214403126) (lf 303139) (lf 303139)) (node (lf 869299194305118384) (lf 1044936279022436408) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257863) (lf 108864805060676) (lf 15638257863) (lf 15638257863)) (lf 3457357)) (node (node (lf 11879686309) (lf 94562832187432) (lf 11879686309) (lf 11879686309)) (node (lf 114912724082829) (lf 7674521149379438624776) (lf 114912724082829) (lf 114912724082829)) (lf 132507192058031) (lf 864780749122306076))) (node (node (node (lf 1122313) (lf 13690830864) (lf 1122313) (lf 1122313)) (node (lf 101717107957911) (lf 9150593966940080570422) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108003719927611542) (lf 1044931880103510030) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 135805995245751)) (node (node (lf 99516339626131) (lf 589864) (lf 99516339626131) (lf 99516339626131)) (node (lf 1400987) (lf 1130485979774369812) (lf 1400987) (lf 1400987)) (node (lf 139653010940118) (lf 9002839860469435924516) (lf 139653010940118) (lf 139653010940118)) (lf 3424537)) (node (node (lf 1026919682161262724) (lf 136352327729216) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 954875284410613892) (lf 1044949473161969744) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108807456308923179341512744) (lf 135256305746036) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539297)) (node (node (lf 105015240155303) (lf 1008911876090232872) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465358) (lf 891809492369981448) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 202317723664464) (lf 1597512)))) (node (node (node (node (lf 1597575) (lf 94568939094056) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 1135030259721961512) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 8560226073697495678984) (lf 53331750363153) (lf 53331750363153)) (lf 68727597867093)) (node (node (lf 24740152582155) (lf 1080959575597105168) (lf 24740152582155) (lf 24740152582155)) (node (lf 35737953558581) (lf 963886874261880910) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 9002758786880050085908) (lf 1827037) (lf 1827037)) (lf 136905708437736)) (node (node (lf 963870385950048390) (lf 131952938975276) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12684992669) (lf 96768029392923) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 1044936280431722552) (lf 7852597349) (lf 7852597349)) (lf 3359023)) (node (node (lf 57727112241161) (lf 14227767374) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028807) (lf 7305541231908302716936) (lf 7047028807) (lf 7047028807)) (lf 15772262573) (lf 3506557))) (node (node (node (lf 10000343173) (lf 819754099167117364) (lf 10000343173) (lf 10000343173)) (node (lf 93091568025198314593337364) (lf 1008901980485697582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852433477) (lf 6789068428839538032652) (lf 7852433477) (lf 7852433477)) (lf 136905641074869)) (node (node (lf 1171471) (lf 138546787237904) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 1130481580922486792) (lf 8120639529) (lf 8120639529)) (node (lf 6510321741) (lf 90170020102166) (lf 6510321741) (lf 6510321741)) (lf 16980549821)) (node (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 11141341222) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 9002893914660080746552) (lf 1892455) (lf 1892455)) (lf 3473729)) (node (node (lf 1417261) (lf 138552827412566) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 6789068426640514777096) (lf 13758980235) (lf 13758980235)) (lf 1135039062795190444) (lf 4832387088))) (node (node (node (lf 4764917767) (lf 810733698323546128) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424645268) (lf 1008905279020531764) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151175) (lf 792716007318929422) (lf 5839151175) (lf 5839151175)) (lf 69826975031351)) (node (node (lf 10134659219) (lf 139648446742556) (lf 10134659219) (lf 10134659219)) (node (lf 1564861) (lf 9127026696) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 9076734915458884042774) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 1400995) (lf 117659958689846) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 12349300792) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 8560226107782356140102) (lf 16040911015) (lf 16040911015)) (lf 3457359)) (node (node (lf 11611185293) (lf 819754091852234792) (lf 11611185293) (lf 11611185293)) (node (lf 14027432133) (lf 6125057697579801018376) (lf 14027432133) (lf 14027432133)) (lf 1144046262788374758) (lf 1134996726765027356))) (node (node (node (lf 4899086345) (lf 15033171984) (lf 4899086345) (lf 4899086345)) (node (lf 101717107859607) (lf 1080976068271767624) (lf 101717107859607) (lf 101717107859607)) (node (lf 794711) (lf 101164599672846) (lf 794711) (lf 794711)) (lf 135805189939383)) (node (node (lf 117110136348821) (lf 14362001448) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575917) (lf 828747553519894548) (lf 4362575917) (lf 4362575917)) (node (lf 15101305041) (lf 127554355527716) (lf 15101305041) (lf 15101305041)) (lf 3473693)) (node (node (lf 88859811084653856798556166) (lf 639048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1099009161364930670) (lf 1630279) (lf 1630279)) (lf 1117024664621465828) (lf 3211625)) (node (node (lf 96218744414351) (lf 117653516124200) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412365) (lf 7231952413996934955016) (lf 53331750412365) (lf 53331750412365)) (lf 132507192074449) (lf 639043)))) (node (node (node (node (lf 1335443) (lf 10939334696) (lf 1335443) (lf 1335443)) (node (lf 16308936883) (lf 8264961094718503436332) (lf 16308936883) (lf 16308936883)) (node (lf 15034097868) (lf 127552476479496) (lf 15034097868) (lf 15034097868)) (lf 112434528969722038816768052)) (node (node (lf 42334217805837) (lf 1116992771199516688) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362543159) (lf 1080987063388209230) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 8781478922788425629716) (lf 1810587) (lf 1810587)) (lf 136905708339384)) (node (node (lf 3825393673) (lf 98967723868206) (lf 3825393673) (lf 3825393673)) (node (lf 4362592311) (lf 1130504672546062372) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 1044942877501489220) (lf 7852564517) (lf 7852564517)) (lf 3391797)) (node (node (lf 57728185999369) (lf 16643981390) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 6051171642093026263048) (lf 57729796874309) (lf 57729796874309)) (lf 16980517069) (lf 3408255))) (node (node (node (lf 11074117765) (lf 918834390481076278) (lf 11074117765) (lf 11074117765)) (node (lf 99517816152213) (lf 8855446057362144362542) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 792724803277864972) (lf 117112149942421) (lf 117112149942421)) (lf 134705544077493)) (node (node (lf 9597698182) (lf 1144052852273938448) (lf 9597698182) (lf 9597698182)) (node (lf 136902151184565) (lf 747682759421771784) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389369941) (lf 828759098526203926) (lf 8389369941) (lf 8389369941)) (lf 14093884496544902398014)) (node (node (lf 10478164998020038606860) (lf 116560312827956) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 175926223028284) (lf 138001058758712) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274535) (lf 8560226100085774745656) (lf 7047274535) (lf 7047274535)) (lf 3178821)) (node (node (lf 1351112876580225036) (lf 138553498501216) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 44535388872717) (lf 8781316786604770230280) (lf 44535388872717) (lf 44535388872717)) (lf 69826572574799) (lf 138549404860432))) (node (node (node (lf 11208302727) (lf 1144000075715018768) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508503) (lf 9150548929844295155764) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 8560027918612425900046) (lf 65426780905495) (lf 65426780905495)) (lf 140204444672231)) (node (node (lf 14161207443) (lf 918820090991411228) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 138000521592844) (lf 2056381) (lf 2056381)) (node (lf 6510338127) (lf 9076897045045469675542) (lf 6510338127) (lf 6510338127)) (lf 3195149)) (node (node (lf 88255274378863047984037892) (lf 138550679928886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 1130537660042870852) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 9076870049835984470086) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490139)) (node (node (lf 61026049777679) (lf 963869282075574312) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758931085) (lf 792724803009429512) (lf 13758931085) (lf 13758931085)) (lf 1144046262788341934) (lf 11678277678))) (node (node (node (lf 9195012228) (lf 17046683664) (lf 9195012228) (lf 9195012228)) (node (lf 135801968418983) (lf 1135023662652096584) (lf 135801968418983) (lf 135801968418983)) (node (lf 696393) (lf 8560181040999756775438) (lf 696393) (lf 696393)) (lf 9372063017957162926262)) (node (node (lf 954862087519248530) (lf 16912449576) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094074909) (lf 1071941933398343700) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 1044931881714122790) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 127005875364007) (lf 16107044936) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044231) (lf 16846274670) (lf 127008023044231) (lf 127008023044231)) (lf 136355549880548) (lf 3408241)) (node (node (lf 8781505959783715651726) (lf 139646433034280) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434569) (lf 8781478916191355863048) (lf 62127843434569) (lf 62127843434569)) (lf 16175145137) (lf 14362001475))))) (node (node (node (node (node (lf 1138821) (lf 16107044931) (lf 1138821) (lf 1138821)) (node (lf 132504104607919) (lf 1008922871206674472) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750395977) (lf 8560172030501967134728) (lf 53331750395977) (lf 53331750395977)) (lf 16577896691)) (node (node (lf 9597722763) (lf 783720896249823248) (lf 9597722763) (lf 9597722763)) (node (lf 7010591510958326464662) (lf 1008918473160114252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 130851414065166) (lf 778333) (lf 778333)) (lf 8121147497)) (node (node (lf 118209782145171) (lf 105564659515436) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 1130504671606538262) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 108862791794726) (lf 1892547) (lf 1892547)) (lf 3408169)) (node (node (lf 1035927981061849222) (lf 116561923440716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 5460866824533992112136) (lf 44535120453701) (lf 44535120453701)) (lf 16040943819) (lf 3187075))) (node (node (node (lf 2483101701) (lf 810742495423397932) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412517) (lf 1008900880974069804) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 792711609138135052) (lf 1728595) (lf 1728595)) (lf 139104664576181)) (node (node (lf 112710479093893) (lf 131948912115728) (lf 112710479093893) (lf 112710479093893)) (node (lf 66524816023605) (lf 8855446079352376918102) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728715) (lf 114359142055956) (lf 1728715) (lf 1728715)) (lf 2089211)) (node (node (lf 466965) (lf 116559910174766) (lf 466965) (lf 466965)) (node (lf 8523341871) (lf 16845668388) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 1044949474571255888) (lf 15638241445) (lf 15638241445)) (lf 3359035)) (node (node (lf 3154468875) (lf 131955623329876) (lf 3154468875) (lf 3154468875)) (node (lf 7047094345) (lf 7305550239107557474312) (lf 7047094345) (lf 7047094345)) (lf 15369609389) (lf 1335312))) (node (node (node (lf 7231862348606289805445) (lf 1080969474624847936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915996881045) (lf 7084369478396991160372) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364932) (lf 101164465455116) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9298262528114529304756)) (node (node (lf 44531361898509) (lf 10469621788) (lf 44531361898509) (lf 44531361898509)) (node (lf 136352328261812) (lf 891797947497889800) (lf 136352328261812) (lf 136352328261812)) (node (lf 15101305045) (lf 7674674279463350894614) (lf 15101305045) (lf 15101305045)) (lf 1148555360443547838)) (node (node (lf 1573020) (lf 138550545711156) (lf 1573020) (lf 1573020)) (node (lf 12953559225) (lf 1441947) (lf 12953559225) (lf 12953559225)) (node (lf 6912794663) (lf 134152767569976) (lf 6912794663) (lf 6912794663)) (lf 3293511)) (node (node (lf 11611234469) (lf 138555109113976) (lf 11611234469) (lf 11611234469)) (node (lf 12249052440094493409292) (lf 6789077433839769534472) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 140203907735787) (lf 89620666974236))) (node (node (node (lf 11208417415) (lf 12214255632) (lf 11208417415) (lf 11208417415)) (node (lf 93696104703966975552176150) (lf 963870381587365942) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568553951430) (lf 882802293517877262) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905775308983)) (node (node (lf 5704491029) (lf 12080021544) (lf 5704491029) (lf 5704491029)) (node (lf 1466539) (lf 10403037198) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 828759099465728036) (lf 15101321431) (lf 15101321431)) (lf 3490065)) (node (node (lf 810742502000967812) (lf 116561118134336) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377247941) (lf 1130531063107223622) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129453998121) (lf 135253889826896) (lf 62129453998121) (lf 62129453998121)) (lf 3473761)) (node (node (lf 97318524510375) (lf 963870381587218472) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028197523471) (lf 91268592222216) (lf 61028197523471) (lf 61028197523471)) (lf 1657386792662138960) (lf 12886237248)))) (node (node (node (node (lf 1138823) (lf 16912449603) (lf 1138823) (lf 1138823)) (node (lf 1080969475564880044) (lf 1117010363385823272) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750395921) (lf 8781541966586139164680) (lf 53331750395921) (lf 53331750395921)) (lf 16577880243)) (node (node (lf 13624270987) (lf 1144008871808172048) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 8855446073854818779212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 8559964871516177481748) (lf 778267) (lf 778267)) (lf 136905775554745)) (node (node (lf 117659959222418) (lf 116559775957036) (lf 117659959222418) (lf 117659959222418)) (node (lf 12685058221) (lf 10403102742) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 130853024677926) (lf 1990819) (lf 1990819)) (lf 3457325)) (node (node (lf 57727112241189) (lf 136353133035596) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436416071) (lf 792710509358055432) (lf 5436416071) (lf 5436416071)) (lf 16175161517) (lf 3416479))) (node (node (node (lf 4630683653) (lf 918828892922937388) (lf 4630683653) (lf 4630683653)) (node (lf 64324987297813) (lf 8855446056262632734764) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 8559928838321111941132) (lf 14430134419) (lf 14430134419)) (lf 139104933028021)) (node (node (lf 918828891447050372) (lf 1144026463994478608) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362543145) (lf 698134917183275016) (lf 4362543145) (lf 4362543145)) (node (lf 1663131) (lf 6789140491931134230550) (lf 1663131) (lf 1663131)) (lf 1711436586065756220)) (node (node (lf 1286299) (lf 136351119769646) (lf 1286299) (lf 1286299)) (node (lf 12819292335) (lf 1130504672680280102) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 16376004724) (lf 16443547845) (lf 16443547845)) (lf 3375425)) (node (node (lf 11745452171) (lf 123159664394326) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 6051198663690790535176) (lf 5302231115) (lf 5302231115)) (lf 1080992568731861164) (lf 98966985670672))) (node (node (node (lf 4764803079) (lf 131948912115779) (lf 4764803079) (lf 4764803079)) (node (lf 9002857885867424759956) (lf 8265006135112823734324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 127552744914956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69827109511255)) (node (node (lf 1225023080250851340) (lf 131951865233436) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 516139) (lf 1044920334828765192) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 7674737329858134196246) (lf 14832804045) (lf 14832804045)) (lf 3318163)) (node (node (lf 319523) (lf 112162400469046) (lf 319523) (lf 319523)) (node (lf 565315) (lf 1130531062167699512) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 8560226106682844512324) (lf 15638257831) (lf 15638257831)) (lf 3490125)) (node (node (lf 12685025453) (lf 1008900880973791272) (lf 12685025453) (lf 12685025453)) (node (lf 13758980293) (lf 8559964864919107715080) (lf 13758980293) (lf 13758980293)) (lf 140203907735727) (lf 918823944650850332))) (node (node (node (lf 1140924423) (lf 638992) (lf 1140924423) (lf 1140924423)) (node (lf 135802102669491) (lf 9371954895824997842998) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553853078) (lf 1071953477867782158) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 140204310323415)) (node (node (lf 117108525670547) (lf 13690830888) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056363) (lf 1130493676355878932) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 101166076067876) (lf 1843297) (lf 1843297)) (lf 3375389)) (node (node (lf 8412526040113556504708) (lf 138551351017536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 16846028880) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 108807751456828358694338600) (lf 3195235)) (node (node (lf 97318524477583) (lf 1116998268757737512) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929432590) (lf 936845488643768328) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16175194345) (lf 13691543628)))) (node (node (node (node (lf 1204363) (lf 98966985670696) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 1135043453861691432) (lf 3691421747) (lf 3691421747)) (node (lf 62127843385361) (lf 8781587002582412951560) (lf 62127843385361) (lf 62127843385361)) (lf 68727597867061)) (node (node (lf 24740957921293) (lf 1135002771930857488) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655861) (lf 1008923970718318670) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 828759098391986196) (lf 1810643) (lf 1810643)) (lf 1121531563521933496)) (node (node (lf 1543675913) (lf 136350985551916) (lf 1543675913) (lf 1543675913)) (node (lf 16980091053) (lf 96768030367780) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 1107986675215024184) (lf 7047258181) (lf 7047258181)) (lf 3408175)) (node (node (lf 31338833158153) (lf 14362001486) (lf 31338833158153) (lf 31338833158153)) (node (lf 4899528713) (lf 7674476113383164837896) (lf 4899528713) (lf 4899528713)) (lf 16980517093) (lf 3539325))) (node (node (node (lf 11074084997) (lf 864790095440904244) (lf 11074084997) (lf 11074084997)) (node (lf 93091568025198314593222676) (lf 1116988373153202222) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5704818709) (lf 81373255860236) (lf 5704818709) (lf 5704818709)) (lf 139104664461525)) (node (node (lf 43433863553039) (lf 139646433083408) (lf 43433863553039) (lf 43433863553039)) (node (lf 106115288719541) (lf 698139315229851656) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 792724803948953622) (lf 8389402717) (lf 8389402717)) (lf 1139548161054572732)) (node (node (lf 10478020865789331144716) (lf 12080185396) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1441187619047702584) (lf 16845684774) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449944167) (lf 107764488110136) (lf 7449944167) (lf 7449944167)) (lf 3506497)) (node (node (lf 24741897609229) (lf 139652339056726) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 7231790284410349322248) (lf 15772246155) (lf 15772246155)) (lf 1957999) (lf 123156241842192))) (node (node (node (lf 4765048839) (lf 85766739034128) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 963869282075787316) (lf 1499191) (lf 1499191)) (node (lf 7986667591) (lf 7305586271203111387150) (lf 7986667591) (lf 7986667591)) (lf 140204444672243)) (node (node (lf 12013707411) (lf 774704902646890524) (lf 12013707411) (lf 12013707411)) (node (lf 1548467) (lf 10402988040) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 114359276273686) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 1466531) (lf 123157516910646) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 16845832248) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 9076734941847163109446) (lf 16577781959) (lf 16577781959)) (lf 3539279)) (node (node (lf 6936768500368374268044) (lf 864790088797028392) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 792723703497785352) (lf 114912724033677) (lf 114912724033677)) (lf 9372026984762366017710) (lf 1335336))) (node (node (node (lf 40134926016521) (lf 16107044880) (lf 40134926016521) (lf 40134926016521)) (node (lf 135802102669479) (lf 136347495546952) (lf 135802102669479) (lf 135802102669479)) (node (lf 712777) (lf 7305793436785970806798) (lf 712777) (lf 712777)) (lf 9372063017957968363734)) (node (node (lf 117110136283269) (lf 15033172008) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575901) (lf 1130504671472320532) (lf 4362575901) (lf 4362575901)) (node (lf 123709958095056) (lf 134151425392676) (lf 123709958095056) (lf 123709958095056)) (lf 3490077)) (node (node (lf 88859811120682653817520134) (lf 14227767368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 1108016360619688046) (lf 47834058006599) (lf 47834058006599)) (lf 131957033582820) (lf 3309929)) (node (node (lf 7010555477762724118670) (lf 131948912115752) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 7305739390291907379208) (lf 62127843434573) (lf 62127843434573)) (lf 132507192074417) (lf 14228414548)))) (node (node (node (node (lf 1597587) (lf 116559171977256) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 8265006130714777223212) (lf 12282388627) (lf 12282388627)) (node (lf 16107839692) (lf 130851011411976) (lf 16107839692) (lf 16107839692)) (lf 139104933028083)) (node (node (lf 81000834017453136196747268) (lf 1144014369366392848) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3825655849) (lf 8265105231896812109908) (lf 3825655849) (lf 3825655849)) (node (lf 1827027) (lf 9002839851673342902292) (lf 1827027) (lf 1827027)) (lf 136905574121656)) (node (node (lf 188425) (lf 105564793733166) (lf 188425) (lf 188425)) (node (lf 4362592303) (lf 1044925283906158628) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 13154779204) (lf 6778560549) (lf 6778560549)) (lf 3424565)) (node (node (lf 10920940896786378424328) (lf 16912449614) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535120437257) (lf 6124958618387998687240) (lf 44535120437257) (lf 44535120437257)) (lf 16980517037) (lf 3441023))) (node (node (node (lf 13221601413) (lf 1116992774085738550) (lf 13221601413) (lf 13221601413)) (node (lf 134702322573461) (lf 9150593962542034059310) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319253) (lf 828759097855115276) (lf 134704470319253) (lf 134704470319253)) (lf 9298276040563618513108)) (node (node (lf 95667109314694) (lf 94568469331996) (lf 95667109314694) (lf 95667109314694)) (node (lf 105565532897460) (lf 96767426232328) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820701) (lf 891809493309505558) (lf 6241820701) (lf 6241820701)) (lf 14093884496544365527102)) (node (node (lf 10537312397) (lf 117659824472116) (lf 10537312397) (lf 10537312397)) (node (lf 175926223028280) (lf 138001864065092) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449927751) (lf 114361557975096) (lf 7449927751) (lf 7449927751)) (lf 3195205)) (node (node (lf 1351112876580175884) (lf 139653010145376) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 12249052440094493458500) (lf 9002677715489687502856) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 69826572574767) (lf 138546787147792))) (node (node (node (lf 13355786375) (lf 327696) (lf 13355786375) (lf 13355786375)) (node (lf 65424633258023) (lf 8855446060660679245876) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 792724803412082702) (lf 118211661586583) (lf 118211661586583)) (lf 140204444672215)) (node (node (lf 7748434236364146507923) (lf 954848888547246108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 936833944040112140) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 135249997512726) (lf 8523620447) (lf 8523620447)) (lf 3326223)) (node (node (lf 88255274414891845003001860) (lf 139650191573046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 13153894427) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 9076897071433748742214) (lf 1908841) (lf 1908841)) (lf 3539291)) (node (node (lf 11142112669538808283150) (lf 1008905279020367912) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8117504253868195217548) (lf 6789149491433807593480) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1144045712696983726) (lf 11677491246))) (node (node (node (lf 9195012228) (lf 95660598951952) (lf 9195012228) (lf 9195012228)) (node (lf 135801968418967) (lf 1117010363385823304) (lf 135801968418967) (lf 135801968418967)) (node (lf 991317) (lf 8560226076996030562318) (lf 991317) (lf 991317)) (lf 9372058511608756486326)) (node (node (lf 954862087049461892) (lf 17046683688) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107765) (lf 1130537656821645332) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 1107982276497424422) (lf 1990885) (lf 1990885)) (lf 3162407)) (node (node (lf 127005338427527) (lf 16643981384) (lf 127005338427527) (lf 127005338427527)) (node (lf 126458200121538) (lf 1130538762775740532) (lf 126458200121538) (lf 126458200121538)) (lf 1925227) (lf 3457393)) (node (node (lf 8781505959783715618958) (lf 963882476215304232) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523123217) (lf 9002839845076273135624) (lf 44535523123217) (lf 44535523123217)) (lf 16174948529) (lf 15033720928))))) (node (node (node (node (node (lf 1204357) (lf 16644333688) (lf 1204357) (lf 1204357)) (node (lf 132504104607917) (lf 1117009263874179112) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418185) (lf 107761266884616) (lf 62127843418185) (lf 62127843418185)) (lf 16443662547)) (node (node (lf 11476770955) (lf 94562832187408) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925158) (lf 8265105227498765598796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 792716007721582612) (lf 761931) (lf 761931)) (lf 8121131113)) (node (node (lf 118209782145159) (lf 11543314476) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559213) (lf 1130511268676403222) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 8560226090190170095654) (lf 1892515) (lf 1892515)) (lf 3375405)) (node (node (lf 8486322024707295297670) (lf 117661435084876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528773) (lf 5534653800828964536328) (lf 4899528773) (lf 4899528773)) (lf 16040943787) (lf 3219847))) (node (node (node (lf 4630585349) (lf 819749701120606252) (lf 4630585349) (lf 4630585349)) (node (lf 31339638464533) (lf 8265096202707324796972) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 6789041407241773760524) (lf 14430150867) (lf 14430150867)) (lf 134706483601589)) (node (node (lf 112711552966797) (lf 138546787188752) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639465) (lf 9150593984532266614870) (lf 3825639465) (lf 3825639465)) (node (lf 2056403) (lf 130851816718356) (lf 2056403) (lf 2056403)) (lf 2056435)) (node (node (lf 466953) (lf 117659421818926) (lf 466953) (lf 466953)) (node (lf 12953575607) (lf 96768164585510) (lf 12953575607) (lf 12953575607)) (node (lf 2007269) (lf 13960085584) (lf 2007269) (lf 2007269)) (lf 3391803)) (node (node (lf 11745468587) (lf 136353669906516) (lf 11745468587) (lf 11745468587)) (node (lf 5436416009) (lf 8559928836122088685576) (lf 5436416009) (lf 5436416009)) (lf 16980222125) (lf 548880))) (node (node (node (lf 1006706695) (lf 1116998271643877440) (lf 1006706695) (lf 1006706695)) (node (lf 134702322458773) (lf 7896026217641687826484) (lf 134702322458773) (lf 134702322458773)) (node (lf 990909030104334484) (lf 7674737324360576057356) (lf 990909030104334484) (lf 990909030104334484)) (lf 9298276040562678857908)) (node (node (lf 44531361898505) (lf 116558702215196) (lf 44531361898505) (lf 44531361898505)) (node (lf 516157) (lf 1130512367248523272) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 9076626829067826954262) (lf 15101305037) (lf 15101305037)) (lf 1148555359906676926)) (node (node (lf 1835164) (lf 139650057355316) (lf 1835164) (lf 1835164)) (node (lf 12953559217) (lf 2056368) (lf 12953559217) (lf 12953559217)) (node (lf 16040927463) (lf 7674737355146901635140) (lf 16040927463) (lf 16040927463)) (lf 3342663)) (node (node (lf 11611234445) (lf 139654620758136) (lf 11611234445) (lf 11611234445)) (node (lf 114912724082885) (lf 7231799291609604079624) (lf 114912724082885) (lf 114912724082885)) (lf 132507192090799) (lf 774708756574732316))) (node (node (node (lf 13355901063) (lf 12885426192) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407757334) (lf 1144014369366540342) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917328870719638) (lf 891809492772634638) (lf 999917328870719638) (lf 999917328870719638)) (lf 140204310421719)) (node (node (lf 5704687637) (lf 12214255656) (lf 5704687637) (lf 5704687637)) (node (lf 1466523) (lf 16845488142) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 1044931881579905060) (lf 17114603743) (lf 17114603743)) (lf 3522833)) (node (node (lf 1026919682631049378) (lf 117660629778496) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747289221) (lf 13288128539) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500509225) (lf 134155988795496) (lf 66527500509225) (lf 66527500509225)) (lf 3490145)) (node (node (lf 97318524510351) (lf 1008906378532012072) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465414) (lf 828759097586679816) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 202317723713616) (lf 12885450816)))) (node (node (node (node (lf 1204359) (lf 17046986878) (lf 1204359) (lf 1204359)) (node (lf 131954281685166) (lf 1080987063388209192) (lf 131954281685166) (lf 131954281685166)) (node (lf 62127843418129) (lf 9076689871766028861448) (lf 62127843418129) (lf 62127843418129)) (lf 9224480056519836713138)) (node (node (lf 7453250302387237781643) (lf 918829986595848208) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653868811560468630) (lf 9150593979034708475980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 614427) (lf 9002686729286012026900) (lf 614427) (lf 614427)) (lf 136905775456441)) (node (node (lf 963870385950048390) (lf 117659287601196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058205) (lf 16845553686) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 135251071254566) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506477)) (node (node (lf 31338833174537) (lf 138552156323916) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874311) (lf 6789032397843495747592) (lf 57729796874311) (lf 57729796874311)) (lf 16980467917) (lf 3441021))) (node (node (node (lf 4630814725) (lf 963865988708352046) (lf 4630814725) (lf 4630814725)) (node (lf 93089501971846011145191444) (lf 8264961095818015064110) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 5534689831825006821388) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905641205973)) (node (node (lf 918828892453707914) (lf 131948912164880) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 66524816023593) (lf 1130480481410842632) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956932425629850) (lf 7305649325995941199894) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14020088513050675216444)) (node (node (lf 1269907) (lf 138550143057966) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 1044926383417786406) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 7674728341350577111096) (lf 16443547813) (lf 16443547813)) (lf 3408193)) (node (node (lf 15772016811) (lf 131955757547606) (lf 15772016811) (lf 15772016811)) (node (lf 5167996939) (lf 6124985639985762959368) (lf 5167996939) (lf 5167996939)) (lf 1135039063197843628) (lf 98960543219728))) (node (node (node (lf 4764852231) (lf 1117024657037197379) (lf 4764852231) (lf 4764852231)) (node (lf 9002839869819446395028) (lf 9150449850652492824628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 135249326424076) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 69827109511223)) (node (node (lf 1225023080250851336) (lf 136349911810076) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 417835) (lf 1130531058946473992) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 9002902903167637831702) (lf 16980353237) (lf 16980353237)) (lf 3416479)) (node (node (lf 1351843) (lf 12214452278) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 1071957876786708536) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 114362363281476) (lf 16577847527) (lf 16577847527)) (lf 3539277)) (node (node (lf 11879686285) (lf 95662343831592) (lf 11879686285) (lf 11879686285)) (node (lf 112713566560397) (lf 9076473698983914684424) (lf 112713566560397) (lf 112713566560397)) (lf 140203773485231) (lf 954852741669879836))) (node (node (node (lf 1140924421) (lf 14227767312) (lf 1140924421) (lf 1140924421)) (node (lf 105015777091751) (lf 8855446067257749012544) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 11812323342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204310323383)) (node (node (lf 99516339626117) (lf 639016) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150015983770) (lf 747682760227078164) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 9076689887159191650340) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391773)) (node (node (lf 1368103) (lf 139650862661696) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 15570526312) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 136905372803303) (lf 3309923)) (node (node (lf 131403519221927) (lf 5235081256) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 1044931879700856840) (lf 1712209) (lf 1712209)) (lf 16175194321) (lf 13690830915)))) (node (node (node (node (lf 1335435) (lf 100066497314856) (lf 1335435) (lf 1335435)) (node (lf 12282405043) (lf 9371729710346070769708) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192721) (lf 114358336749576) (lf 62128917192721) (lf 62128917192721)) (lf 66528305913909)) (node (node (lf 42333143965709) (lf 1144009971319816208) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524279136309) (lf 1080981565829988430) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810635) (lf 11812372500) (lf 1810635) (lf 1810635)) (lf 136905708437688)) (node (node (lf 3825393685) (lf 138550008840236) (lf 3825393685) (lf 3825393685)) (node (lf 16980091037) (lf 138000521789476) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 12349472824) (lf 7047258149) (lf 7047258149)) (lf 3457327)) (node (node (lf 57728185999397) (lf 15033172046) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 8559919828922833928200) (lf 57729259986953) (lf 57729259986953)) (lf 16175112397) (lf 3359103))) (node (node (node (lf 13221568645) (lf 954862087988478004) (lf 13221568645) (lf 13221568645)) (node (lf 101716973740197) (lf 8855401021365870575662) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 792723703766220812) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461493)) (node (node (lf 9961593105863866925062) (lf 1135043453861691408) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 136901614297269) (lf 1130484879457419272) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321693) (lf 7305658333195195957270) (lf 6510321693) (lf 6510321693)) (lf 2089087)) (node (node (lf 10478164980977407000588) (lf 112162266251316) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047702584) (lf 101166881374235) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986815079) (lf 9076689898154307928120) (lf 7986815079) (lf 7986815079)) (lf 3522881)) (node (node (lf 1351112876580225060) (lf 131956428636256) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1053954476615417994) (lf 7674512142180183867400) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 69826572574823) (lf 131948912074768))) (node (node (node (lf 9597689991) (lf 954848888546885648) (lf 9597689991) (lf 9597689991)) (node (lf 31339772698647) (lf 1008905279020580916) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839052823) (lf 6125057700878335901710) (lf 5839052823) (lf 5839052823)) (lf 136905775538391)) (node (node (lf 14161191059) (lf 810733699665920028) (lf 14161191059) (lf 14161191059)) (node (lf 1548459) (lf 16845438984) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 127553416003606) (lf 16980353181) (lf 16980353181)) (lf 3383707)) (node (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 1130512371275055172) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 114362497499206) (lf 16577781927) (lf 16577781927)) (lf 3359067)) (node (node (lf 1433647) (lf 98960878764072) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 6789140484234552836104) (lf 14027432077) (lf 14027432077)) (lf 1080995317913796782) (lf 11544059948))) (node (node (node (lf 4899282953) (lf 16643981328) (lf 4899282953) (lf 4899282953)) (node (lf 135802102669463) (lf 963886874261880904) (lf 135802102669463) (lf 135802102669463)) (node (lf 991319) (lf 8560172033800502018062) (lf 991319) (lf 991319)) (lf 9372063017957968363702)) (node (node (lf 810733704834072708) (lf 16107044904) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389140541) (lf 1130511268542185492) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 828759099599945766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522845)) (node (node (lf 88859811120685952352403462) (lf 14362001480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 15972810779) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136355080093924) (lf 3342697)) (node (node (lf 8781505959783715651750) (lf 136347495497768) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523155985) (lf 7674674271766769500168) (lf 44535523155985) (lf 44535523155985)) (lf 132507191877809) (lf 14227767363)))) (node (node (node (node (lf 7158066364012550996100) (lf 131952334995496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308953267) (lf 918828887084433452) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430988) (lf 135249057988616) (lf 131956429430988) (lf 131956429430988)) (lf 136905641320661)) (node (node (lf 95118293049483) (lf 112155286896656) (lf 95118293049483) (lf 95118293049483)) (node (lf 66524279136297) (lf 8855401042256591503444) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827019) (lf 101165002326036) (lf 1827019) (lf 1827019)) (lf 1024123)) (node (node (lf 466967) (lf 11677532206) (lf 466967) (lf 466967)) (node (lf 8523358271) (lf 1071946881670430756) (lf 8523358271) (lf 8523358271)) (node (lf 1908965) (lf 936857585956028486) (lf 1908965) (lf 1908965)) (lf 3473717)) (node (node (lf 1400875) (lf 17046683726) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 792711608869699592) (lf 7047028805) (lf 7047028805)) (lf 16174915757) (lf 3473791))) (node (node (node (lf 11074183301) (lf 1144014371850010678) (lf 11074183301) (lf 11074183301)) (node (lf 101716973625493) (lf 9371954891426951331886) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 936845488912203788) (lf 134705007206597) (lf 134705007206597)) (lf 9298276040563618513076)) (node (node (lf 11678113930) (lf 95667980976156) (lf 11678113930) (lf 11678113930)) (node (lf 1116998273120780468) (lf 138000521560072) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8389369933) (lf 1107982275423682582) (lf 8389369933) (lf 8389369933)) (lf 140204310388959)) (node (node (lf 12684861589) (lf 123157382692916) (lf 12684861589) (lf 12684861589)) (node (lf 175926223011896) (lf 138004279984232) (lf 175926223011896) (lf 175926223011896)) (node (lf 7449927719) (lf 9003056044246666379320) (lf 7449927719) (lf 7449927719)) (lf 3293509)) (node (node (lf 97318390292645) (lf 136355548954736) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 81372987424776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129856700463) (lf 139646432993296))) (node (node (node (lf 10134610055) (lf 11543085072) (lf 10134610055) (lf 10134610055)) (node (lf 65424633159703) (lf 9150593965840568942644) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 6789149494732342476814) (lf 135804116164759) (lf 135804116164759)) (lf 140204444672183)) (node (node (lf 1220629) (lf 8855446047466539712540) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 10403020812) (lf 1564843) (lf 1564843)) (node (lf 6376054863) (lf 792724804888477732) (lf 6376054863) (lf 6376054863)) (lf 3375377)) (node (node (lf 99517413499013) (lf 12885491776) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 16845930564) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 66528037642343) (lf 127557308317776) (lf 66528037642343) (lf 66528037642343)) (lf 3318163)) (node (node (lf 11142328850567594852390) (lf 1116991671687872552) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 61028331806791) (lf 7305658325498614562824) (lf 61028331806791) (lf 61028331806791)) (lf 1974385) (lf 12080930868))) (node (node (node (lf 9195012228) (lf 136347495235600) (lf 9195012228) (lf 9195012228)) (node (lf 135802505322663) (lf 1135024762163740744) (lf 135802505322663) (lf 135802505322663)) (node (lf 794697) (lf 8781587005880947834894) (lf 794697) (lf 794697)) (lf 2039929)) (node (node (lf 954862087519248516) (lf 95669054717996) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094009373) (lf 16845537300) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 11812519974) (lf 1876131) (lf 1876131)) (lf 3211559)) (node (node (lf 819750800901554310) (lf 16912449608) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117661100425350) (lf 16846323828) (lf 117661100425350) (lf 117661100425350)) (lf 1958123) (lf 3482023)) (node (node (lf 8781505959233624260750) (lf 117653516173352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192783) (lf 101164197019656) (lf 62128917192783) (lf 62128917192783)) (lf 132506789224625) (lf 15033172035))))))
set_option maxRecDepth 524288 in
private def p22678 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11047274363869a0d8a758c14d02e9022e2c1808a9d5f030c03c418780ca054414181869d5b144c3438e549d57131427a4ea988ae0de2753c0631b8d3a062ab8e809d4b16042574ea3838e0bba6e1c0691b85380e26e8e029d4317d42ba4e9f9d1e15d274ec3330289186e28c84370c353a6e01b807c8e4b1e6439282d09d330d241084e97861a094274ac53d07ca0dda749c5090bad36f60a88dbc889f1994145444b88961254227436f86aa0dba748c03300f53a3e27d85d69d1b15242b94e8b894a127c2324e89806201f2742c355007a3a12743c13d028939be73787449d0b0f6c1b641e7827a00e4055408b83ce070404581b09c4b1954287427f84f609fc177476d8692083a39fc7870eda13da359c5a90b5a1acc712418582a20612366c6cd0e7d3a0e2bf85ac9d0309d40c24e7f8afe175a73ec5ed0a8e175a73dc45104aa043a73cc1af05dd39de013846c9ceb05342a281749ce715346fc4541869e150422a83789ce31cf43a14e6f8ebe1c02736c5090bb939ae3c2877088db0d3428c843306c511ae235849d08d9374e0348dd29cd3109c2344e678c0a14b42874e65886a0d8a37cc3550df1390e01c813d1c850e0612f8380851b0d240a2428b85160b741464e638a421a442bb4381829a0e02730c0070006042272fc00302150e0629d805102e90df61ab837c84a7018c1c0424f84a60b541274dbd80d236f2088c03100f60034056410d8222003c0864e5d8cbe10fa72dc14f00760592323c2b3055a293a320c0d301ed16ce32384fd0c8116be2d984fb0b5d396634f84bf013238640dd8e578f221c363bf870c8e231ce43884e558a7215b2729c1a103c53946298816c9c9f10ec25746cf88061b3a138c6050a5a18fa136c27104da0bba726c32d0509392e069810a98ff100c05a85bf18fd2a162018417081e2a126bfc1e30d4235fa724c0d301f9021604280b88cf7021405646798cf2140c33d41878aae061a1e2c3290789391e131879d0e471e0c3914e458cee19d414184669c8702140554e418852183a71fc085017538f60a981a9003d38ee008850e9c7315141bbc34f06ed38de1a7805506f138d60a885530a1d38ce2ec87709c632d441138afc9af31a7c6bc4e2f8a8e15ca530c2a105622982716c31d066d38ae17b86ac8f0b1e143a044ad893612b41ee415b8296056a356c69f0d5938a602c807c9c4f1a7c17e86ac8c0f1a9c3034361869a14541cd83609c4b070417746078c0e12ba711c515073e15b2710c1a7011602e270fc6390d6902c606980f8815f02bc00280b09c3b1a9427486710d8937b618e8dec9c3718d4311850e9c330c043584e178d4a0cac27386c50a9e0c2c264857f01fd38562738e10878b069c10081fa87830f0424383c49c2712fc6bc4e118d4a0cac3634e0f87fe16ec6b040ff8d461ad430285270a1d03ee07d800701fd020e0a780350a5e09040b540818106000c0404e0d80b20202705c04106d5382600a800f0175381e2c283b68707019c1c14e058d4a1954362849d0c1d380e27786bd0dd735d43b044638f061baa1c1c35708c615541c14e0186621b226ffc52306d137f629285749bf7145c0ad4df982a209cc0c2443f865e1b0a21cc439087e12ba6fbc1510a9a060a0f9c08b03e602e26fac10b002a02ea6f9c149099605126f8c21f05dd37be10b82869bd737ac05c4ded85ee0cea6f5c015021537a63c287709bcf0bcc6b846c98d4a1b223c0c427095d1b3636687809bcb11742574de38a62010c1b64de1802a02e237dc7870df5377e2a58dda82630354177408f8262023a6eec1eb03ca0bba1bfc35706fd376e1ab83809bb315442ac81f69ba70d5c6e94dd78176360600a81088ea736043a94dd58afe174a6e9c559070137462ab81849b9f03640844dcd81a604226e5c133028d3726284863e9b8f0d5c1c14dc59b7613ba6e1c3570ab20e0a6e0c1510ab2061a6dfc42708991d463cc87508e7b1e1c39e4dbd8ab20612384c78d0e1136ee6bb87629b731c743c186f08d871a943614db78e7a1e1c3b94db5826202ea6d9c61505fa1aba6d8c57f0b551e5e3cb85e69b5f1c743c1878e9b5b069c0fb457b89f219da2bcc57909f215ea6d5c5030a12174a6d4c1d505de055c10982309b4f1bd43c94da58a9e19da3cbc7970f321de23bec5e70da31b443be4d8985fe36226ccc2fb1b31368e1478da185ca07fa6cfc15302aa0bba6b8c6a10b7635c26cec5630bd1360e34f8d829b37001405d4d998d3e130c30a86ae9b0b0c6c6c24d978e5e1bbe3c686ee9b2b1b5c19b46e58e6a0334369c6d30dc9288617b82f314411c6e3c6871a9b270d641ad84ae9b2308541194d8f846e35ca6c6c0df0c2211226c5c3570aa2019c1c04d8989861ac26c3c2171ae7069c18682ee8f1704ac26181388daf35dc39746cf8d3e0c042f387790ef61b5c36787510f161ac42428d729b0b08541314d8389861aba37cc52d06dd176e37c85d98f0a1bf2060c5d90a02176a05fc0bf001a030239bc7a1066e1b5636a87368e331b5438c4d7f9afe1af26c0c77f0f3d35fe3cf87178efe1c5a389c7990e2535f6069801e9af7109c2244d798bce1ac43bd8d778f1a1e2a6bac7990f2d35ce24383ea9ae30c7c27186bd067635be3cb87990e591bd636986f48dc31bbc3c686e09adb0ffc19fc4db09dd0cf619f82c70679) (ReplayFast.packedGroup 6 0x197c362423182b206dc16782309f1f16f435c4f8d8a56059a7c5c1a103753e2625f86ae8ebf12fc3af4f878daa1d3a385c2f31f021cbc19b82cd059606ec119871d0e153e06384871b1f013e1630c8dae9f070eb41e14f8183760b3c1194f7f8c5a10ba741c5271d053df618f85bb0f2f138c3cb44f7926a18541194001800213da7bdc5990b1a143a7afc4e11ebd3de618f86ba9ec3138c7b04f378f2a3cda7bbc0b519093dd617e86190d5d3d1e3cb85e709163d1c3bd4f738b7a1af27b8c52906dd3dbe36b86b09edb13242174f6b9e4e0ef27b4c3ad077936be17e8daf0d5d3d9e296836c9ecb154c0c04f63831633ea7b0c5bb0d793d7e32686ba9ebb07547adc52b02d53d662b185ea9eaf1b442f44f55884e119a7a9c61104993d460b882609e9f193c5324f4d8b7a1e5a7a5c40f1b113d260338dcc8f2f1e5c35e4f478e920f0a7a2c55506f93d0e2e186bc9e83038c09c4daf9b5e08ca79fc6bd0ea60faa79ec42708893cee25d86130d5d3ce62718f329e6f184c6c14f358ca61aea799c3230c9e1aea798c2150e493ca679483be9e5f151c2ba4f2d8a9a060238cc7190ea91ba637481289e570f0c794c74b0de53c9e39587929e4b14bc0b34f23876e12ba790c75f01363c7e3c8874b07851ba637786e89e3b11242228f1b8082384a65bc5270c7e14242d44bdf807e05925e1c52502cd0146033837e80930124028805500a62f0a028c04917be01445e440498092012c0268cb69e33148c2ba4d7d80be35f26f0c0d50441011e02382ee8227017c6f081129e2f017c08542d183c61c5c1684f1589ce1b12750c0631d7910de21b8ea09d27140c7494f13807605a2786c5311e193c1e01f8f069e2318241104f0f807e14bc123816a9d5f00f41b5458783620bba023c5870361008e01180471d5d3c36021836e9e170f1c2574f098a461e0a72cc0411cb11e0e01e87828e530f0c3a587289e0f1494782c23f02d53c0e0338dde9e03152c1294eff8a9615d277ec21705113bee2ac81829df306fc1774ef7842e0cb41444ef5892611a2779c52502d13bc621a83629ddf00d47144eed88ae0e341bc4eeb8a6205aa774c5ff0ae93b9e29881689dcb00d40b24ee380ba377a770c03500f53b7e00a80fc9963115c6584e4f80a6393a76ec61d0a1d160e1a48148838f071c2c180869db70c9c1a54ed9842e092276bc1af0a1d3b5622183709da714042d44cef8b0e021e04381b0995f33bc65747398e7236dc2b44aa989022aa26d5c54f1b553b463198444955311cc5544ecf8a8e147c2f685729d9b147c2b94ecb8bea38ba764c1cf02213b1e27681469d5b13b40a44361898a111a014c02906c13a8628c83629d2b25dc3bbc10312951b7636e87769ceb00dc738c52306d915de2a4868f0aed39be01b805d00f9399e016846c996311546584deb843a0372672cdeb19c93996738837899df115c22c8cee9cb3110c37c4dd780ba375a722c3b3011d368e1968da29c3f147c2f685749c33016471480070215385e7378e4086c30eec1b04dfb9bf6381a709c52906d936ae6d586749bf71d1c38181729bd7339c0c88cde9baf152c6e346b38a4e1aca6d9c5571c89362634f8e129b0b0c0472c479980be37aa3c6c05f1bad1e1e18081ba8f070d54763477f87263ab23b7c5471d411da61aa8e668ecf052c6fd475f8d3e38623aec6a31c3d1d6e70b8e14827304ac09c415d8296057209dc12b027504d60958134826f04ac09b435f869a0d7a0bbc2931b0905360a6817686f30d3c1bc4173829a05ca35cc6a10d711aee35086ba8eb31a7c6c447578d3e36ca357c69f0d5d1ac634f86b08d7b1a8435e4739873e399237bc7390ded1b9e39c86e68d971da4365474d8ed21d9a395c7690e991b7639586dc80031d7c00047458ebe1d123a5c77f0e951b8e3bf86e28e3b1e0c38e43e18f1a0f823a4c78d0e911c9e3cc87268e431e6439046db8f0e1b6a27bc76f09ed12463ae84908e531d6424847278eae1242365c75b09210b4639482d087c31c9c16840018d9600021bbc54500aa0f841bb4e518aa20df2027c04f1d29390602a8e7484a70d5c1294e39829e3942705c6a71c81381e02a8e3886b30d647034dff86aa382a6fcc3551bfd1b1e0328df883e701840f940dd825e0372307c6a70c1d06c60a981b08d831a9436046c58d4a1b1235ac6a50d8d060e0a88182830305440c043b786b20eda0a0c12d028105b60a7816c82d7053c0b54167829e059a0b4c14f02d105fe0a8817e86d70d541b5437186aa0dc2217c6a30d6908860aa822086b70d6c2174165829e05926c1c3031b050db61aa836c86d30d541b4428380ca0a0a739c0651ce5022e0a9808a9c3b0cbc70e4dc180d237026f1c3551bc53b1e1ea836c9d8b0b9416f82869c67109c2324dd1873e38ca0bac53b029a37440ba4ec38aaa376a760c05d1bb539960168e649d7f017475ec5511bb53a162bf85a89bd3016c03d42818502042237ec5390dfa37a472a4e7b8a523a126c3c32d1b0d1d0602d8e808e071cac38146fd829a0d3c37e874102ea39ec1bc4ebb806638a275cc26905dd3ade02b807c9d6b01ec00280bc9c6700b47118db71cc93746719856c850705441418dd09beb01646fa4d9b9b3601ea759c15104ea155c0c04e8182a23a02732c34d0a2a3992754cd970669393e1a78ea88883)) (q (ReplayFast.packedGroup 6 0x1e1e3c38910a0af06840db503b814e40ea62fc72f06751b4e0b88c5e859f0334369870e83bb1c843898171053207720ecc2cf03b2098282acd770d613c9e3af8f272035029607780a48eab318c7d08cf68cf71c3437941dd9ea20b3c0ee4085810a000c33d41c3861a070c3aa505380ca060a828c0970e963e0a827cd970675406e25f901aa09b0834637504b8b7e265a747c4f91d1d41260b78dee85af0b9416b82eb1dad411e17282d70495411610d860e82d3092c126803f02d1410e18d833a9eaf3d5c39950418c621a5281fc30d1ae6367c10d850ea07b05c462e503b89aa050280fc66f203d40e63698734a06f07dc81a81fa9daf367c76b82ee9de700ec779501d80e2407281ac061030940ce6cb833ca0631844356502f84360bba816c929016a265a815c3d7083d40a602d817e9b1f069c1868b451b1e0752813ca8d014e237a812c2cf03bd408e0798140a0431744287501f8cd2143a80ec0b507ee033a80dc0991f070fdc7c150198806179a6c2c2f70ebe36143ca82cd0daa0cea80bc30d01e6029c0a04d538eb2130c6d38d52a02b0ab419e50138a1e40440bd8286a0231964331850ea01f02640dd500d8e561c3a805c7130e591d5609e82488dcf1b9c3aa500987ee3f2e04c8fca9ee7171c2e5850e9c071a847014f5389a23d4a013c389004d0b2629682c89aff0c947b94b158a362c52154c4e31afd08c615482309e830bec7a04ef18a463ba2776c0531dd900b60168ef09fab0bfc7ea4ed586463b525a7c303169d3f5e2978fd69eeb12ec7ba4f198a963c6273bc3a11ced3e261808f8887b314ac1ec4b1d847a2c7258cc52d16313b9e0218ee69f83135c7e04e39808638e27fec4b3081613ba7eac4c11fa93fb66f18e7b03a93d4e16c852b02d63cee07881409e6b0c0c26186ef1aee04e47a98d829df712ec072830302713b562708f349ccb19643318fd29cab138418f864d1f5a2dca71dc4e7065e1b12712c4c7083213d26fdc2f306690b261b484d50591371625e8d52966313045984db58c6611225bac49902812dce158833c84bb35d435e86b9091a097439246eb8dd61aea5acc2f71e752d3e261813a969710841ee4b31812e04ea595c3310b9a1b0a593c65b1c490f6601d81d302d90f361e683d9095d009e29c80270a2a2c9c72a847d08ee39941b14b27804e1dcc3b8873d0f0a0d8c133c4711fd1099613382cb04c92c7e19880be963b03547884b1980823b5258ac22d02b92bee1ef8e06957b000c6ed46cd80aa1b3255ac0611c7d214e0098e3a8d9b15146fd461b81ce039442944379b8a1ac2173c3d31bc500860108b4485b300ec8044167964e2c540c58abc80432ad417390070d9a059c01085b5200e072c2ed80030bf60bac1708db51df5059e80385fb0a3e02042a48e8d0ae62ae434585db007e0b62010c5fb09460b84010857f1fd9008680382e70a3e2cc458f8b750316063c2ed81cb15822d3c57d802102ce2d647eb822307422dcc21b86030d06186a579c03f0bb52b0602185da85cf020456a42d981020b641738ab9049a072c5e14ab59ffa020455a8abb95762c748064abb9582402c5664ab58102176c01f8abb1582049455a4abb9576049c5a54abb8336048c5794ab996322ae455d818915812c7e598818b163d1b36591818b1665186e366861a96332c640ca818f16212c66595818b163140365a5819916312c760cd8b1ca017065c0cd8ab8963b2b340ca8b1ca01314ac0e98168a00f17ec28f90058a9a15d2597cb4b163a06245975003a006065c0c88b10a0072c640c68b2a9d1b1a3c7465001806a176a7ffc5fb0a3e16b277fc5fb0a3e3bfa7fec12d05193e662a785d68bb7072c7cc415b8bb6056a77dc1ff041501e60c5807895c7130c18186b095bb01a477d4ad98e1a1cca556cad9155a030c0628ac8955b2ab40638adc95b32ac456c80c915c53fee09681449ff3147c2ba4ff7924e02d44ca4fdd8a5200dc7ee4ff58afe39f242ac89f10aa026c443443796b22bec5a784371fae2dca57dcb1f169e3c1c57d4ff38c3a183a7f8c61d085d3fbe09681469b9337242d54fbd807e3ef27f6c6c50a8e174a7f5c0410c813fa602683789fcf049c56a4fe58afe38d27f1c5291fb93f8629b86850ad93f7e0af81d49fbb0f4c1b64fdb8c5610ba50fc2b90289235644388d5012e287a7ecc5f308391d7626783110eb93f5e12081669fab026c09d4fd38b16165c2874fd18a52149c2224fcf89ae3f0430e86369f9b1c8c39845858d5216142574fbd848e3ef231bc5950b12143a312c6250c6e143a7e5c07101a135fe0d080b5064a170c6bf4fc98dce1daa164c52d1cb20dbc052c0a5028106f6252849f08d106e60de82c90371354e17f8095027535366a68c130716354a7e3c39d0736306a7e2cd4f180e0ea46a84fc389a218ac7e0c317085d3efe1798f8a9f7b14bc0b64fbb86623ee632e81fd89d21b120fcc1fd05be07e27dbc5cd1f613ed61fa8f7c9f67139c7d8c3310d693ebe2e181e28463185418086ad0f1e1e4438e870d04613eb66b786ba9f5716d40b7832903ed3ea62ab81809f4f12d43ab4fa5834236127d1c42d01b93e86030817e9f3f026c0dd4f9d8ac634a27cdc4e91c213e6629581688e33078c38c83ea9ea7037c7a94f97897e1ac26f0c60d1bc13e563928707036d3e4e7c68ce89f23) (q (ReplayFast.packedGroup 6 0x1ac20efcbdd0d3e35d4389825d0d72077c4aa864920911e662de81a106021a7c16e8327049625540ab825d0e0e415a0f0c0f31af505be4dd8147047a395c19590770c22018418089290342412c8168fa10e2a078c0f0832102de255470e8abb0f3232142938db09f430c3c3848d770f0e1abc7c4c0910976408c4d14e57847a01844888929137626dc4de81a117ba0c042de90310f121e44389870d0da2078c7c48786847b08f40a3830f1252018447a86d300e2085c4aa817120d11b4e125852b02d108f60a3830f025a184449485271f5e1a941958fdf1b3e17c405f902d0d86181483b81a11376200447a8e571312162c7e98fa1203e155c11e86d312a93ebe4949077034226ec4de830120621e243898faf132d41de0308910939b01c44e6467b8cf606ea12ec3250e260972837c31f067507661908d750e42076439250459ec22892814c6d706753ebe19280b51f5d3cde0728f369f1303142f34e5786023e2472b900ea04f155433b4a6d86420c945364fdf86560d2a5f1c19719f52e8637b8ba097bb0c944de4bd397ba2f4c0cb8be29f4318c42878b270b921b0a7c7c4a70932111a7b1c3f7016a03327a3c40f064a16f47a34f3f8dc2034271ac4bd1c69339e7448031211d320e6418ce71ec62fba641cc830326066466f4ea389c63cfa71ac0e50271363e02b805b03e9018603081488d67030c5f341d383a605020c0c3211f1d0186359818100c23fbc0a386a3061a135c7e0824304723a8c0a04b7597e233fc0c58ce8846f0c3411b8b7499072f540c68bda8d670d040c0c30d030214161948201069506060c088f4847b0a7428241818302081c03086a3061a169c1a18147025a135c7e08591039e1acc11e814083030c341a5832712aa24a40b8829d030233da2c1c54d0ae506060b781811f4240a42a6858282c315248538676826f025c09b406180c20584194814894d70c0c598478b86061e2a0b0c1610291060e2b7869a82c301841a08061064e060c0b7816103023e84814854d064e160c47a45c78856195c31090448307018419390a082c30d0c030c14900c2069c1868201190629ac0a38133025a42040b0855302fa0f1471f81d50306363a0b0c2b502a208040d3830d030a40dc00985c7083e15fc71a816103aa409c6934e35a12238d2641c0610402320c0304e2187123022641c1a703ea320c02b8e209907069c710830d1fbd2aee10b828494d701841008a6a80c3018455d8c830292416e15a90291c41320e6418148a08f2fc402b8c6e98bb01c40b88c6900ae40b462e501797e2325c08a8cc099072aec15a895500c223d40388c831251388684188f499070204634c17117b5309608c8bbe97431e543574b75838a0bba56fd06f17e12aee0a4806114d70c341a54a3d973e30940648c688eab2afc59d819b167d160e81685828cd32e7c5c680c517d9160e5cf8755033631aa282c2b314d5086617281d4837f41ec5f240618b0601820c1c23f16e9057e268901680c30524103815f02a219a410b88f504320a242ab81830026018402d81be83872e6c5d08197174d06fe10b830d037e070c2b981610a42092a0e1c1bf042e0c3455d868b20ba092c0e4850515c906fe10b830d0386417455d8a3d05de26dc4dc81bf0ac6306c6a0819519e52aee10b909a83872aec0e481c30a0b2b540618ade8433057c33488f5042e0c340328df70306141483b8147025a426451e82ef037e086471e4a3d96aa2dc40cd8ad68cd3057c0c090291f42153447a902d03872ea4641819b18e5057e8508217050a23d482d815f0386427451e41c3861a428410b814911ea416c1038147025a4174142815f050e424c352866905de070c0df9047204618f429090ab1c4241ae8358c44a127424c4db509d80e24272849c9b9137a16f4849505b842e0a1c14286590cca198c10b905b061a057c0a3812d20ba214c08590a9003a4042859cc731d6a2ffa857c5731c5e15243614f3786061e2c37b8f36a14323d44aa8929215e4282858cb4f0dc2032a857c17112a942b66a090aba13e06440c78c1aa153367c0388ad6a14f13f42b94a9b8b862a6a374c3030dd21e2a11dc23b05dd42960608c84a14705c4850c29d1a05057e186805902be01ea84fcd0317ca0654671509d85662ffa83bc30d1bd2057e0af9076a137416c8085099861a057c07782489d6b015c75a4fdf9fbe01ea710cb5318e60bbc02f8e20a12f0ca41a550959eca3ea43614fdf9d123f7a2e3c5990b8e172c8488f72a127158c1598d411a86151c2ea5069853a41a45ff50918d4e40fa847c00d015542361998148a11710cc69a508980e2421e0b88bf1205233fa842c4e11afd420e0388bf0a1030c3481d80a7047e075283fce611c5141f61cf8be8a0471344811417f9f5237040bf806508d541ee5ec818d183541e605a83fd019d41b610b905b1b0e1a9c83650778066092210cc21901a6092283ac2f70d5d41ce33886c8a0e318b47e041c3825a070c177506f9886030c6374f8f8c9e3e3a0ecc1d90d7141b610b8d87065a1aa4809506b81862ffa834d0291a05419e2e88e00a09724a482589b6a04f2a14813906587ee2a6a831c4b90e5e1d247c14fbf95b23efa830d04f1661364e6c980fea0bf0bd45984f4389c63d0a82ec6a903560bba82dc30d02c218c4125425d84ba077a82cd039019d) (ReplayFast.packedGroup 6 0x69c0968b4705de084c0d38daf1346046464b813d1ea6075246fc0c1146640b405f8c848b5f050478781d4859706346094231801e395a0dbcc6d125106d60308231066606d450c82f3149906d6118833304220c7c03082f106761cb46ba81b5036e35c47c68ce91402056482241b7945a06dc67490b91e4a02547e088de836b0bc418f833b0e5e1cb46ba833304221a8403081b5028d06de5078159145906d682281b5139a284a0dacd7716863e4c356822d036e325c0da813d188508c61188061127d08c603085af028e08c44f5821114de287453881591f3a2f0c6744231922201847c68a1b052208c40ac8e9919d108c61188fc10c22135c1848a0f0596280250dc0611f1a23d40ac8a1a846301845138a2f02b243dc048809921f22a3c1188a90945f284450986151d3237246964a2780c228961f0815914be436a1f0ca111426185415583e09437297c67645af80c2051c2d789eb042228744e6c1591f2516be03088f51f1a16bc4e68159145a286c1918797144927367c98349149233b22d7c5af1f821874314806106123e3454d86a30d5623d40968327057243c45178ec5043a43cc51389cd01ce0a9c64f8bff006603f2879c159054e33b22d7c8f521e62444030815921ea43dc04885af21f30c2426a814106922f7c67450f7869242e287ac15900c2292486d50f3922223d40ac82b900c20a9c86dcf8d19d93e567488033001e03f2762cd9f1cf20bbc6ee90131d8a3934009801d162719940854a2f861201841058e4713763f04792891121b628bc35082f911ea05645898f95034224a20b2ce5b02ca00d45c750f18616391e1938e46a1df0c2c54d41bb83b633fa0d1c2f10465024e0d18093037543b601f81d4a1d7073c10650e985ee1ac20eccd7503b2123479950e78cae19847bd50e588120342871c6150d5943862e183eaa1bf140c73650dd852a08ca76fc0051dbd436e10a8954a1b30d6c275c4eb095d412e051814085970be42dd84030f2e179c16682cb0ef61c2438d81bb209608ca1f0cdc91a8908966bb86ad036f1c241f08225036d429e3038644a0670a8c8198f409fe30c547f84fcd862a0bba713c2931f9936a60ea857f147714ac2d445e985f628ec85345b9802e004405c455f8b72157c2f440bd802a003c05e47198cba39a2131c29504c51c560f187190e2a12341f0478f85fa36a438e878f1c4d113626684af079e1132798c3211e6136e66dc8f40845f0bec071822f1e8129ae1818a6aa1af42743974ea9863e3aa286ac21f050d40c618f9030a1a72fc462180c91a4d434660b8ca5219f045466a50cd8a0e142c2e950cb802a02aa6d7c6190976039c6d74c6d8b7a40b405f80c118d9076610a81d8a0c30bd48305099a14e369c7ba4ea985463aa47a04fdb8cca1a6a723c2b906952a6e2678fda87d70eb41fb83ea947703a484c4a33953628ec2dd8a32953716f454d4a5d8206391a0ecc6a10c9e076252bc40307cd1b96372833c885310a433e4a4d949a295c52e50c989823e0a863c30b085d41ce19790729dbb134c217858f0b423b72536c54b0a1d28fe00180bc945f29b45178323147d431618d8dfaa18742bc8544e478646194c7238ed49b93149c6e450c184f207d2828d0510f2142fe01d90bd8a4a05aa85dc21f0c3e382a0f2c1e51d8942e66218e5b19d142de34b85210d3542d60ca8c5aa15f1bdc3ca8d9894bf0a9c1598a5e9f9b3f340bb50a989863d027e6cfcd0669429e17d84bd01d204e27c2c4c301d23e12850c31b0671427618184c320a9426e10a879b0f3a1c6c39182330232098a535ca6b1b4e3e5a4f3c9dd052a279a775c3231ec1295e6b88a568087010c775422f8de21c741175097840a425a524c29d054e292284ccdb90465424e3c986f51e814246003800f00f518be317850e9743130c1818ba1169d423e00b80090155420624f83dca08b41145165065863e3d82359cc3d0d66318a810c5cf2041412638481ba9577000c07c4a8d86461e5a542ca8520ca2a32400c00d000602b20efce6100f905be6228a3d17fd01860a49049056a051c0b78061042e2aec0ef416f82de412410b832d060a051c0968e7900c20ad440087fd1f221b4a824d049029141ee06883e30195412e048904aa093416c8248955069223d414e907981022ffa83bc51f215d41a62718faca0b701c447a5057820626b2825c0df0281412647a824f80e2058e0408bf081df03bc0b1824ea0631cdc35e502f83ee06b405d4faf89d21b2255dc30f204603cc55d4ab583f62ad40fb4fa18a5616aa7c8c2170c6218848094e798d5239e23cbc5bb08061e5a7c4c329060a0d2a789c6a7205d395e71f8c6983f607d42a98184987f0c447bf4781899a1e0251ece890062003405446698cd228f406180c7187d2a7623e8a9c814b135418780a498bb3a44744814082df01840b7814702920d2415a830f11ea2444494905b12aa01c40b88c5d18d23a4474481411876135404c89889b630bcc19d4bdd80e641e256cc63303c313440f04abb8f0e3c4c1244799865e3e423c3c2490a5e093212ecad9037508f619280b50b86138c1fb83ad0e3105be0a4814702de3f04316875d03bf268c23e89b882df08f40a3830f00c205bc195820b069505be4dd8061028e0c3c11e891102de0c0449481a1136e26f42de879903be1c1c3c487871f12)))) (q (q (ReplayFast.packedGroup 6 0x1a3c01183831a710136332810880471a3c1418d03005a1a3c2a480230db21e143478d171c0e38dc228802d0d1e15247788d3d06ee0f7c6398d430bea07c4060865f0225008e0118747009a34f47788d16809b38dc228837718e6017c0918e4b193d008e0268afb18e6345c7788d3d018e008c62280790a3233b203cc02500f1008e011818b1a692bee02f870315f6062c68b8d35958233b257dc1231c82327c1ddc2551b9900b63478d170d1e00b45ff83bb0e770474664451983923bca1ddc68f077634f469a868b1a8a00b45ff8e770e761e1472b851f0a920e0c69c8575050617d46818afb1a850eee28f85491dd10d7e5ff8123193d00b672b868b0d1e39f469a8d450a3e152468b802d1dd234f2016c51906be11446eb8d3908ae33241418d0307761d0c39e846d005a00bc64f8af319d90eee6eb8d3906ee37d4639435f8a323b8c69c83bb06be1cec3c28e371a060a0c02d8cc91d22046464f43bb87720eec7648c449c6f151471b4ec58bf215d272bc68f1a6a152472b4ea59a9e0e1c6ab4e83863e13847d68a849cfb422c6a24e57870e0e845ff8ec11a71125e25284970889389e2728f549c1313142228dcf893a13d2454ca73114a10144544a738826103453946eb89ba1baa6e4c4cd0889227e2088417113d2aee0078aba9b5f047c608838317a1366e2628f3c9b2f132c0a04d95898a35ea6c9cfd10b521aa47524a5d842a29726b6c3ff0b7635b42f386d10ec91b0e19886c29433152c1be413985f604e20e1c1c314310e2e1c583a3072e34620e9c12d046e12640e94137898204da013c04d004d2c561928f42805700ac58a46fd80aa1bf2690c2f91f0110de25a84369a0f19942324a7788f229da67dc47f08f227c267cc48108e628aa670c481122932ae17f813a990b0bdc82a4c7197da062c67c4c6d89ba21ea1edc3db1d5d2f4e1418464978706640c58d068717346c1c58d2083a70c3411f81d296872fbc5f4838917d51bae37584ee9543005400380ac95230c3c8114a8f8ebe24ba542c2f720dd29f629585b08bd317a442f4a718a4214941254a6f8a460dba52fc31f0cdd293623c886e86e316542cd83709493217c4288fd510d522f604b88bc946713fc28585b0944b1204239847f14f9091e7738447048e1112508c52906d1280602e8ee093cf026404a88c293bb407c36449b7a15a42ac4db818d03322f4a4dbcbd70326338239bc48108fe27da36bc6d719ee33ec0cd8bda8daf1b5c5f7819117cd1b5e0c9818f1a251afe36b833c8c5f1204317466f85ee40a483a462f88f2269a30fcb5905ee36522f4c75f10f1173e239848108f22a821f0cbe70246325213dd059067907be30f862e83d33f546cb8db083cb0c7c39b8f5e83833a0c7e041af899e386c21741638c2e17a200ec159195500660a48061003200740d7816306560b047dc8a3f021a33020d7c349003b00640b1814713ce00748168a48803b0cac184834b025a007427486c51c22279c35281e905de1834848905b17fd00764f3810d147e332200cc1630656007400c82b9136e41dc4dc8f9d11e900761a4801982c638741958147061204b4352834b149a080452f89b7003210fc0f285cf0ba207bc177828b21aa087408588531d9e149c7e083e08033058c0a383090656297c52686a5025a367c33780190b9e1afc5198163028e0c24195834b040224fc51289108033058c337814706120cac52f8a11069629341008e110926007400c81c0803b058c1958a5f028e0c241a58a4d040238744db866f1c2241dc24986a5025a09ec6cf81ff05ca06bc726801d0216004c4ee401d82c6051c352832b025a0c246cf801d13bb03fc1f0c3e1137100660b1832b20ee051c18489b70d4a04b46cf8019002626e450083e08033051c18481630656382483b89b70d4a04b46cf80bb1c7e001400c814101fa26e41f08fc10b1e386a1f0ca1107c2158c6a043e187c2277213dc27b1bb9297e0a3830902c60cac1a58a4d1c3a1a94096865f1cba07942e785d103de0bbc14590d5043a042c85b8852949b02fc8168a4d142231ca526c1630cbe39742bf8e7d0d35292682d90b293cf29244f34a33825a28ca508ca5f13ba0aac5084a3fa0ae2552519c4d71b2502e62dc80b90a1d011e00a821d008d036613e80d8945f41ac6394a2d8636389a074c61901d22ef202bc0571b35289e0028a3e943b001400180ba943713a435a40b990a6006405c41c38386066c85a4a1998b231c40cc81c29427055400d801102160a3a507ce09044128062c780fe81b30364306c60d0441273627180b521c10a7e0b8829f204a3d4246fc5270c891e3e39b8ed48ef741243bd416382c626f2118c3132075058e0308163127d070620f88de82c7058c0a441b789a20c4c0518f3a836b025c79f8b3082c706d403088f514be01c40db834902c506de0389078836b06d43c781471f82135c09686a3060e01840db81a70652080417790f10b5e08c478841b7836a0c1c3c78a9b136e051c26b812d0d4601840db81c1039e0d241a182ef0282035407e803311ea01c41538bfe91bf2a1469e478f836a0c1c0a3812d11be0ca4100834b139a01841608291034e2d1c177826903ea26e44dd905b016618545f890471d121e3a4e6c307065208041a580611c8e23d403889cc93d701946e749cd85222fc483f8cc11376) (q (ReplayFast.packedGroup 6 0x2dc41d583a515ae3f745b648538d521a9c29188531bb5397e2aa8e5f1d822b5a72fc383023a2c3a72bce5915fd38d61c6838716da3f745af402d8a9e1a9c3528da50cfa11441bc8393005a2dc2710c4f90ce937d60138b25168e020456b819903162dc48038b34867f100419f43cf8282111c224803d0a5a0f3c1b64de386563eba502c159037127b650282ab054627b2502c9d50562277a501cde3140a11cc5014de388f211c45054db7800e397a302c60521a9369e157833c8003052c28e802f00012be61788af89a6b139c360456b85ea15aa695c32f0d69344e1928f4c98e30c9c6384d0b856a37ba672c417064a34d20ddcc6f037634aa643c329040236b255bc4dd156d31c615a8efc97c706fc0c581991a152d366728b4d03122f8a5bec2ff1c692d9619285c3016a3a8a5adc38f075230025abcc7119e12d461a489b6969b33dc0c68d12968701ec0c74aeb860a2baa5a0c3231c052cfe82a8762967b3f1c7e24b3b85ee3e5a596c2f116170a8c8504afd860a2bf2454c0e3190d227e454840b113d2c261cb8c02960f0ccc7564b0387e613ba57ec2bb06952be6151833895ef0d245ea40ad8b3616740564af1862e0502575c2b51db52b461828ad095b7134c61f4ad1842e0ad41264acb85ee410a561c32705092ade20684ee94fb0bec7544a3b89921fae27384f48017002c3f54a0189ca119a4f8c4c900f3139427a400b801601e23b7c39507560e846a4435789d212ba1aac3870726301203cc35506ae01e23aac39f18151ce627884ae8e4f0e8c71045698ad21e2a009c17117c9002e009800b00f91a261828df48c7b130c7b58ae288a7114c39345e1891613ba2d8c0971e5115ae18f83388ad3369c57145158a6e0e7c28a86850e7109be1378eb88ac313e428085ac8a83145c2b5438b87162d0a29ac3db16320502298c301096a1ac2297c0370df1126624c88f70ac223e2289c4471ece112224cc5650ace26fa236c5230edd0d8e017836287ab132486342e788ae2c3a133cb550102049c56b423f81022b5a013c02715822d1a041c7710f0a150201acb7b07be2da2014c0a7028d009e01380291de62da2014c4990a2600a41ab846d07de14c435486a7029e14ac01a8b410a1d00a623683ef0a6200a401a8b3c80530b9c29a846d0bc2145404185690ee61cf401483ef0a620b6401a8ada81070d5c23683ef0a621a9c0a7867f07aa1a1c3428b7d0106099c11f451388da0fbc2988035167d11b62368b6c8933009c5b4446d9cae2d1a21ac46d1b6e3a92133c5551ef508fe35486a314f9072e35485470d4a174a013c0270a6200d45a340838d521a8c51d40358d521a8c29581cb0b61009e1738083140214e411f8f0f07aa19fc13380271c4637443b88ab70f0a00d429c843484cf08fc7878af704ce04645834267847e3c3c57b8eef02462b0a11fca010a72020c1738513047e2d6c2b687710f0a393c58384991dde099c5614499894e1264222852e847f129c24c84451402020c17380270c7a08fc4f844359c9e38a4575423f886610d4568823f15f918f65008083004e14e4173863d08662d4456886891dde388c58587710f0a393a31ec4a709321114041852f85ce27c21eac52f0c79020e1ea80830eaa14ac72b8ac716ae048c57847559cae1d52041cacb1e1e020c72b8af081072b2c041812516a92b2e1ea8499094e11145658af916063bbc5844b03823e2d3257cc23f15f23bbc08c8b0895972d945818b2d05ce14e472787430e7a129c24c8445047e2b2a596cb2d0322395c59d4b2d823e2cb2581ceef16052d9602d8ee09607395c5814b618d4e1a942ab82750ced08fe01a823f212203f25abce57157d2b2e5bf8b5f1cce2bfa563c03f1e0928061ea8b708c7b1a9c3518f0f1f1e18f21eacb470bfe0f5420e42e781020b9c6f18f3a87ab395c29842e781020b9c1ea8f0d16ad14c6255849905b20f721eac08105ce2d5c5b28a011e0e3c3c04082e70a62152456383d51e4a1a5c2bc4ac795962b1c1d38b6096cb28045b2857905b23c92565c395071a2b2a79dc2e716ad3c9625584990b3e3b9c2fc83dc96cb02041738b6500862d5a5b2c499094e36d2500ca0101020b9c567839516c92806173808107560e4c56342e79e4a28041734f2587563c92173cf3b15863bcc56783a505ce2b2a79dc39f1e4b2dc4779c14f0a4a29b2778c6a70d4a155c33a4ec98d4e1a948134e678712399a752c6871c452d6e3438b5a9cfb1a9c35286750cee114412a8e169cef19345c04e179c2e38da536c6a90d4e0d5c5364e578bfa1aa435181cb1f412d5e72b8ac3072a2d5a72bc38707422b1a5a0c551168114c635486a7029e0d54298850e8a2714542898b5a9c0f14b46ca4df58576425a6d7c40b086d35ce29d856c9a8b0b948604d358b7a380a5dfc301086d277619689dc95f7147c2a485748e770c442648f7e8a330cac3624113861a35cc82e85d680f301e428c8c10805b008c089802d008200dc36cc127024a2efa0c7d09f031e06245ec402d8226000c2a486d91bb600b46ab83991a951b6628f85491d8914661d08d4a8227008c0408113024e36bc0114377823e2f42089c079071a0e547f18c1680f30e1c1ca8c06805b0dcc1c68ea480471a3c016802300f22ffc7718d39071a3f7469e4079872a34e41c1873a80471a3c83c868f0e76) (ReplayFast.packedGroup 6 0x203c18f8abe95d30544649801100361cf408487e3191e040c12f87f90cba32a255fca311ee91f3607387de8f93039407387c8851b0a344fb8fc31f820c5c3ef84c90012006c07e814302821fd43f280910c220c6417880e705460cd43978d210fae073c64b40ad8012005c056428d851a1f023e3c7c701321f32146c7a50036002407b87df051a0a9c3ea428d851a038c64f428d851a2afc04b87ec957f0024008807b1556038c5c280710fa90a3655585a70fae038c04a828d18612aae00480170152169c8474a99996232ba532cfc107aa05124fac9f913ea1f7a51ccb551b3d27d63e080e3003600244fc80f713ea327a51bc151029e26dc3e24a318f2a1b5457c471989d21c624fdc295053620d24fac29513f21f7a113c009003604b44fc80f713f61f7c00d801113ea04245a98151029e28c41138b0104ae2c42518caef04ae2ba24fdc7e313eb0b840a88011003605544fa49f98012006c0aa814f0496092431980f893ef04b435183171b3d27d61428b13050d27ce19681fe914b204c04a87c484c70854131443f8a6e10fa250c66d03a1104e2a58ea68823104445283ff11411046209841107f222ba090c4a1179633140908c8a894312845db811b1931128608b811517ed07ee0fd84a103e927be20b84011331277643683f310d5228e03088a290a70d5460040ab801a000c05547b589be0ff41ba83ec8f0b3f24067477f8e821b123bac66d0cce05ca3b9c2f71ede0cea3b8c2f5012a413c655476785de1824217451989ce1462256c4491fd6111224dd03901a1074627486c082b71bbc6bb878b1b1a1aba025c4e709921b143a086b4804b00940c5804b02b63ac20e2c1c503a20bba12dc25b04ae33f212cccbf04b232d2236c0190f69072e23685470a3e3ba42bf85470ba63fd419881cb1d9e147c256876709361a2c30e86c50aa6128c6cf449b885e124c24d86c51b3e1442256c5a90b5607340e784ad1b3e1444362849321011d9e0e6830b04211d6e28082b7042e140c27c83ba8e8f3fc42d1859102e51d062a7857f01fd1cf632f8e3a8e07151c70f46e180c60dfa09dc57f0aa205ca065c0cb0dc204ea37ec4e51c651bee28f8ec48113160404483b68017002c6be46cd801627720d7c00b035d07be00581ee8c6f002c873462580163b722ecc00b1f21154e00590208a83002c81f453d80163b5a16bc00b05ad14e6005906c8a6f002c80f451180162c9a287c00b1cc912860058fe4886b002c7bd43bb8016404a1c0c00b1ee50de6005901086c7002c7e742e7801618da133c00b1fa508fe0058624845b002c71e422b8016386a0bac00b0eb503fe00580fe82e7002c287401f8016007a0aecddb0a020eda087c4e90cba1b02041c2b71bdd015601b836a80a71aa4351851f0b51013e013804f16362c841158aec809f38c4114822d15e900d64bf88c1126a42644ba402f804e2ca458b818b157d00b6016802f146e16ec51c402f8b8616fc555402d953228c42de8a96805737d4015838116d20e5471a8ad6805700ac5b8838116d2099c352802f08a200d40168b351de227ec73b89f6806b1a3c22a8b80805b002c0158b71006a2dec2a3802f08a20e045b48267004e2c9435486a70d461a9440d89f913f6398c2878b7f0a22148c5af802d0dfe390412a86530cfa2e0201ac02b16e20e045b486a50b6a27ec5a380830d9a00d42dd8b6d0bfe27d2017c02b16e20e045b4826713e600bc5bd853d009e1d1c3818053166a01540b980838d4a27ec2e189ee80a712842538e7308cd013e71b8379166a014c7398b0e805f002c0158b710d521a9c2a3881b0a3e143a016c02f0e7a1bec1b1861902b900ae1c08b690942129c1c9802b1702119422a823f13e500ae1338027164a00ac0c68199166a1d0456b402b805a2dec1c08b690726099c352802b16c22cd473e84f9009e19e412a827705ce385a027c38116d20e4c0138b250a721284253845108ce38dc70683bb004a2b5a015c3930a72009c59285170cfe1a342b68b7f0ee61dc437d87850056393c0278aff161e2b9c069827700be1bf40878b3508a21d047f48ad6805b0e045b483930a72099c0138b250d4e128435284a7005a2cd42a980831b6609d43a0868d0cfa2b5c5bf845103323fa4735877e81070e045b483930942129c5c0846508aa37d44f9402d8726009c5928517031a01540168b8101063f82016c055004e2c940c683930a72145c2a78e7d0cfe35cc0ba877104aa1e1401643bb804e2c9435486a30e861d1437d87750ece15040d985df0b5508fe0138b25033208fa1c0cdf51cbe2e0425082e305d2129c1c08b5f07762c3c23484591b862cd4147825f14ca0e7c1d08b711bae2b5a1ddc3811cbe2e041dd8f0316e10eee0138b2516be147401782670d4e1a8c29b8685073e10d46e88e2316fe2bfc3b982430e7a0d8c21888de8703397c1c085590a962dc42ec83bb07562b5c363c0371c510eee72f83810ab2152c2ec8067166a0eec74d8ad68bb32e045b88685166a128417182e9094e2c3c234828f08b2097c53481191cae1a4a1c0ce5f1702009c59284a1094e214c5b885171cce3f843b885d90d8e2c3c23483811b862cd2363ce5f10a6399c13380671d362b5c1dd86c716690eee0138b2517022dc428b8fe10ee2176429b804b02463ac41dd8afe9d37019c74d4e6790a6))) (q (ReplayFast.packedGroup 6 0xcfe25a833e907b0d0c1a38a388fc7105c5df411782a21f8c3ea81170fb520ee03d8ab8906f36f45e9483586161892419c57f0c010f6612083d8904f08747d142898cb2087c1444491899e18ac2ca8589085e1a4c16a856f1c1605ca134c4bf075a124206ec27304d2037235fc3010d7e1ac22ecc2b70bb1077619081dc838b009c0e24355872a0d52393c39b0e4d206e16e8d448fbf0a5452e4079898a01e2282c3070a090f461938d0a85af0b7c16b408987a202223e9c02716491f2e14b909a853f0c8414f43bb865a0eea023c12f008d16be18985ae8bb30cb42ec47c785f2438a3e0c2f1145908de01382368f5b0c048074539856e14e216bc2ed05ad1dfe27487750d891ace274830b06560b0a2dcc21f0c1d0b0e3bf8e1085270cac7dc422982a60554352832b05dd079e3518fcc83472b2c25f8c850e5d02a605487a482cf0cc417741178b7a05c468640c9852608540d140ad8fe202d43ed40a98d4602a418a80ad0f8e367a056c0ad0152142c28381510022006c00b816706820d0c19483270b3a1f7c2d385b90baa079c08480c9045220dc66c8117194d032619487da815b02b40b3832b058502a600480170d6602a44fb816706860322359c167015a1f7c1a182c393ee051a0ddc3430291059e0a480ad802213243e089f7062e1f2c0dd859d015a166c0a08fc116320b0c19685b90bae3a443348abf0bf2059a2ebc33304110b0e3e083170376166c264859d015a05043e5833310361eb4161868b0b7208240088e910d650b0e283850d0cee203c16188070fae1fb43278099189d0b0e3d683331076209c04c82c3188906ee3e587c113ee206c0dd832d06621eb419e872d1aea203c3e987f083771f0441a87cb103627dc1978833062e132428585070bae1eb42dc833302a220dc15f8243028243ac0dd87da906f05446818d4318e6076c3ed48358f96206c3e089f70632201c1588803101e0cf43968d751ec21fc2419cfc10f8120ae12182be8f971f040a187e48f833a7441987cb10562aac3e08c429057025404b882b0b4e21023e0ce9d103620cc42387cb0f822114555850709fe15cc40c82110ac6169c4208097189920ce55586a302a6055418587df06860bbc3e3c0210fa91f0655586a30012054c00881550f8e1f0418587df212e16e42fe834300f62ab417747c795561f1c3e0ce9d0f96166c420859d10563f54379874b09821f047c188428f8f0d243ef47c18f821f1a359c2c30d6520b6196828e903b17bc2fe81f890371cec017481582a2054c4f947df82a6053c18581d501911f4e83288028f9f3a7441a47c982a20c1c1a18b351666367a3e2c151029e2d42124c155029e0c3412447ad85621eb2143c15102aa1994143428d8c220a323e0c095012e20b23ddc155029e3a5a3d8c3390e5a35d476a87e28f5b0a6c41e47a389ce3892345c4e71f6d0d1618d87e2851b037c6ca425b861e365a12cc4d715e1089e4fd8833054620e2064c0c9064e0a3412d82d302aa053c15d824b04920d14113815104b21a2c5a687d4868b00446e6425b81920cac407850d01920cac19385070cee089c19487d504b6193c403425b82a233f40b887da84b30d1412d82591975096e12f825b19ed0d1668a825b197d089e14680c9064e205c1698155029e089c1a2834104950d162838345031a062468b8e631a510d160a88cfe851b032419487db0fae1f7c19387e30faa05440a7817102b2337a114c5b5037505de3ef8615100d03265a3815302aa032418580e881932d146cf80c902ed089e0a78ce882ef0c2418287a30f761eb4261909315c503265a28d9f0a16141c27f8009002216ac51980c90bf20f4c6ed807d02cf05440a78c830716206a064c3090012005c054830502a2053c0b38345019230dc61d8c3d03121f1440a882104522e82064c151029e22945ab80c917ce2f540c48bda82cf0024008807a81d32d14177404f9f2e1fb2026c15102a6004400b90cd017607fc19687e2805f0a3427f800902a6006c286815502ee050c07b804d0c8a00bc1a483470686089c177804f0fbd00be026801b001205dc0a180f702a200440a780e9106e1eb43e4802f102a01ec0388bb3175a06245d7402f801200441a08345102a01ec01740e9809a00240bb8143051a0044074829106820d1415c807b0f8200bc410881d0f62205a017c15102a605540a78167005e0bba3e0c009002201ec27f850d0c8a006c07b87cf0f461f4c3e287c90c322ba2074c4ff0a1a0a34322801b001203dc07487cf0f8a1f243e040e981c61f04410881d01c60024008807b0c3203a40938c9c8f830a9c64a404d803600240bb814301ee05440088155009a042c3ef87c10ff227d445487e305722b0a454c103115127d61a48347086227d43f1443182a20554561417788621fd40bb804d957e1394008801b1eaa013437e4abf8a0e00446ed41778fbe05dc3f24a138ca6098a417c611046505de00d80110216141c151882f0e7a0cf439687210ff21f8c08181771b8e1154668482f8f4a1f344078af90e5a35d455f82a30036004408581510012053c3ea807100f62f445ff81bf057a1a3c5098c1f065a11644174abf962a1fc23e6c31f101d1ec610a8f8488631f34004801b086203f427f850d051a191400887df157e21243d8861900f62064574c07117792afe405861915d2) (q (ReplayFast.packedGroup 6 0xedc00687478212376c23346378c7e18d61b68d9a8bb33f0431a85890bde0b9c69a45b19bfe3abc6cb444986fa3d142ec43bd8ff611d43f4434d898a13d424e862b1c123c6c22442698d6609a403c87a7069e1fa42048d571e8a01443fd8d6508b23352134c34d077a213413486b30f6e16c43e88fc3109e120c426434d84d21acc2ce834d0c6e1e9c3ec87c301323f0431a85fd1a3a1e0c62142698f4e0ccc0a287e90d662044406848308ea01cc404874704d22b643fd42698fe60c7c34f835309c609a436a8af90fc11d1e1a6834f16ce2d747378ad28e83155412946b38fee11ec3f4463d8f8618de3f487a70b6310242d845d98b9234d2203c4cb025a13947e085270b120b9c69a85c902aa05443038089076e3b7c12c43bd869a0d443f48407077a18dc40643bd8fd2101c1de87c30bbe0ee41a783170fe61e9c20e85d91022012c39a8b1f0fba31fc05a8e7f0aa231e21dec6b30e820ef431e87470d6613043ad87b909061eca3adc73b0f7e29f43d743bd8d660ef43a0c4070f650ef617a84c1069a0d443a08319077a0cea3a0c63d0d6613041a683510e8e012c3a0831506221d6c3a783bf01361eaa3adc2f50daa1bdc7ea88291616209231ec34d06a218f23a0c6b309820cbc02583110e811d1e35987bc8e8340cc3d743bd877a1cba39ac331009518de17b84bf0c6d1b3608187c08bb30c7c2ec46b3881e16c2356c31f0fe617667b087530bb118de7b58f968c4b138c3f945d989c60d3c1a885bb14ad175e18b804a8b630d341a8905f098216c21dec749077916ae158856a8aa703cc6ca454188b23a0a29cc32f009514de49580b51331144609e90ed01f9143e27f848716c9143625f8ab681f30a5414d8a4e807300e486580f88a170f4c508450789ba26aa27fc3250802170c70144d389662ada167c09903420b3c3d6423d834208f2161c32b0616134c16144a3857643bc07d449188b21154661446d9146294a21fc125176110d601f90bc88630b746d043bb9986115466343818702038c07388dc8703235c0728a5086f3149c2c080168013002441a436380121242161c00905850d1e00486b2868b00243bf4337801210fa09dc00902750b9e0048774850f00243a0426780121d1a025c0090095097e004875a80170024005425780121b32124c00914d906be00481ae83df00240f7423f801218da115c0090c4908a600485d8844f00242a941db801214e20e5c0090a6d06fe004851083770024287418f801210d20bbc009077505d6004838082e700241bc417180120d8a0aac00905cd054e004826682a3002411f414f80121da207fc009045501fe0048174803f002407f4017801205ca008c01f00131f5400b8151001200440a7807f16e9045e1ff84b51af102b614c833681533f1459e8d5f0746305a027c18f1a0633b40c58bfe809b12fc3b9401b97c606fc671819319e5005e3d2804d015a004400b80bb101e1fc405482f7015a1f3419d87350e9a1cb46ba804f0036080c271833f0d7a1f543eb87fd0b6a361440a87ed055a1ec43fc80b989ca3892056c04f0036054c0a885cd066207fc0088017017502a6054880a8037006c026c7e502ee0d240a880090022053c5a187d4805f13743f1401b960e013c054850b09fe006c01782010b5500be02783310d4a02a43f2850b09fe3a743ed85aa8037203c054846d015a013c05c811702aa013400d814f1646142c28384ff0a1a1f6c2a08e9d005e18fc3e78849108e185467a401b809e0cb40a780090022006c03d810917b204746594155815202b44108819103e0bdc6b887f0809b11b4056804f01720544004801102aa053c02681711a06063c7148e911c9a0924113417188da141c27f8151001200440a7807b17c62f942b98691005e0adc3dd8dcd023a32e2026c04f0172141c27f8151001200440a78189031606340b8832d037601ec5f185730d223a3401787bb183e37345e8825f009906ee28384ff002235045ff85731d22092401741718316013c05c81170012004403d850b0a0e13fc0a8814f17c62b542b98541005d045e0a8800900221f4c59a87d50316210a05cc211015b013c054850709fe00240088349068e08040a1807b115215cc3e28a370f5220846a98812809f175c05c850b0a0e076c02785d5015a1f2408b8831104605c441f4117822e200a0bbc34916a620f205cc1db041d013e05c80ad0bae02a40278177015a05440048011029e20e41a48347045220ec40b41778152175c05680b9009e1f94008801b06920d1c11487c902122d4c12b8b0c809f202c74e834505ee0cec3978d770ee612ec0bb804f02be1fd2027c2f7009d05de01781770d5902e60a481db02a2053c1a48343068e08a425186b50faa400c0e58b2e815b02e405681468173175c05c802b0fb502e60dd80ad83b61db4143843102861f9428684ff0a16141c05c87a5015a201c1588c728863142c283850d09fe02e474e87e506860d1c45280ad0f490a1e0ed85d7005e0adc124820f005e0adc008834308620a1c72547db825a0c4c6cf41db8f4a143427f850b0a0e02e4004801100f61f6c3ea807102a2053c0df8be5175217d40ed8c1c93e701c45d448a993f200ba2ebc7a50a1a13fc28585070172175c1a18347015a22965728ae71b3d21162fb8c80908701ec56b45d78bae1f92420c6150cdd) (ReplayFast.packedGroup 6 0x1cec7e180c88b1b26bc0a2896710e2052401683170b1a1cd43dd8a831516100c7be47bb92ce00b40a483170b1a1cd44da8fb513291ec66d1817b0a7916364388ff7017e1b72064c58d0e7a1c2c49e82f1066a1cbc38d89a112a6039c064470b85360a8c52346dd841e31ba361c1bf0d85196e07382a30e1516de051801085eb0bd417888d88adb16dc1988317025a1a8c838856d1f8218743148561044e14f472e8b1d04422a8412c456d862e3f042d0822b0c3a15b22dbc5a304ce3fc42b6c2270cb61b0a05bc0b70b6e1b742b6474f88062a5232ac655044d1c461798417096602643dd8ffd09160f0c3a786d50e221ec23ddc2f30ec61dac38486d50f63403c1668db08edb16fc729460b8c16036c1ad46db8b46164400b450d815638fa247c303098641447cb436f8eda288a16bc4b509de36ec3af42d190e202fc28642a9891e0b42016c02d1365095e04089b6805b0aa412b836f005a21c416b87b1121e1b6c4d7841910e226544bb807307fa020460b46db8e8636c43968d750db51ec617b87bb0e661b4434584e70f623ec23ddc33b0f761cf426c47bf897643a23dec5b51f651eee19e82b113611ee615882a314b51d1e6ba89b50d7a138c4ca425785ae00b41b782a904ae1d1a3dbc4e320611ece3538df08e8f1d0c2cf82f706761cb46ba89af0db726d4832899484af21c41998319028a0cc427386a5034e04b418982ef0db6087c2d282270b26095a36dc4d905ee1b6c19c87330da21a2c3a387b18b6a26bc2f3840313291d1e26c812d034e0cc4352831305de08c42738e011bc2057c3b984bb13410c6619884e71e2a3ec432a85a5044d0aa601682d706de0aa418c8743863e26d2154c68b055221c218cc2f706310aa627382a9135d0dbe016892710e237b439986e3132a2f744bb412b8e8e0dba000c12b00011cfe095873e8db70ac414d8a6886330c6419d458d863a249a18cc72f1aee3e5c4c342a9930e0bdc25f8f4b0ee616d418c86b4805b1b6c3a1802d05ae0aa43d8841910e208144bb899507fa349a154c7b105ae00b443887a30b3e249c4ca89b50552243a016c8c9005a21c46a9890f0402093c479402d85ae21c42c680bf005a03044938f771329163670a85190a9e3e6427d80bf10e2249c4d78977132a01cc05a88f30aea02042b28ba6878b08145a2851f060e14140d383c5190e16342a69035002e1a9c13746b3860e1aca3d8c871119229ac4c347af840e3f7a3d6c07321c91d0e0a286db85ae050c4b346cf8b7e02d436745e181321e443c9874b0e9a17841e142638642098a04ec7430db602721dfc44b01220d741df47a9939a1d4e3a98b14822f0c0408b46cb84021b2a3ccc401081a2a0a358c4010d611e1617e8dae8edb27fc0ac8a5489ff100428742d785ae052226cc31b12a510de10b8f3485af26b427f82d709b226cc43889b5086e08043d444378eea26bc438841706522bf449e899505fa136c21b44d985ae13fc0a38871136612d449389af136a105c195876d069223cc038878509b21dd23c2c8f3124e254c84a90a289b31e6426c899509de02d43c247a9935e105c25a87a9121e13641808e110b6a35e23b6c30911e601c43ba88f3124e391c843895285af051c18484ff05ae1db23d5ca0d1456296c3bfc07102b22f5216bc205136a1eac3ba8fb70926127459585cd0652081432d8655206e0b5c7e8847913411db64d98871124e265420080b511e601c406786e30eca0cfa286c927132a02d463744ff935a1db443884ff0a1a26cc10084dd135e1eb420b87611aea10dc16382fd0d7624f47c482bb056a1dfa286c9b3096a14323d6c4b509ba0cfc27786b1882e2a5a286c92719ca26ba27fc76d028e0c2443884ff0b3e26cc25a84dd130e14343b087631aea35dc3d689531e6626c4344893d05fa1ac23d6c2070f57391c3ba44ff936612d4438892709fe26523b6c9ad10e213743b689b30f53243c3f189ae8edb1db41028871121e249c15489948f4f34b47eb8ce88edb1db43ba868910e2243c49e88f30f4b05640388ce90f073b945f8477f9362193c4a9476d828e1db43bac48113611db61848e47124e21c44a9908911e51da632d8d348eb70c540254747800e0d6a365c2bb1f110ffe1ff8bbe8d67081c7234287850e04ec23246ad8c662b4234ac1ef0d2a15c485d80168cbf197c3cc849d0d5a39742e481548d5b087c7f9463d837e1b1231bc6610cae005a0b1c215052e058a1dec31d20c104ae09583bd0ffd0f3e1e784ae835306ac0d48f228c4b28c487444158a923b321dec47f0fd103fe7e0858901fe172425043538b92043a1a8c3db1bfe0962134c20115d504ae1de812b04d21f9a095c6b30fd2120c0a18809052643bc40886250f862034350835306a204ac26186cb0f262b8a146cd770dde1e2c1468d8284d31fa4241826886b31394734434f8c3a05d2134c34f0fd209a43f78e2509ca11d43fd434f8f4e201440483590fd20d3c1a8807308ea1ab440887f30ff63ee408783310b6a1f7405a80cf0dce0fa21acc4150806212a134c3b904d20d6431e841d09961faa2ecc37d06fe13e4001836c86b309a41de8e1d09ce1a941dc863d025a132c27a86b3084e12bc2ec86370b920d6400680150e8d18de352812d0996139c21384af1c3a34d425086b5021e199c16983cf01e603c4076863709f6))))) (q (q (q (ReplayFast.packedGroup 6 0x6f414481b70f851f6e75682a106860d242c980bf04621354053812d09da1f6c0db80ed0b0e028434b87b90886127c5a547db9d5a05fc18384ed01aa37340de87db19f502f605e8a2701f90a8675684ed05420804385841f1a4d1f766c78e888c0b14ac0ea42a19d5a0a4c276870b083e030405f8d6105423202144c6970d36148432285030c0a414c14447db9f2a378402780271df10f6e3ba847907b51f660bc8107089d0a8629b82a10faf02d43eb408f80220f0404742a1926224bc48d892b054224823ebc5bd133d1f564cc84ff13851836007805900ba11ac31b860d20b91f4e0518a270cd11f4605a899a8f9f085407190dc8f9b109c76847c992c602d448e47c589d23eda3e1c107020a02823e0c6310ae21a722b6c63b0ad91ee6213846500ce39a23d5c31f06362572337c6130cdd1e9e6b78dec8e3319c414543eb8b6a0faa287c99b138e143c49641d1884e13a432e871903a2362c23245878cc2161a3ccc315092a10ac1c5842e8eff349c63780c717e11dd623c89aa8a7311e44d240a18a720284008461b8c36215c071889882cf1a940d3816681f31dfc07c877514c51dfe07c877e8f0b041c08280108eff0ac41518a4a8eeb0aac522474f890221da110c2210a0606123a3c47f10d116de24a8ef4854313743c240f9854203e20dec1bd0d2e39642db83dc8e8716942c980168a7314e4008470b882e29ca022c0810089090e34982430d351ac682e85a88477009c11d4677816a3202325cd4d0e4e2c246a3464389da108c44f858c8c73332408e8bfe8b9f10ac23445c182ba12ba2dbc59f0841163660b8c810186312a2c3c42703de18dc2b6c3651b9114e61168e448a67374c7508dac8a3b1474012450980660962275c0fd0022027c12c4015802a10b479144d9800a03f412c43db924a0f6627f89928783027c2db438b8b46190a168c21d03cd0a7e1db85090a0219da08ac1a704060752070c64f053d03267b28fa91bc5024e0bd818e80c7018c008408b89da00740a3408584de1ecc0ba81f6803b0074016808b0002050c43889ad0b361e6200ec02d0002022c7e0859d0b36050c185887101262004550810b010a081484b83d902220074064806114b2282c3bf8a2881930c2c84b83d9040a16740648aeb09021eaa064c2c10eba032200ecfc10616425c1ec82050b3a43bc83890f10d220f6c0708a59141628a451f801c810b0004016808b0b3616740498aa11002042c09e8871010a04441688ff718a2314c08a8b9e85a30d242fe8120812700b404580011f8216742cd8143061621c412c8fbd0126081484b824305a21dd452c8a0b14522a1c0ac8099186d0bd60e58b2a85a300b4000808b1f8209641858093212e090c102859d1f7a166c58c814321de43c43488f95135a03864798c831b7a0e2c53b40d5801e000c07e4093805a096416880010286024c51289ac812700b43518001061604b404585890b3a0d0c070859b1ffe0d247e0859521de41c407e800503620bbc58e81730d35022e000814310e2024c016800101aa022c12c81432056349a06ac001028621c406a84d885b3045464f40d5800200b4045825905b2073c1a490710ad9022e0008143005a135c09686a310e204f417a83c1011600647e0852701aa14cc2e78c43155233e421e8099082e349c275856113fa2a242b98f9c81ab00040a1813d05ea022c1a480d515e608042b644eb879213aa06aca910191022e1e0800105ea0ca409e8143005a135c096830b10e243bc8388fc10c2214cc7ca808b06961a4469487a717e20664501408b8c3a149c1858f0f21de0ca435183490a72163c00480d5163a0bbc6ee808b009e28bc4f2829513b503560b9817702f603541458db701f915b648788f321e624f229cc5270ac20de429e80d521b114ce10081a70b5d0f0600082f5005a21c41e0814309b31dd400c43c189ae15b217ac2f5017e21c47fb802d0b4e082c63742f5817e21c47fb80010286024c20f8c8081c3005406a85868193173c54e8aa681271ac43a78aa4800300b417a859b028a00b417a859d10e20c5c7e0858912ce032429c86110b1a1ee426c81af0a661d0c4da890f1bf61cb439787331aea1b8c4d8874705e61c240498749130e265449e809907ee138c2e0907b1a4206e41e08f7900da038432580008b1b18e42c6463d82f620b22c6c987132a243c4d889a10132418c5b9453990e200b40a482f50d163fdc05f83170a7203244b3858d0f720afc63185fd14751636438802d02920bd43458ff7017e0c5c29c84e70b123f0431c815106a2172436085550a9200b40a4810d0b3a1a2c2c682090c0116362fe8c5318ca31ac63383891d2903264b3814905ea00b47e1873b0b3a21c406484d98e86261c4ca890f127a268404c83ad07ee0a8c25c83c31f0e37ea17ac9af12ce163401682f50b4e1f0c4da42f58f82259c438858d029200b427385a705ea13643858fb10f8a1d742da863d0f771df4399470b90e2259c3e0858d005a05242d382f51192136439a83110f9218f63dc833c89b31eec43842f58b4e139c39d85a10e7a0bd426c88c90e160cd43e48a9b05a6163c31e47c98e5e1bbc4878dc513411f161f78a3a8f8726546f3890e8f83259c43887c1136a1d0c3cb89948f8321c401683170b1a052439a85a70f7702fc7fb904c81933f0430883170e6a) (q (ReplayFast.packedGroup 6 0x35dc2f48fc314990e5e25983970ec61d243a780290966338404c8f830f9d19de7c188ee85af23ec16b88e08c0b214404d885e872f0e5c636840d0ced0e5e259839709de120420688b087e712cc302867709ba102c4e1408587e602123eec90305ae256a3eac29b12b119de27784dd0fad191e15b8ef68c0b3ff43f3411593da0a9c323408588162662013c1a7022a2d1430280270109045e2df81168bc33f5404d867a883f23dc7e58912868f135c1a343eb87d624841f585e1113e13b420f80bf130619dc43545e187d63ab42f080bf130621ac4c880b5080213a4708884518dd17861f5898309fe21aa1fcc5c307f2380a1f5c3eb081a0fcc43645878966161a26dc2930e9d134e24089c4880b00a467043eb805210142598ead07d6136c3ea829309a61f742f08a1689a7101401483eb09b6134c3b18d77151e23fa3eac40500520fac26d88ff090229047938a3489b7225444282d709b622421f5c7f1080a0fac75682930faa00a43f789c91e4e24623f8c40507d63ab414987d509fe00a43f747d590f600a425984dd064a380c2e1888905ae22ca3b0c09911790fae75687cf09b60e5c3b08d750ea22c543ea874f09d2384405a83ea8fab1f5443d475f93921d7c48c47ef92163e944ce47ed89de136c26e899e8fd327043af89128fcf12044df47dd94861d7c50b47d78902271a3e7c48113351e6623f891e8eff11fc4c04669890211fc4be42d985b22ffa202cead080a43bc0de44058cd210141f9848114e9061e0c384648d9710344ee46698cd212cc01486cb09ba13bc3b286e30efe218447f8fcb11c51dfe25984dd09de1d843ea870b9aea2c5443646cb817e13b41ed8c81083e17f463746c5924616ec49846699d5a0d1c26b8ec687b719a443d422d86260f6a047c22d011d1a062138798872f12cc581417f872e05fa208c9ef0821091617d87ce8477091411d43ff89b60ffa2eac3230ba909e613c89ea8cd700a4045463f84023e2212fc32d04bd17560818a128b5f12044c6458d863a0c7c498415186220544217458785ae1d7c2458f1e8ad70a6c2b5457f863a36c2284c2f31c59126645788910b7a22d20b6c5c70c62005a01dc16d007e00ec12c403180621422014c0290e8d0e5e56e8eb304e611aa0e9cd57182e0e5c6af419b833233a205ec66b21a900a6756802904022d1418383290a0a066c0d380bd09da12640a381d30582024c05e8ead005214140cd830704020ca45a281a70932321c287c5cb031d074e28283290402069c183859903a605d455a811489331ecc78982c083373ab401485050402069c18384ed0336051c1edc231014e0f6a0cdcead00520804276841f0e160c1c194819b0932434c60b8e431c7e329402f90ce8337069c6c7819a893300a475684ed083e08043bf419b834e1f742d740c98b8a0d12014c081017e066c06484ed00522b7a16cc2d91991066e756820713de13b421083491a7a27bc2768421017a15e46af8081182e066c24c40c981020324276841b017e1dfa0e4c05b1bed06563e8892c81933ab40ca8eb5040e13b420f80c9017a0d0c1a48a1b0e1632046b08d3d0a6e19a43eb8e0f13a20acc51a4195817e0324756834314360d24103870b09da107c2c68c81182e358469e81c90a6e1f5c678819511c507f62bf85470bda1752064cff503fa387406085ef019207f470e80c11d5a167486f8aeb017a161c2cc854f0c7e143a0fec0bd03fa1f9c3628ebf20fe11aa287c6cb0a1e357c6b286811ac51b1605e80c921061cda0fecead03fa13a419586c50b92199c0c741fd81820cac2bf81fc868b0cac1a247e79b4a153c73640c398d62fbc0618c4081933ab410380bd09da030420f832b1c3a03240fe84fb1d961c2c6848d5f069234f40c8873683fb03047cc81fc80fb05ec03e47e5816a23ba1abc6a506ad1f862749072893315e447580730932304a2bdc4fd0af501f6339828a80b3109c3f0805900f91f8601b8033088d016602c805d1ea91f6e27f89c88fab12042874187830e119a3e9c3c1027a041441346cb881a10044c146379cc202ac31b4669933e02d449846438c1a11a231bd0cb021102f605e8ec686bf1b641af460d9e0611922eec201034e0c1c7ae45af9dc2075221fc7d512550f861f08127087d108e27c8ed2826304bc09840eb895e16042d440bd9d5a03ac18380bd1c8e3f0430e85a30b4e41c4877859d025a108c0d3832903f6283c0f344238102227c276842302fe1f4c7ad8b5719f502f675680eb20e243bc0e782590b4e16747ca8201017a190a2c3c601106617721dac0b5132503ae75680eb040e1acc2768081037a06dc2cf83b5017e0ca43c68533047e11aa1dac4d1084e106c334813d088e3d9c6bd428980e2305a073c8f101ce23920dec47908fe25d20d5c1ab00220ed404740eb9d5a0a2415d86cb09da161c05384d50462029407580bf0b2602840de842113de16320dec0590b4a18dc0de45879d5a0a2456c86cb052613b4385841f0182358405f8c810a6e1f5c150c47912490a2675683070542029c1188289034e080428283db83aa181456342899d5a0c1c1448e470542164c05f823109aa029c09684ed07b606dc0768587014218341a5869705be16ba306c5a5060e0d0430684210cd10f6e756829307b50a2675682a1017e08c426a80a709da0d241a187db0cca) (ReplayFast.packedGroup 6 0xffc269c293090311cc01643ff8552134c2c58481122a0ffc4cd458b90ea26fc7d387930e9a0cfc4cc42a99d8e0aa4149823a855317742e88ec705521f1411d42a981160aa4200c48112850aa65128e1d1f3616d43a7858b0d3e0bf4240892d1336256448a84010551162e512874f138a162c2c1c583125d162e70e808b017e0aac1608c728b0702d44ce457182b22bda26dce5b17be0502190c583117106ee2c581bb03061a52154c21506420aa21dac3b51249133e05a903c855302d40d082a90e2913361018dac816f3ee416e80b705a6197408784cf0b6e18a421740c98192133449543c5860a136a1a6c59b069903fe2cd80fe85a317b41e2412f825e0b4205bc657016d144628880fa8a7312ec3374015825e0052283c6a70ecd133606486c4896f166c508402f92fe2604017897a889b250449c83ff1289045e08b893087f30c941fc44218aaa3a9a20fccd308ae355220bc4990b8616ec44943d99daa35bc5964301860235e212fc7e91315066e3b089e71211054e50e81fe811713b40a4808b00da09a4276863f0402066c0a340ef90020962060c25f02a5022e756808b00da1a24334408b89da0524763808b018203bc23989ae81df2b6429c40c19d8e0f6404580c1047612d4036829315b203bc20f891910be240c20b8b410b76242a20fc41f08f2141a20fc7e31499030606084731365030643c841700da0a4c07780c11392256c5a085bb13390f661348adb0117022c134424785fe19ec655408b89da051c11d84ed0292022c1a4862f099a109c1238421082215e439b8cf11a7a065c6af408b89da18bc0a3823b099a109c12380810af2022c39b435584be18840a94345883e1dbc1aa87548337069c116408b9a52066c5f84011802231a2036c47300da022a08bc9c31232045c4cf40c98192170c2df89c2819311344cf406d9d5a1e6403684ed028e0a4c56c847907b103062f08ad9096d01b6756879901821e64036848110ee271c27f899a80db01b4276832b1436032431784cd0c760d946df80f3028d0306763834509da030405f8411084232046b083db0b8611362de8998868b13a4352812d00da18bc2138a9101e61e0422683b10c760d120c3cdc1030d0d4e15b8fda82db171c32e8353021e17140b680170ae21a4a25bc4b5096e23422f4c99d0fb621e21ecc86f07b226aa2f0c4b5096226a20cec563033917762cd82688ba311cc33545c9890224b216cc6d905b116be5a68ee50dad161e1c1869a8b07194444e45738c9a194c44d41938326315a112c2fd0d3e0892295c04106d9134626889108a2f2444268893e8a1b143409281271775143664d812317f5060600180f681c303840c044ef85fe178226dc2b5042e29c42b985830a920f4226cc51f1c5d135e3e586ba86af109c1ab44d182b223d2115c3310b42134411582d509ae163c00b44d78c3a3812268c5010ba21b0a249c29b09a100ee295803a803f16245958fb70926007a268c31f0f1d133e09d846a83d3109c0f44437862a16440d740e18b7a0382188c40f086d012e188804a83bb0dd465e40e18f3e1c5c3ce872301c102b60ee872d063a02b20adc30302b5072e0e58e3a881b10341be44078b921da207fc0ff080d12ce0e586c884730f54293830b09921a8c1948201034e14145a281e70ece050c11c81fb0a1a28742ee44379a2612147a3440d8dc21032168c1a7065a0b4220fc76f10a510362a88dd303f10cde292825085eb04b4189816682a3197469a40478b2a167426b8589062e04b4352832f02a20bd402341518b12054427c85c9066d102e081894c872f16741cb4011835a0042202d0ef00590fce15b843687d70c1c3d74047866e172402381af02aa1ecc67784d903610ebe0818948872f0c4431682b7042e1b4a17ac5890b2a0bd2131c10304c50d8e15a8ed885af040c4324291826203f2134cec700da08ee239801c845309a4431410586c616542c4817281df1994196812d061e0adc12f82170b8e191c3ec8e79002e0414114878701de004412581ad047501b6276814905ae0a44149806d13210b5e148802905ae01b426e898b121221ac3f1898f21de11e44c242d785220fac102868900da00a4484886b126e1e94476429180da16ba0f4c4cf1fa106e617981e9059a1782073ce610b6d02de2158ff280db13b40a480e7081a01b42768293016e06e404c858709a506e6014806d05263382073c06d09da136c0a440b7868e051a042c293029101b607380850522039c014806d123221ec4e180990b0e1c444e4896f21de1dd2036c3eb00520b5c25984dd09de1d9436886e30ec61d24384867f03ae107c1cb80991f9606e406887ad1f060f0c06685e70bd6145c03683af016d0e5e01484b309ba13bc3b286e305ae107c25980291ada242a16bc4b309ba13bc3b586d50ec635dc42f85e905ae219c18f8db085af43bc526429181ce0fcc148840d0eca1b8c3b187490966101404c8fcb0ced0a463b286d101ce21d443b840b1eb22172073c4b301ce1b2c3f640e7872e3b1c01483eb09da1d8c3b2871b1aee1b8c3f38149081a081434483091c8e425c14882d71f863f0430884d11f96239c47280e705f23642268c47912190b5e20684b30ebe137416b87dd1f960c8c48b89010dd611e417e8649121a1abc21384d10c221a4c6bd84450ae203c41b647e78ec6))) (q (ReplayFast.packedGroup 6 0x317409e859b0a6a00ec0a1812d0cbe1a8c0d8820904de320c11e885d018601cc83e455f8b2a16242af8173143e1a6a2afc5890b3a166c7ff855e8ae3052415c85950b1205cc87885fb0d350d3e35585df069e00642f890f102910d3e2cd85ed0bde27c42ce8e51010229941a78a3b03a608f64348973123e25c44c0823d120d157e878814489bf192c46a434f8c520d3a229c32d13e205142fe80ef02e217bc0bd902f03f1101e20e89f083c7101c39e8333099605c43f5810f12fe1cf408681e2821f1974087816d0be60cee15e869a83c71e8c2738fb70e7a252c14d831b003a0df44b882f70d3e02fc25f8869123e25cc1d684df016a0cd462a8ae108a61cb206bc7a301ad069639e894b0636013206bc4cb0fd6107405b81a509961fac1f7873d1296247c7d983b50b6a0c6c2d28a2106761ccc3be897a816f132c3f5812d0e7a139c352873b1f823f0c30e841d07920f5c257825901ae03541ad8109016d06960eb8333017e21a44b980b50db901364bf804d12e1027603f814480df02d46f687330da21b8c39687510e260c7402686cf0b7e100c06781e30abe0fa4372806f034a02747f444b18f4e2c52244cd7112e508966bb90e9097625d4244870905ee0c740d08f8b044a0244548893489031cf44be436386da381c1b5426184c23d3c54042618c9a1944533414f8df214b40a7843907620db2045c64f06461a8414b82151aea1c8404587250d7209842c585dd033e3eaa1a1c30506c50be62c580b50961006600c814881df0c5c54d859b01aa03ba00cc4810b92006200fcdb90489006600c859d09a6145c27f801909ba166c00f8087813214c200fcdcb05f20a5400c84dd0b360c2c3518571025a3f042c4865915423c4400f858b010e06847c582ef0e0e0d041a18b3716723cc200fc571025a166c29882f9042a0c2c3518329003e0bbc23f819f0d420c8c2e687070e1e1c9439584891f0612c232cc5711f82184417c8295042a096406f82330e3e1c342e6ca050969007e102859b06161734595801f0a92106c3004019803221d2190c3210cb228521b7c36f0206253a27ec4fd1c4114f6200853c8cd313fc15384b48cb31aac1908a070c32277a325c1b30c96215404a88da8cab19540918119170d1956617811d170918d631a86539b3601046ca464b8ec22152323c11d0756048c646411f823e32b408e8bd6823f047c0938bc0885f10bc661811d17e910be08f812717910e2e21785070715036637e80d91ea918ee189904a808b3e340224199821a3a542e3419383262e9c630818b18b5064e0c98b9d031a2e6a0c9c19903250b2e6788bc305962f820e9c1d3074e0e941c68c0a8c5f3a3c7974491892234da259c32f09650bae175864b0e4e2d6a205c40b130d18b615887d485d7192c175839d070a302a175cc05072235220e6c1cd0d6106a617581a886fb0df47a285511a69185e213842d01f9184e19687b08bd701e421384e509921a8c25783c9083917a63198d94853f117c14f84ae8bc31cec7e180fc83cb0ac40f242cd859a1dea2eec58b040a174600c84dc8b93018426e41b5881e06d22e3c5c7024e04945d545c7978a048c644445b9a0a32e422d8d0e8b73040c4ab45b79fce2d4a16ac4231ff1086616a821889a300cc75b402980521342236c02908d9162e01489288b0700a44d14573805225e22b8c029119514c601489888a2f00a44aa44ff805224fa276c02913711376014887289a700a448844b5805223d2258c029132d120601489ba88ff00a44de41758b322d140ba4479834e36a2239c4671d8611a2226c66d20cd10fe26080970195104628f8e8488031a9c354801687ff047466043b5876a0fe2133c4c904cd0fe61988f14876b19547d941bd837a25b2017c02f13550d1e0638c62867f00a428b43259f7e1422190c321141218544ec43218c26185c4f0401980520062134c345136e27a20ecc6590b7106f64b089631e4e2412030c02900c1022e14b81d880db15cc19040299d8e00a4045847f126900be4d29065132500a613484d5011601b475683090052167c84b84db01021d1c23f890711d601c42b8402980520c940de86ab08e611fc335802f120d06f60de8ead08fe19a4877897e864b0c9426e84730cd60cfc42f8411177d0cfe7568a4d0e9e43bc43c432580521dfa150c15917ad05d60d3832d0f6605d4049c1a7065a1ecc04984cc822f2c544c9406d8f32045c03684ff08fe25ca036c117005201b44a382a1139212d417e899f167e0cfa08bc117005221ec43685dd10f212d41fc8868854309a42cd811780520c9421f832508e619ac08b84dd05420d1c47f87e3125d0d1e0148ce5096a17a2150c2a1068e3ab487785c8868f0a8408b832509fe3ab487787ce822f11cc3358029068e045c4e4434780520a8475690ef0fad0a8619283b5068e0a821dac0290ee90d1e67284ff0962264a192c02918da21d4430887b1afe1e8436a879b1aee0c94239866b10be14c46d8847910f2219c43790ef0e9d0b0e1da886e8553214420088be8477160c43c422d875e0002014cead07fe00a40d3820109da09a40a3822d0a0900a6763823b0052022c154844d120100a6161802884770d1c11d42c389da0b0c13443ff84d20ffc27682c3828e0b0c274823a880302d446243ff89a600a4036840080530ffc014848087ff) (q (ReplayFast.packedGroup 6 0x4322037c01b12bd015e00d895f028615ca026c4271b25012e18e857f20161db200dc01b13023a74025908d009a069484680d7009b25f4099804b02160c7402b82b1067a1cbc6bb804d10d2047c4bf809d02be24d423b8757090e01bc4b9409d92fe0894483404ba11a139c02b804b0bbe0ccc51d83ef013a25f474e85d71f820cbc2938a61067a1ccc36885e70b6a1b040aa820d1a2e0afc415825b07ae044455088010502405a0aac59105ce11dc000409da11a015c2ef80b70139042e025891e80af423408580570f4625ea08fc97f0a7225d202bc97b00ae25f408f88c110d20ac4025891f12e20c740aa897f097e187c5b9884112ea1ccc49a8a910dc602447b1897282ab012c48f859d120e0bcc0d0809904ba142208fc86900ae25f4025897120be1bbc39783bd02a9015e74e810b12f64234265873d09ce0ccc27a81e3021e3a52025c01b1302047c84682f310d2012c4bf8d851aa625c4460805701ae1cbc4be8d770f8e2d64715893512ea18442a9812188ee25da025c11f211a1a2c4bd833109ce175c02586b5118225cc49a85b50372100c4b8822b12fa0a943dd833c823f241c846810b06621d6c08f88c105ea084c846897f05ee015c397871b1aee2cec4b880d70462029c4be80df05622d644ba8a9109ed047e475811f12fa423408588690d1625ec5b987330da225cc20187bd1b39047e085908d06621d6c434897f14d60c644b8410b8036260202bd08d20860cf44a582b10901006e00d811f063e241c4b990691b61006e085811f02420c7c846833310d225ec4838d851b6225c43968d750036252c76a80b90001006e43481c71182042c4b984b1123e0c7c271811f120e36c43968d750d7a07cc104805711d601c4156827b07be06d40fe8bf118223e340f682530a96006a0dac8eb055a047c483810b066625f432681b5126a0b147c682a0841323ac04089f283e70c7c4b984e3021621a408f89071b621cb46ba86bd211a04844bd8d8512e210641f188eb01020a220e3c8690216047c18f84c30ee2241a085c10b12fd047e085897f0242047c2cf897a823f07cc49a908d0666047c460831310d22a143968d75038e252c76a800112e206d425f897d14be2b642d88611211a0ccc0008553010223ac4ba80710866301a0e3c11f1182020443488eb055a01c40fe897d038e06d20fec2b717fd047e0fe894b0ad621a439786ef023e1cbc846833303fa252c3968d751daa000414684e50dde04847128efb14f107f60fe897d21ae16aa0fec1fd061a0bdc18f83f318bd07f649a81f3821625fc090897b063e167c4b881e5897e1892085c10b05e604844bd859d120d042e090897b211a16740f2810b12e60c7c4be82b106721ccc371886912e2241c80488ea83cb166c4bd812183e607f40908887041207920fec1fd12fe082617b848883fb07cc2d385df11d60ccc108824e83e725c44758869211a405439986d1063e103c026810b1eb225f20f2c5a7114d071e17b81e4836b088c236831f0562187c265830f025a00ac199800109ca25d40798427079d06c633f8261021a19e474a8cdc82e305c46b386851ad505c634386831ad105566d389ce823f417c4b8410b823e0c7c08582f105460ce43968d7520ca25ca08fc01112f501ae39d838101f625d4460811f0216257c17d84bd07aa01fc308801f08e2252c4c08869057201fc008897b12e225dc48f81b50cca16f4035850d03fa1a6a08fc11f0472257a090cde71141042e39d8934820b3f0c0a240ef82860e02074c94b021a0a745e24089905e0f52022c4951b9d00ee0cd860510d5004635585df01120064264803b020a0f5430e815501de16742cd80af0d1a1a442c484a321de0c2c39d834f0d4612dc04080450242139400a83411e22042c1a4801101d1042e2ad810b06f60422008c17f03e605f4008412181020434085411f815e137c61a410b81f6042c08f864717720e7c5da411f8c3601cc08c8bcd178e14545e7410b815e03ec26f8654820b0514077c03b0d56177c04480190e76050c15e403b8d56177c04480190b3a1cec01d8419020a03bc0b883510bfa17e434d85570aaa16bc040834511d503be0a2803b020a1aac2ef8089003210642ce873b07aa12dc2ca85890bf2187404080170d3619847a2834501dd041631585f90d3903be07d80af021a3a541c084df185d00ee35585df011200644f8859d0e7604342cd834d010200ec0a18f8d01f6041201dc0890d56177c00c89f10b36042c040859d0e7600040a2803b02e203bc2b7837f0d3602a432485571296095c13486cd13ad042e35585df0112006439d859d1c7227c426484f5021a127404081051632010478e8370820b047c09085c708160dbc1fb82d710e1030e153829d148902262b885950b1205cc2ce859b072e0d3c351855f025a050c18b8fc102e218742b780ef01860964550869b1c7e041404484530862042c30940898abe05c41a7856f0b2a16240b986a3025a0c5c2b883970b3a030c12c869b020a156c264808901de31740a182090c02405c2788de506fd04160bd81c704dd030e2af85950b1205c42b781730d3615c408283970b2a16242af81711dbe16740778fc10c3a0c5c0a1812d02e60d3c35180bb018605ec22984311c96184a061c3970b3a157c2c4857102e215bc07781051dbe13247e080bb062e) (ReplayFast.packedGroup 6 0x220fec3f1001107ce241800883c70e7400441dd873600220ecc3a70011074e23a800883a30e5400441c7872600220ddc391001106e61c78008836b0e3400441b1871200220d4c387001106961c28008833b0eac0044199875200220cac3a50011061e2b3800883030bb40d441778bea18ba0bac20302e9009e101802681b3139406c4171810a0df20b6c5ed082105a622f860a82c713a4226415b8e7617220abc4c302b5009e196802682ab0ab4151829b13a50546291852a829f003c0c041379b6e1902087c4050001042626284e506b2109c6ca8555088e376c001814e816f000403f802c810b19741498109010a1cf40a88fbb026e043c3d181d11d263a3c05b8645057a1a5a087c155010a13a409b84cb09ea1cf4149810e82ab021427481370996107427a41378526051209ac399001104861f6848b07d1042608485c8823f39a4213860c822729c482041098cba042412181510a8e05b47dd8e9e82173d5c6f64109821213a426384f5001219741498fbb02da3ee416e82d3041e17a417081510d4a042c34981450102096c16483cb068a12bc22e90168217151c2ba8631066d04267dc82d305ba05b40a8873b021209443188e8482133ee416982dd02da054432e81090f0e3cbc34d410984821a4c2a38dfc820f11ec004408b8cae173a00ac015090a1234357808b0f1103de6ae8ccf08d6116400083d5005903be0d3830706520bba05ec0bd10e903a606981090cca392a070c7e511c501ce039800881af1ed400440cd88ba11841e640c19a220d1c5f340bd882e12642df88968153065443b408d81520022044c1dd001101de1ba800880df0d5402281d9018101b6036887080d701dc004406383a6002202bc2eb001100d61a280088037023403140158646135a004c06f0ae6002402b88c1002a25fc85489350f16037c77d8975006a25f400d8981169e0c0c4348b31012a25c448385191c2a153c3a185191c2a153c19586a5060a189c10d824d0692167c5a28112806b131431982bb0d5a35ec040819880371adc0048057118200544bf8efb12ea42a449a8b4f060615cc00d897b10d22cc404a8971120e1064103807915d606c200dc01512fe002402b88c1215224d41828b4f0122006c48f832910d2354c48382010c7e069c5a2823703a9006e434801b12960384475401b802a25fc02b88c1001242a449a83050f16037c10b82b506863cd447581570e0a0acc038819c802b002402b88c1002a24d43ae897501ca2df448385a712e204dc43440158012015c46082fb1e82038c260813512e2169c04489068013002449a8573002a132461f875d01ed00562b980150a3238542a784e70036002449a8973006a01e470e84270cce252c434806b0d1617dc48f80bf030e133c475406b884e10742b682271cfd005637b879500ae23044bf8d830ae6006c2628015001224d401a84e500b221a44be88eb056601c4341868717fe307c60d82b50af615da01ac0150069006e00a897d00ae23044bf8f3712e900560048935002a006c15d86970d3a01ac57d4089812a21a2035c2bb060a1f04434808111d601c403582170d6605a2035c4510eee03a200dc63301ad0056016801b060a0aec00a894b0cca085c34d83d118e229c42a681071bee1a242ba401b801224d200ac2930ae61bb43a88981003602e43448971123e21a44e68972801302240358009002a1bdc3ca86ed0e4235d402b88c112fe25ec4bb80bd1302175484287591296247c48382b90a0902f603585730de200244bb80571182038c231873d12961ddc4348295025201c4475408980d6002487780d712ed01ae0048035824225f2004c05711821bc438e8009129600d44be82450ae6184430a83d512fd00d614980091296005400dc6ed1aea25ec4c08eeb12e500262b984e5002a015c46082fb04461bc438e80890572199434b869b0c22148400d84c709ea00d41f784a50952109c21590a701de002487885a70e06163c2a6820b02ee084c218823301661bcc3718057118221a415380cd012a272a00dc2b90cca1a6c34b8521064e088c80286650d361a5c29080bd0036107403c401b80ae006c03586448113022407bc97d08fa25d2044c97d0ae6109c03c84c51c3a139400a86f70f2a015c460841d12f626044b98d990b7625fc1ea830b0b4217ac311828716f100d615c86650c861a6a00ac089006a0054379874b01ee25f435982b910d2241c4b9901b037625c207bc057118242bc01a4089811200d4355802d01af11c44ba40898446015c07d857301de005404486b3057202e426f80af186602040938b848113015c46080350dee1e546cc897c806b15cc02b88c105f61bc438e897f07aa1674008861112fa0aac071823511d605644834015806a0054008897e802b00d44a5821500ae230417d82230de21c742b9897d052e058c00a80ef011229ea00ac97d006a252c2b982230de21c7402b88c1098a035c12284770c220f5453f84e51b36109c6ca86530c6a148c256846701ee13ec0b88ec90029035e2cd897e806b00d4355894b0ae61bb44b8872101721e8c01685d5130100d602b88c10d56252c2b982230de21c74376872107720914308861512fa00d4015822300ae131406b810b09ca3654329863501ee13ec00a410b93021f7c01640d78a321a2c1498649005a098c48f409d812e)))) (q (q (ReplayFast.packedGroup 6 0x12d20c8c783067e33a2049c3130125063619681a71b1d06262728d06830f107c22c84551999060e09e82d882ef041c009416f9e0217cc0fc416583a60002061c0c313c60a544ea4159832a2e5a08bcc0703523042088cc1b0436301a07bc0f718ea086c63d40f78352071c63b40cb9836071c60840b99852086c616401b898a109c7aa801b095d02ce0598f0307fe2fc2022c079008a13941e68a108167348c0e88bf08137026c5f681d11a3d026e0da81d917d501de2728780806f00dc1b684f91d8101d61dd84570921015e11580f6807300e426e8205016601d402b887d1122225c70a85b50bee01dc088888e80ef00e426e80b3040a01d402b87a3112d01d601c84dd040e081403a814300fe385444081770bee1e8c44588b310b2137405788ab03fa026c6248187116e02140b8887100ee311a03ac0b30072081445a8883117600442cd85fb0bfa22e405f83db115a061c0fe8c7c80af015c01c84dd0bea3854059887a80af045c059803909ba081c10280cb111a220c03a88ad083202fc1ed80b90102015c7738349038502e60408add1106064c773808c80eb068426e81fd075a02e403a411183fa0442065c03909ba045c10387a30195045e059803909ba22d42f88e148223020403585f11829032e26e886b10be07f41d681a10172050c42840b9897e08f48068236816700e4102808110c22174436806b0be2170c60e408788e221c203ac14310b501be040808c807300e42cd8029017201ba014c075040e00a41038075028e00e426a83090692088c26d8205096a01c41538bd71d6a0be462c40758b9213fa01cc207007201d40578205010e02cc08880cb0ec203848008c20822302cc103803900ea1d840578205017e03840398b828167081c01c80750ec202bc03880b31dce04445c8820506922e3c08b85ff04362e5a08bc5fb172e015c0c88add1715044680080b28197081475a40b3810e081c01c80750ec202bc03880811711021e0438207007201d43b080af040a02fc0708073015b02045c14087840e00e403a8761015e081403885fb010202b45cb85f7031a02fc5cc8b8b1706021c1f28add1725021e0438205124502b604082131729021e102803900ea081c057876100e20d240438b8f032e17ec5cb40878ec23ad40438c27032e062461681c91845021e3b080b5118a130448581a1048d01d610381430b920cfc0a182070b920d242698087096a19a40388165187204445eb40398072050c298403991da081c0cd8983040a02fc0388207015e00e405a8349184e0acc461898d216200444c74039840a2482017c5c90d660aec1038afd05ba0b7c18381430102167c01780750c663c3c01c81d480eb0204017859f1e361a742fc8e09010200442cf803903aa00bc7878697047e01be0e9802c805f093416c8621005e043201cc63700720b62017c23f0306063a009c06f130a21bc01780ad1356264c00989650b061a2c492831d11e2090403a89a905ee0cd439986e3203902b605685b500ea26a4009896505ee23c415680b2815b004c4b288f110de01d44d4806f130a02b44d58d85121a01c4040802f17e2080c49284b1132502b62c1802f09ce34ac4a886c10c921a2c492801312ca01d44d482f711e20b0c05640b38f6e264a037c01312ca160c0178075135202cc4d5831f150a1cb46ba806f134e3d7c05c89a080df01d44d4801312ca21bc2c188f1016626ac542872d1aea0c7c038802f08320bdc05c89a1092613844a886bd1326167c2e1890d124a01bc49d8f8d02b202045ec40b38b061e8c0174075805e01d42cd898480eb160c017859d121a21bc04c88f10026259400889a7055e01c419289250d1626ac72a823513420fbc4f8402f80ea004c4b288f1202a1cb46ba802e80eb01d40f989a680eb02140e989a08027160c0a18117135201d44d3886f11e201c4009890d004202cc15988c7012a032c74c816e8197420c51e8c428167160c1ea852706161324486886f0b36050c4c2803b118e13bc26082ff0196067c0d080b3124a0ca4102850703f5045e009890d10de090c2c14013822e269443785830286231c00989a900fe169c4d589850472025c1888924802701d44d385830286231c861893b11e201d44d38117134a158c15981cb002625420e5c2b5078a350208bc86f11e201c42c1859d040e26a40a188c70606045c70a851907d61a2c2e28eb3132602fc1618925099e254421f81cb0b2e261208bc5830286231c2ce89a9040e01d44d389ab218624ec5758951213a264c04ec79b1e71004e43788f100e2095411380812106306c1008f2d0026249203ac58311e221bc03a89a9002201fc4d289ab013a09144a8409d82b624ec2c182b9028603ec46380e3054e327a03ac58300ea254439e82b9028626ac4638ae30f1235d404e890d0a0a045c492409d9aa621ba03ac58311e221bc04e89ab1c2a02144d0899300ea394403b80811821090e0a18d53118d02762c1824f134a264c121886f0b062b8c3c487911aea1d2c76a809d134202e44c2424f90de091654689928487050c46342418b060a6415789510e7a269a11ec2ff1f3d08de04d83c2846b126c19e4233898a144a084c4e502123d52115c45708aa336a004c3a10011089e2b28008844b0e8c004421b873e002203ac0750011084e204800884170ff4004420987f6) (q (ReplayFast.packedGroup 6 0xcb418987b300c203b402b80e700921d0c0b680c103fe000475b8f17082610bc22b8125024e2f4202bc00b004a1a6c34e8663088610f40f7806f002a04b40d3832d06261ecc26580e709e2164c6c94049802a0cb4331828b0d2e1a6c21e85470a9606240cd4025802a069c189812d0092002c0e5826d004a029c03084cb1d0e009c02b849d09e21114348806e80af0054265812d1b2610f416a86928093005401280a700160cb40308313099604b425382e9009211147438027039a006a024c6a905d23e5406a8e49048a0a3c27c851f0cca010e6e38034804b029c1b5800b014e009435480430a5205ca021c15116321a4a012c0150876010c0538b19025a069c19683130f66095403081b30996075c177826d04d60d6400080bb031e14a47428d930b5207fc2be84d11d4e012454c805709e2052c28d818708b604d4012853f0a8615146ad4135826a14fc2a28c0c826b053437f87010e7e1d143018bcf1dda303a05dc4f906d9029e005812d034e0cb418987b300c21d0c33180a703963924174863c814f069c196802b002a04b418987b30e86198c177826b06b2059201fc015099604b41e48738801704b40d3832d06261ecc12a80610366002c002800301e200fc019804101ce029c2d280bb03fe04ec08b40a78b660b1421181151d9a26dc1908d0119d634cc5fe8d3f0a761472049c1a70e8602ec03ec54f03fd013e0e58e4905d20a12005c061058a013c09683130b3e029c005801b03e2059400a859f099604b427286170b0a1f0c03e87190ba5006e0d38f5c80170054162832d034e07fc75b801b01a639240058f17076600ac03b401b865a0a2c14282e9043a072c00d8421011f15e4065401b802a139400d404f80c20b1409681a7065a0c4c3d98e8701ce024c145828505d208740e5808f03fe030400a8eb7058a00047d9804f09fa05aa047c31308f200540f88061022a0b1465b8e850a52366c0008497011e18e402e81259992115c69c40ef883a088a073c50f0999024e72480d3065a069c0608f17012607fa060c015099604b427286171b25024e00a84231d0a024c0fd8dd4812709f417a8daa809f013c0ab40618286005600a84dc805300a40cf8d188053067c0048bea8033000c73840158292051c0cb801500c217440148190802b024c2e88149005200540a38fef00320be46374019864e0c1c00c4093829200540a383271fde0c1c2e880bf0033024c0d385cb0f66063a00ac5d10292018400c82c107d6005200cc1470386174411f814900c200a406086930ba20524014806103860304040859f0b32177c00c86ab01ce237c0db841b06da0232073c0e702920d042e8802900c2070c06080811fde1a9c30480ef038a05fc64184b481cf17440a4802900c2070c060823f0d350306040823f0b3e065c183856f0df60b440c780e706960b7c06081d5086a0f82060c13d017e2ec409280c081cf10ac040869101ce183c17282191fda04f4225813481cf3c1c85f90bd01ce05020e1c1d30039005628b806109fe13b423f85d10bbe006400a814883631e5c1669018832f050c0cb415788ee23e209cc42d140104ce0ce819517d904465f781d91a490396088819d00123542071c0e316d6067456440e383b20654566409d88fa004a036c0e309ba007c072806d10ca11f400984c5084e055c04e886c80db219443886b70cf201b4081810d19b9039600f887681c7039443a803915d6007c43b88631b321e4c37a813301c62182099c03915d6218c43b8d990e161e22071c1330ad22924071822881cb21ac43683031f2e1e44368874b0f121d4426083ad07ea16ec2718f690bc606c41f3401f81ca04e400f40f585720c14319821715d61ab407a85db049504e6877821501be038c3568862803f007c43240e5803e219412784dd10d6062c43a80e5057204cc30d82150e7a130433289f10d360fbc2ae886310f604e437986d10bca16ec43640e582b60394009418b8022007c435887910da21941d681fd0d66070c42f401f89ba007c877818b04aa08bc15d86330d3a1a5c2a4824d01be0852126c4c50bd210a46da422f90c6038c10a401f8026007c0ad80e581ca08562b48878803f085426e886b09820f54308801f10c50856431886b0982007c30c8878831721ac260824d09ba01fc43c808510e2137428c864910c63d0410a80e3052a040c376822f0dd21c8442e818b04c9093626e824d010a093e43884710025093615d8e1509ce18cc7558fd90d3907d60d3853303e9091e1f7807304f5073629381cc848b05cc1474155819e1b9c4e640c382aa030a121c3c70082110453742418a8e3fe211ec1f30151045e08b81d10012352a0fdcd3507f23a3a09acdf903f604d48688c031e0606a46044135836a04d46008bb51e0604645e342378a56110411ac4f9045708040068dda844f12ec35f422595f6047a111c2250446078c0ee8bf8844b34bc5fb82251a75088e5f981991a61084e47488f711de23f47da88ec840f39447a286c8840b13946de88371401080627d8365076d07ee0918009033a07646508df9194507e60fc8d4f03b2301a0fcc1350012305a041c6650105070e2608f20802b193c30a82fd0029032e06581d10385072e0d3832d1b0e0a420e4c3c70881070e608819d1ab106861838e46833f07440d48be883373c5c0ff419780e2) (ReplayFast.packedGroup 6 0x13621380fc808b015c0264015808a0052081ce27002903fe119801481fb0d8400a407780ee005207cc189002903c6084801481df3db400a40b7816e0052075c3630029036606c801481d318d400a40e79d56005206ec171002903561da801481a70fe400a40c384720052060cd35002902ee2248014814f1cd400a40a38fd60052050c0ff0029027e12d801481271a2c00a407f8e7a005203ec519002901ee37e801480f3366c00a40759b2a0052037c3d5002901a66cb801480cb389400a405f80fe005202ece150029016e272801480af131400a405389ce0052027c4190029010e27a8014807f13cc00a403389e20052013c4cb0029009626480148037131c00a400f833a086c5f4400b80f20052003c015099604b40d3831300c2001c019800f18ba002c6cb83c100360cb43d9817b043a14f417784a71bd603741418b55216e045200dc2bd021a060a005c00f0066001c0308313025a392c00582c5003636f4061802480370c4c0d3801b001e04b4003827f00c2002c16280331c9600046e1811500e9006e030800b062604b417482e300dd002e00a84cb0626003c62e8033000e018400582bd0626069c096826f02f63a1c200812d034e0cb418987b3004e1d0c02985290a4e010a005c0150066003c265831318ba001c03081a7025a00fc061832d0f6605ec005827f02620f0400d81ed002a099c85b8017035603c446f86968017100428f8529001500fe019800f1c960c4c0308001000e069c0968dc300ea155c0c2827f1692115c5824025800200fc02e8074801f013c030800702f2030c15e817d00b60194034800f00660004189812d00be009403a801b0cfa37843538ddc809f001c02d806500c205e415e82d88067005400380610626132c0198d970c7637a4027817900ca0af4012404f802a0f043e9842d040900ce00a80070066000c03480650c2e2802019c0150066001c0308313099604b462e83c10036080c0f681eb00f6013c07e80a10bc20302027c015025a0c4c03080070066132c62e83c1003607ac272804f00f6069c078807d1bba079c25386a7040a11a423288df04e6015c34c407d834e013c1748221043e09bc0bd86db11be401c34c407b858a01bc13c804880370c4c0d3801b01e21442037c2c5034e0bbc08a8b54809f0a0c74080488067001c0079091085a034c0198185009e09d4024404f802a13942344033802a13942ab855908dd009674382d88017370c01a4007800e018400582bf01f202041af804917fe3d240e88d3880170204019835f002a001c03d8e611c92013c2728dcd0f7200cc040800b099613d4012806f018101ee01980718102012631c812706ed0096101881d0f1a287416c8025009101be02786610cae1d0a027c0330102002c0038061062604b4037823100be04340008071009e040c1d7895b0a822572037c007021a0184000803301020c4c09682d900be01bc027807180f601c443d886707b2218a038c07111d223941ec88fc80f7219403888e680df001c03080010016102c08183af1266256c3d581e480bf00541fc805d9bc2059a027c0c3178900ce0038061057900c60188c2517a100c6091811d1921009600a84f1103a10343c687410c2e11a2005c007001600940198015006241fc03d805d0d022802019c0150062018415f80f906261cd403d805d007d009600a8025000e018400582bf01f2169c1898735006600fa024c01509ca04e416c8f5501f900fe000810d0cf201d2019c0150b3a139401981610d021192019c01509ca1a8c265812d006a0d4437e8e27053e00346c04025800e018400582bf01f2169c2ce802500663b340774033804a0afc07c859d0a9603ba012c351036e384a005c0070016005413385550a96018419d400b802a099c2d38fc306a216740038061010200d42a4800b080e0432005c46b02c9001e00a81a7065a001c2d3800b1f86099c1a88025006228740ff85470aa200d2012c0150016001c13385a71f860d44097832d0626069c2f084eb1b2e073c0fb8dd9031a151c01a400b802a001c097832d025a069c0f38313001600946cb83c100be073c40d4025802a0cb409681a7000e079c005827d025e167418984cb004a3b3426c854b03fe3c5c37e838a804b002c00385a7034e0cb401281b71d76167420e8e130119009600a8313099604b41c5400b802a001c1968313034e132c096800b0c7603c41c5400b802a001c2ce8061058a0a2c20a85a706261cd409681a7065a1ecc2d1816b0db6153c0ff8eb7136e084a003c0150626001c6cb812d00c2132c31d809f00160b1408a802502ce00cc04082d88067005413e8e3a804b069c19687b3193e00940198e2902462ffa019c32d05160b6433a8eb700f9009664f878502323322005c0150626001c6cb82310e7a0cb40d38175039e108c6ea81f6800f04b40d3832d06261ecc0058025000e000c07880a30066010407388df009e01bc024835b007e010e3498663008500fe00a84cb025a1a3c28f828f05d2024c278803f01d5024e00a84f5093e0f7416a4049865a199423586930a960122037c0151b6e09dc13582ef094e062434980578a3e0922027c0410066000c02780e90d2d01260d387430091013e0018005065a069c145844f0cc6024c0018043009305b40a94025865a0c4c0968025009e002c012812d034e))) (q (ReplayFast.packedGroup 6 0x332a01fc08103a22f4201dc21b038e067401d8cca807b00e40068cd4807300e466881bb01022f4201cc03d0072332c1f7800b9bbe2864001800b14dd00f601c8ccb19ae06640dc803b97a239bc668403982920d741f781e301c63b8c5e84037878e181c29684af087204aa016c037038e00b201bcacd03a22d8a016c19d15890076000806f0059005600a801d028900560408015019600dc00e8081007202cc107821102be001a01cc037003a020400a8039041e084400380a51ee2045a01cc081016500de0408015000a04f200ec01d00b600e4032814302ed007600e81d3006d007601c80810af22bec120807d0076074c083802d003a043c0ad806f01f62a4c55186910b76143201dc1d3020e043c54f40398102005406540378b3600b2017c01b008500861188144802b020400a80e51432152c02d802f0a4a0082017c0650ae9008677f8ee31ba62dd200ac0151432016c017401587a600dc7378dd315820b2c0108e7b032a07645678039002a1b847a280c5028221c200ac1d91cde065456780148073033402840379cde0f4c00f402f80ca3c6200fc1330221004618282bb064e085c33283530106044c802400d883a00160278011001a00e403085f9003e01cc5a28081065200140d38307026a3fb401a4005815e00ec002401f802200340308093009e00fc0364005972e2abc0e3821b172600145c8400d801a0204008811701ca374c2ff816e801b0034020801e801b013c00685d9010239c4065401f801a020409d400d809e0034075803d009e00340758145025a0204034809f04b20b6c0028139084e01d4078807b1cc203e4138400d80660514013812d009e004409f8e591bfe14ac0f0842701da003401584ae801b13e4255820104563a2c00681ad1eaa036414082ee8023007c030804f006e01cc1f7804700221f244b0891d03e625ac017815512dd0046029823d009e00dc05a8011047612fc017858d0ee5014e01b804f008e01cc1f780cf0dbe1b8c3a8873301120234048805312b20a6c8629043122a0bdc2ce89c480a7014c70e8d2b016e16d406b4091806e0ac4123408d96e6271c4c689cd1259022637187330022022404682f7005e163419a82ad11f9023601789c881131b8c39986df0ea22a144c789cd125d011e01b807307de258c023899f0112033c371873316e62a144cd801113390226023899f006e013c4b18983124601cc00f83ef01121f445b98e550e6603a4371814d01a2167404c890a811300dc027898300e6007c09683ef002226746c284bf150a242c52f802b0e661cc4189861100661b8c23180d1012201a406f80890252074c083810101d2004c7aa800500f1022615680e0808f0fbc027801f006e01cc4b189231306011c0e980e9010a08f2023c0cf0dc61ccc023890b0b3a267417b8b732086266c03f894e808f0bcc1679043133a011c4a74037803e05444368861006e21ec58a805d8f42013636a901510b900de430831d009e21ac43683ad003e0fbc0178877056200dc43c84bf05ee187c19c80130e5e1d246bb875720ea218c3088a9101e60efa01bc86d003e17f402380a1016e02ec08682d7011100be04281d3016d007e0a2804f005e00dc00f823c807f013c4358851098221b41d683ef0b3a00ec7958a48805f013c0398037028a00e415480b5012e020401780af171900be01f8033028a00e401b804f060e074c083823d01d2004c01781a1084e06047f6804d029e37340634037809e0584039805d017e02ac0468b83006e3b8c05c408d82c202ac02e8373017e013c0468921012e22fa046c04f07de023405680971306170c3a98120815b230c3d488c480bb03dc0568145009e00ec2ce806d0bde0172056c081015903de07b8161809e0514428818b024707cc43b40f781ee02fc02780ab185602b473a81c7185903de05f85f901ed02b603980bf174a02fc03981c70bf22e9a055c04f00e602fc0558ce7015a2e940918f09038e2e9a091c04f19ce01cc05f80ab024602b65588ab3009e00146ef8ba304362e9a046c5ef009e01cc056808d00ba0512046c991012e234a00cc08d0032018a0aeca19022d05662bc80e482af3c0c08b415381f60d7a0a8c06110cd048e5d181a91749046608c81231a9504660d48118816b260c05a8920828307640a0819508b22f32062c2cb018a064a063c05b08e5031606280c702b105364b18983133a266c18f82f7097e0ac430f833900261cbc6bb875720ea24e430881e0829716e44d7414983ba335a071c0e319a1051e106800e8287016c112401f803e2142074cff710e101ae039806b10b901b643d887900da2142045c0330486054200bc05b01160ec428f8016800b176402d814301d600140018ddb02ba13e41b4843901d1050e11b8dfe828306540ec8c18827b04f40ec81d11aad04f660881b5182d04ee6db8030827337e406541359ba607d2098c1bf018104be28084f90966373207fc0c101a63a4a071cccb034a3352007c00f1a3600245f740559be6010a00cc0550032377a02ac0550bb200ac213805b00ae038c257823506da14ac00180fe80ab37e41b4805506d613e455e806280b3016c02b8058824f03542bc41258a6e21d2091c21b1ab104660e38d5081ff015c07f80e3000a170208ac209041621d2022c05b00890426467898d091e266a07ec37300f5) (q (ReplayFast.packedGroup 6 0x12c49640079bce169c48a4001800600440008009138a271c17b800a80030044199800d00023874001800f122a00444e289590c5a2b2c3978d77003a0024001899b04120014008815f000e02a40358014801f0024001899b138a0044199800d000204b4002800f12b218b456582270e5e004c6bb804f1c56184403c83c70035003e10486710fc216d400783010ef2121c24284bb0ea20f9c07e8012801b1144008833302c9002e6b8899a800b003400883330015000e00c801100060ccc0058005005604b400b80810062022c1af40199d3a004200bc0050b0e00ea005c00b00a9003e80c800e802b09ec00740098022006400780390012244c00f8db10e5e35dc00a898b04be418404c815b119a25047e18fc1002e004a00ac0150085007e01c831f0636008a00bc6110cb5002619981450072005c09280bf0012032485240098072021403f8008802f00e400b8007003e270c0428009821a052c004401f8072255c0ad89c115961cbc6bb872d1aea0ccc76a800115b200763df8012803300e44df40118072006400e8011137d007600e8144802f04b400b401d80720064030896880330074030896b003e009401380190041009e007803900162584207801f12de1a840968027120a026401486a31f863f040e080130c3a15841bc84b9095e10944b183ad0b76138c5bb8728805306f4007401980c2007c003815b0031009600e8061002a23a2010c039001e25bc48e85bd017e1f24852401f80fe0214086822d001100760a2800f0022266c467801d122a354c17f8095138a017c4e385bb0361007600780111336007402f85a70082271c4c687a9125900760078011138a042400a88f8803300e44b1896d12de25a44b08033001d005e0ed8006801f01a4199800f002e041400c8012802f005c43b401990da0064199803d10f600e4007801710ea41943d086d5202a2be443f815b10c5006600b8877010a021a007c879001e21ac59d804d0f29005e04e80650016005c0078427003a0064232867310c9006601c854b00b2006200ec3331ff600e400780450666002c351842700ae3fec0a284af062e16040d74017866611dc0008017013a007412a82b1001600e400f8315084e009433f875d01de168c0a282bf000e188c14380bd1a85007e0058315084e009421b81e90a060a1c250401d801600e4007833308ee000404e8427002e1a8c0128e9d025a12bc2c080470b59005e007886b034621e2007c01700ba01a4199801d001e037404081190052147c06a400f80d20ccc02e8017001e00740108039010215e400f4021807201640ac401d80160074017401b8036028a00ec06906663fec005800f06ca017435281c9004200b400e803a805b00e40348017066601742bc8053000a08341f04021801e0d9c7148002803f00e40058035028e0cc4103400f8006005c02e80690666003c028801f004200b401b803f01a600a601c820d005100fe01c800b0d4a006c2918053025608345a28f0b013500de01c80fe805b002c01c805d001e014400f80210d4a006c031802d006a0f1c25780db01fe0d6a010c00b0d4a006c0b480490041007e007805100ba007c01f86c70231007e03f907e801f0204034833300ba005c007801e8043016c031401f80720174042808e801f00e400586a500360e0c0338f0308ba376c75e81630fc21b2410682e103be007c25783c7001d005e02e8017003b000c1c180671d7a030200bc05d0d4a006c01080a3010a0074036800b0036046400b802d006d0076010801d00de0464297801680df0174036c51f0b261c0c0984021807e00ea00ec01d00da017438180c0803b01b400e80050d350076034833300ba01b4010801d10e10086005807b1cd21ee46ed8ebd025e0082036c03900ba01bc01d855d0af2147c06a80690b4e01b2037c383000500ee01d80ca80bb21ec01c806910ea21b402e906480db00e443a886d10f221842df8115021501a643380110245019623b887080b700d40168f0a80a7024c093404f80ae0d5a024c03915f5011e02b8fd0808700e447b40418b4e030a01fc0390af100f6433831f10f500ce2dd840f0f2e0b1c6c44011800a0184008803300e20434730803d20fe002c0738057005616dc1af81c90f9a190201ec00b00660034073403380c200cc55d80111b9a000a019c011000641fc1af40118066199434d851f00c200e400880810aea152c03d8152806701c470c835f1b6e018409b80f50161007623b88768017000c019805b1c32002a00bc69d000b005c002801d007704643638002803b001400b80ca800b00140288002800b020400b80050032016c00d80430056000c072845d078e00742574019883a006201cc0810009005e3488039002d0016002800a8073020400580050072050c2854039810200c60ab80028047255c03f89c280070204001800b827a07e400580231abe076460d4023833a065460b401d95aa06745b740038006039401880411fc5000e0018373022e00c472c804114de040c00bc1d30039000e0048023002e000c6ef4017800a005c2bc815d00b60124083868f1cd2004a00bc0050af2002400b8023823a304200bce7114de0f1c0158a1900b6047c03b802302362b52004cb0f161a00e466a8005007a00ec66b803f19a2152c6ef85791dc628640018bd100b6005c3c0800914de) (ReplayFast.packedGroup 1 0x3e600441998145000a000c004801100020c5c4cd8007138e169c05389150152))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22678 : (runProg 6 (evenMask 217) (s22678,get4 s22678 0) p22678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h44 h64 h72 h76 h79 h80 h84 h100 h103 h108 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s22678 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4236 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1229,(R (R Z5392 u84 84) u103 103),Z1229,Z1229⟩,⟨Z2039,Z6839,Z2039,Z2039⟩,(R Z2891 u128 128)⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z4797 u72 72) u84 84),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1405,(R Z5778 u100 100),Z1405,Z1405⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z7151 u64 64) u128 128),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3054⟩,⟨⟨Z512,(R (R Z5209 u15 15) u79 79),Z512,Z512⟩,⟨(R u29 Z1509 29),Z6238,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z7585,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3505⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5276 u15 15) u79 79) u100 100),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6712 u64 64) u128 128),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u118 (R u113 Z2713 113) 118),Z3848⟩⟩,⟨⟨⟨Z35,(R Z4306 u84 84),Z35,Z35⟩,⟨Z1304,(R Z5471 u100 100),Z1304,Z1304⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6887,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z2976⟩,⟨⟨Z283,(R (R (R Z4860 u72 72) u100 100) u103 103),Z283,Z283⟩,⟨(R u12 Z1423 12),Z5840,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2320 109),Z7249,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u12 Z579 12),(R (R Z5226 u15 15) u79 79),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1564 29),Z6392,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),(R Z7654 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩,⟨⟨(R u29 Z1044 29),(R (R Z5292 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1833 44),Z6737,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u118 Z2777 118),Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4518,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1348,Z5584,Z1348,Z1348⟩,⟨Z2180,(R Z6976 u24 24),Z2180,Z2180⟩,Z2995⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z5063 u15 15) u79 79) u100 100),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5986,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2338 45),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z722,(R (R Z5243 u15 15) u79 79),Z722,Z722⟩,⟨(R u80 Z1638 80),(R Z6480 u24 24),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2589 49),(R (R Z7722 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3642⟩,⟨⟨(R u118 Z1125 118),(R (R Z5308 u15 15) u79 79),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1947 u54 54),Z6765,(R Z1947 u54 54),(R Z1947 u54 54)⟩,Z2801,(R (R Z4122 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4770 u15 15) u72 72) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1382,(R Z5653 u100 100),Z1382,Z1382⟩,⟨Z2233,Z7101,Z2233,Z2233⟩,Z3033⟩,⟨⟨(R u12 Z462 12),(R (R (R Z5193 u15 15) u79 79) u84 84),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1491 93),Z6105,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2394 45),Z7490,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3393⟩,⟨⟨Z927,(R (R Z5259 u15 15) u79 79),Z927,Z927⟩,⟨Z1735,Z6572,Z1735,Z1735⟩,⟨Z2645,(R (R Z7814 u64 64) u128 128),Z2645,Z2645⟩,Z3758⟩,⟨⟨(R Z1171 u24 24),(R Z5350 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1984,Z6810,Z1984,Z1984⟩,Z2846,(R (R Z4203 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4243 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5401 u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2043,Z6848,Z2043,Z2043⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4805 u72 72) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1409,Z5804,Z1409,Z1409⟩,⟨(R u45 Z2301 45),Z7177,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u44 Z3072 44)⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5213 u15 15) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1529 93),Z6272,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3528⟩,⟨⟨Z991,(R (R Z5280 u15 15) u79 79),Z991,Z991⟩,⟨Z1821,Z6717,Z1821,Z1821⟩,(R u118 Z2762 118),Z3873⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4323,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1322,Z5494,Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z6891,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2983⟩,⟨⟨(R Z294 u72 72),(R Z4872 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1428,Z5857,Z1428,Z1428⟩,⟨(R u109 Z2324 109),Z7290,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z5230 u15 15) u79 79),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1581 93),(R Z6404 u24 24),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3594⟩,⟨⟨(R u93 Z1076 93),(R (R Z5296 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,(R (R Z6747 u64 64) u128 128),Z1837,Z1837⟩,(R u118 Z2781 118),(R (R Z3986 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4546,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1354,Z5593,Z1354,Z1354⟩,⟨(R Z2185 u108 108),Z7010,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2999⟩,⟨⟨Z366,(R (R Z5067 u15 15) u79 79),Z366,Z366⟩,⟨(R u29 Z1470 29),Z5998,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2358 109),(R (R Z7352 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3263⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z5247 u15 15) u79 79),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u80 Z1649 80),Z6500,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2603 113),Z7735,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3672⟩,⟨⟨Z1133,(R (R Z5312 u15 15) u79 79),Z1133,Z1133⟩,⟨(R u118 Z1953 118),Z6770,(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2818,Z4138⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4774 u15 15) u72 72) u79 79) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1388,Z5695,Z1388,Z1388⟩,⟨(R Z2238 u108 108),(R Z7110 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3038⟩,⟨⟨Z478,(R (R (R Z5197 u15 15) u79 79) u84 84),Z478,Z478⟩,⟨(R u93 Z1495 93),Z6170,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3433⟩,⟨⟨(R Z932 u84 84),(R (R Z5264 u15 15) u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1759 u100 100),(R (R Z6600 u64 64) u128 128),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2649,(R (R Z7842 u64 64) u128 128),Z2649,Z2649⟩,Z3763⟩,⟨⟨Z1178,(R (R Z5363 u84 84) u100 100),Z1178,Z1178⟩,⟨Z2000,(R Z6819 u24 24),Z2000,Z2000⟩,(R (R Z2865 u24 24) u64 64),(R (R (R Z4215 u15 15) u79 79) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4251 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5409 u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2047,(R (R Z6855 u64 64) u128 128),Z2047,Z2047⟩,Z2946⟩,⟨⟨Z247,(R (R Z4818 u72 72) u103 103),Z247,Z247⟩,⟨Z1413,Z5809,Z1413,Z1413⟩,⟨(R u45 Z2312 45),(R (R Z7187 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3093⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5217 u15 15) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1533 93),Z6350,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,(R Z7635 u24 24),Z2522,Z2522⟩,Z3534⟩,⟨⟨Z998,(R (R Z5284 u15 15) u79 79),Z998,Z998⟩,⟨Z1825,Z6721,Z1825,Z1825⟩,(R u118 Z2769 118),Z3877⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4418,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1329,(R Z5560 u103 103),Z1329,Z1329⟩,⟨Z2136,(R Z6905 u24 24),Z2136,Z2136⟩,Z2987⟩,⟨⟨(R Z299 u72 72),(R (R Z4880 u72 72) u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u12 Z1432 12),Z5958,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2330 45),Z7318,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5234 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),Z6434,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),Z7691,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3616⟩,⟨⟨Z1091,(R (R Z5300 u15 15) u79 79),Z1091,Z1091⟩,⟨(R u109 Z1905 109),(R Z6752 u24 24),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u118 Z2785 118),(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4751 u15 15) u72 72) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1358,(R Z5610 u100 100),Z1358,Z1358⟩,⟨Z2189,(R Z7041 u24 24),Z2189,Z2189⟩,Z3009⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5071 u15 15) u79 79),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1483 29),Z6020,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2362 109),(R (R Z7369 u64 64) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3335⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5251 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6524,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3680⟩,⟨⟨(R u118 Z1139 118),(R (R Z5332 u84 84) u103 103),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1960 118),(R (R Z6778 u64 64) u128 128),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z2831,Z4175⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R (R Z4778 u15 15) u72 72) u79 79),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1393,Z5744,Z1393,Z1393⟩,⟨(R u44 (R u12 Z2246 12) 44),Z7122,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3044⟩,⟨⟨Z503,(R (R (R Z5201 u15 15) u79 79) u84 84),Z503,Z503⟩,⟨(R u29 Z1501 29),(R Z6188 u24 24),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2470 80),(R (R Z7545 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3454⟩,⟨⟨Z941,(R (R (R Z5268 u15 15) u79 79) u100 100),Z941,Z941⟩,⟨Z1763,(R (R Z6672 u64 64) u128 128),Z1763,Z1763⟩,Z2665,Z3793⟩,⟨⟨Z1184,(R (R Z5375 u84 84) u100 100),Z1184,Z1184⟩,⟨Z2031,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2031,Z2031⟩,(R u118 Z2870 118),(R (R (R Z4222 u15 15) u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4270 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1286 93),Z5438,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2070,Z6872,Z2070,Z2070⟩,Z2965⟩,⟨⟨Z263,(R Z4831 u72 72),Z263,Z263⟩,⟨Z1418,(R Z5827 u103 103),Z1418,Z1418⟩,⟨(R u109 Z2316 109),Z7240,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z5221 u15 15) u79 79),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1553,Z6358,Z1553,Z1553⟩,⟨(R u49 Z2530 49),(R Z7643 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3543⟩,⟨⟨Z1005,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1005,Z1005⟩,⟨(R u44 Z1829 44),Z6727,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u118 Z2773 118),Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4470,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1337,Z5576,Z1337,Z1337⟩,⟨Z2170,Z6948,Z2170,Z2170⟩,Z2991⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4902 u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1446,Z5974,Z1446,Z1446⟩,⟨(R u45 Z2334 45),(R (R Z7331 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5239 u15 15) u79 79) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6451 u24 24),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2578 49),(R (R Z7704 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3620⟩,⟨⟨(R (R Z1118 u24 24) u54 54),(R (R Z5304 u15 15) u79 79),(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,⟨Z1924,Z6758,Z1924,Z1924⟩,Z2794,(R Z4039 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4766 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1369,Z5638,Z1369,Z1369⟩,⟨(R u44 Z2199 44),Z7084,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3029⟩,⟨⟨(R u65 Z446 65),Z5121,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),Z6030,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,(R (R Z7394 u64 64) u128 128),Z2382,Z2382⟩,Z3351⟩,⟨⟨Z894,(R (R Z5255 u15 15) u79 79),Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6554,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3738⟩,⟨⟨Z1161,(R Z5345 u84 84),Z1161,Z1161⟩,⟨(R u118 Z1967 118),(R (R Z6805 u64 64) u128 128),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R Z2837 u103 103),(R (R Z4195 u15 15) u79 79)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4782 u15 15) u72 72) u79 79),Z164,Z164⟩,⟨Z1400,(R Z5770 u100 100),Z1400,Z1400⟩,⟨(R u44 (R u12 Z2255 12) 44),Z7137,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3048⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5205 u15 15) u79 79) u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1505 29),Z6212,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R Z7570 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩,⟨⟨Z979,(R (R (R Z5272 u15 15) u79 79) u100 100),Z979,Z979⟩,⟨Z1789,(R (R Z6698 u64 64) u128 128),Z1789,Z1789⟩,(R (R Z2679 u84 84) u100 100),Z3826⟩,⟨⟨Z1197,(R (R Z5380 u84 84) u100 100),Z1197,Z1197⟩,⟨Z2035,Z6833,Z2035,Z2035⟩,(R u118 Z2878 118),(R (R Z4230 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4238 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1231,(R Z5397 u84 84),Z1231,Z1231⟩,⟨Z2040,Z6840,Z2040,Z2040⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R Z4798 u72 72) u84 84),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1406,(R Z5790 u103 103),Z1406,Z1406⟩,⟨(R u44 (R u12 Z2262 12) 44),(R (R Z7162 u64 64) u128 128),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,(R u44 Z3055 44)⟩,⟨⟨(R u12 Z522 12),(R (R Z5210 u15 15) u79 79),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1510 29),(R Z6248 u24 24),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3506⟩,⟨⟨(R Z985 u84 84),(R (R (R Z5277 u15 15) u79 79) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1817 u103 103),Z6713,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u118 (R u113 Z2714 113) 118),Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4310 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1307,(R Z5482 u103 103),Z1307,Z1307⟩,⟨(R (R Z2082 u72 72) u100 100),Z6888,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,Z2978⟩,⟨⟨Z290,(R (R Z4863 u72 72) u100 100),Z290,Z290⟩,⟨(R u12 Z1425 12),Z5842,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2321 109),Z7266,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R (R Z5227 u15 15) u79 79) u103 103),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1566 29),(R (R Z6398 u64 64) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2551 113),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩,⟨⟨(R u29 Z1050 29),(R (R Z5293 u15 15) u79 79),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1834,Z6738,Z1834,Z1834⟩,(R u118 Z2778 118),(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4522 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1349,Z5586,Z1349,Z1349⟩,⟨Z2182,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2182,Z2182⟩,Z2996⟩,⟨⟨Z354,(R (R Z5064 u15 15) u79 79),Z354,Z354⟩,⟨(R (R Z1464 u76 76) u84 84),Z5992,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2339 45),Z7344,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u80 Z819 80),(R (R Z5244 u15 15) u79 79),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1640 80),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2590 49),(R (R Z7729 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3644⟩,⟨⟨Z1127,(R (R Z5309 u15 15) u79 79),Z1127,Z1127⟩,⟨(R Z1948 u54 54),Z6766,(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2807,(R (R Z4123 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4771 u15 15) u72 72) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1383,Z5660,Z1383,Z1383⟩,⟨Z2235,(R Z7107 u24 24),Z2235,Z2235⟩,Z3034⟩,⟨⟨(R u12 Z471 12),(R (R (R Z5194 u15 15) u79 79) u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1492 93),Z6138,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2396 45),(R (R Z7500 u64 64) u128 128),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3395⟩,⟨⟨Z929,(R (R (R Z5260 u15 15) u79 79) u103 103),Z929,Z929⟩,⟨Z1736,Z6578,Z1736,Z1736⟩,⟨Z2646,(R (R Z7816 u64 64) u128 128),Z2646,Z2646⟩,Z3759⟩,⟨⟨(R Z1172 u24 24),(R Z5352 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1987,Z6812,Z1987,Z1987⟩,(R (R Z2861 u54 54) u64 64),(R (R Z4206 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4246 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5403 u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2044,Z6850,Z2044,Z2044⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z232 65),(R Z4811 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1410,Z5806,Z1410,Z1410⟩,⟨(R u45 Z2303 45),Z7180,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3080⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R (R Z5214 u15 15) u79 79) u103 103),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1530 93),Z6284,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2517 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3530⟩,⟨⟨Z992,(R (R Z5281 u15 15) u79 79),Z992,Z992⟩,⟨Z1822,Z6718,Z1822,Z1822⟩,(R u118 Z2763 118),Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4326,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1323,Z5496,Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z6892,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2984⟩,⟨⟨(R Z295 u72 72),(R Z4874 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u12 Z1429 12),Z5859,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2325 109),(R Z7308 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3158⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5231 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1583 93),Z6406,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R (R Z7684 u24 24) u64 64) u128 128),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3613⟩,⟨⟨(R u93 Z1077 93),(R (R Z5297 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1838 44),Z6748,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u118 Z2782 118),(R Z3991 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4559 u100 100) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1355,Z5595,Z1355,Z1355⟩,⟨(R Z2186 u108 108),(R (R Z7015 u64 64) u128 128),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3000⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5068 u15 15) u79 79),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1473 29),Z6000,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),(R (R Z7361 u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5248 u15 15) u79 79) u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u128 128),Z6510,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2604 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3675⟩,⟨⟨(R u118 Z1134 118),(R (R Z5317 u84 84) u100 100),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1954,Z6771,Z1954,Z1954⟩,Z2820,Z4146⟩⟩,⟨⟨⟨Z141,(R (R (R Z4775 u15 15) u72 72) u79 79),Z141,Z141⟩,⟨Z1389,Z5699,Z1389,Z1389⟩,⟨(R Z2239 u108 108),(R Z7112 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3041⟩,⟨⟨Z491,(R (R (R (R Z5198 u15 15) u79 79) u84 84) u100 100),Z491,Z491⟩,⟨(R u93 Z1496 93),Z6172,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z7519,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3434⟩,⟨⟨(R Z933 u84 84),(R (R Z5265 u15 15) u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1760 u100 100),Z6606,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2651,(R (R Z7852 u64 64) u128 128),Z2651,Z2651⟩,Z3764⟩,⟨⟨Z1179,(R Z5368 u84 84),Z1179,Z1179⟩,⟨Z2001,(R Z6820 u24 24),Z2001,Z2001⟩,(R (R (R Z2866 u24 24) u54 54) u64 64),(R (R (R Z4216 u15 15) u79 79) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4254 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,(R Z5410 u84 84),Z1254,Z1254⟩,⟨Z2048,Z6857,Z2048,Z2048⟩,Z2958⟩,⟨⟨Z250,(R Z4822 u72 72),Z250,Z250⟩,⟨Z1414,(R Z5817 u103 103),Z1414,Z1414⟩,⟨(R u109 Z2313 109),Z7224,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R Z564 u79 79),(R (R Z5218 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1534 93),(R Z6353 u24 24),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2524 49),(R Z7637 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3536⟩,⟨⟨Z999,(R (R (R Z5285 u15 15) u79 79) u103 103),Z999,Z999⟩,⟨(R u44 Z1826 44),Z6722,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u118 Z2770 118),Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4422,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1330,(R Z5561 u103 103),Z1330,Z1330⟩,⟨(R u44 Z2150 44),Z6906,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z2988⟩,⟨⟨Z300,(R (R Z4881 u72 72) u103 103),Z300,Z300⟩,⟨(R u12 Z1433 12),Z5960,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 Z2331 45),(R (R Z7319 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u118 Z3202 118)⟩,⟨⟨Z671,(R (R Z5235 u15 15) u79 79),Z671,Z671⟩,⟨Z1606,(R (R Z6446 u64 64) u128 128),Z1606,Z1606⟩,⟨Z2575,Z7694,Z2575,Z2575⟩,Z3617⟩,⟨⟨Z1095,(R (R Z5301 u15 15) u79 79),Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z6753,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u118 Z2786 118),(R (R Z4011 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4755 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1359,(R Z5612 u100 100),Z1359,Z1359⟩,⟨(R u44 Z2191 44),(R Z7056 u24 24),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3018⟩,⟨⟨(R u65 Z434 65),(R (R Z5072 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),(R (R Z6025 u64 64) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z7375,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5252 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6530 u64 64) u128 128),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),Z7770,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3684⟩,⟨⟨(R u118 Z1140 118),(R Z5340 u84 84),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1962 118),Z6793,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R Z2834 u103 103),Z4182⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R Z4779 u15 15) u72 72) u79 79),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1394,(R Z5757 u100 100),Z1394,Z1394⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z7127 u64 64) u128 128),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3045⟩,⟨⟨Z504,(R (R (R Z5202 u15 15) u79 79) u84 84),Z504,Z504⟩,⟨(R u29 Z1502 29),Z6190,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2476 80),(R (R Z7556 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3455⟩,⟨⟨Z959,(R (R (R (R Z5269 u15 15) u79 79) u100 100) u103 103),Z959,Z959⟩,⟨Z1765,Z6690,Z1765,Z1765⟩,(R Z2676 u84 84),Z3794⟩,⟨⟨Z1186,(R (R Z5376 u84 84) u100 100),Z1186,Z1186⟩,⟨Z2032,Z6829,Z2032,Z2032⟩,Z2872,(R (R (R Z4223 u15 15) u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4274 u84 84) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1287 93),Z5449,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z6873 u64 64) u128 128),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z2970⟩,⟨⟨Z267,(R Z4846 u72 72),Z267,Z267⟩,⟨(R u12 Z1419 12),(R Z5828 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2317 109),Z7244,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u12 Z573 12),(R (R Z5222 u15 15) u79 79),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1554 29),Z6360,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),(R Z7646 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3564⟩,⟨⟨Z1009,(R (R (R Z5289 u15 15) u79 79) u103 103),Z1009,Z1009⟩,⟨Z1830,Z6734,Z1830,Z1830⟩,(R u118 Z2774 118),Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4478,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,Z5577,Z1341,Z1341⟩,⟨Z2171,(R Z6959 u24 24),Z2171,Z2171⟩,Z2992⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4903 u72 72),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1452,Z5978,Z1452,Z1452⟩,⟨(R u45 Z2335 45),(R Z7332 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z695 u16 16),(R (R Z5240 u15 15) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6452 u24 24),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2579 49),Z7706,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3632⟩,⟨⟨(R (R Z1119 u24 24) u54 54),(R (R Z5305 u15 15) u79 79),(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,⟨Z1937,Z6760,Z1937,Z1937⟩,Z2795,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4767 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1370,Z5640,Z1370,Z1370⟩,⟨Z2209,Z7089,Z2209,Z2209⟩,Z3030⟩,⟨⟨(R u65 Z447 65),(R Z5148 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),(R Z6056 u24 24),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2384 45),Z7395,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3373⟩,⟨⟨Z906,(R (R Z5256 u15 15) u79 79),Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6560,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2626,Z7792,Z2626,Z2626⟩,Z3739⟩,⟨⟨Z1167,(R Z5346 u84 84),Z1167,Z1167⟩,⟨(R u118 Z1969 118),(R Z6806 u24 24),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R Z2838 u103 103),(R (R Z4198 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z4783 u15 15) u72 72) u79 79),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1401,(R Z5772 u100 100),Z1401,Z1401⟩,⟨(R u44 (R u12 Z2257 12) 44),Z7139,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3050⟩,⟨⟨(R Z508 u76 76),(R (R (R Z5206 u15 15) u79 79) u84 84),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1506 29),Z6218,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),(R Z7572 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩,⟨⟨Z980,(R (R (R Z5273 u15 15) u79 79) u100 100),Z980,Z980⟩,⟨Z1811,(R (R Z6700 u64 64) u128 128),Z1811,Z1811⟩,(R (R Z2680 u84 84) u100 100),Z3827⟩,⟨⟨Z1198,(R (R Z5381 u84 84) u100 100),Z1198,Z1198⟩,⟨Z2036,Z6835,Z2036,Z2036⟩,(R u118 Z2879 118),(R (R Z4231 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4239 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1236,(R Z5398 u84 84),Z1236,Z1236⟩,⟨Z2041,Z6842,Z2041,Z2041⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z221 65),(R Z4799 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1407,(R Z5791 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R (R Z7169 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u44 Z3060 44)⟩,⟨⟨Z554,(R (R Z5211 u15 15) u79 79),Z554,Z554⟩,⟨(R u93 Z1527 93),Z6252,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3509⟩,⟨⟨(R Z986 u84 84),(R (R Z5278 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1819,Z6714,Z1819,Z1819⟩,(R u113 Z2719 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4319,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1316,(R Z5483 u103 103),Z1316,Z1316⟩,⟨Z2083,(R Z6889 u24 24),Z2083,Z2083⟩,Z2979⟩,⟨⟨Z291,(R (R Z4864 u72 72) u100 100),Z291,Z291⟩,⟨Z1426,Z5853,Z1426,Z1426⟩,⟨(R u109 Z2322 109),(R (R Z7271 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z5228 u15 15) u79 79),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u29 Z1568 29),(R (R Z6400 u64 64) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),(R Z7661 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3589⟩,⟨⟨(R u29 Z1056 29),(R (R Z5294 u15 15) u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z1835 44),Z6739,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u118 Z2779 118),(R (R (R Z3982 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨Z87,Z4538,Z87,Z87⟩,⟨Z1350,Z5587,Z1350,Z1350⟩,⟨(R Z2183 u108 108),(R (R Z6991 u64 64) u128 128),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2997⟩,⟨⟨Z357,(R (R (R Z5065 u15 15) u79 79) u103 103),Z357,Z357⟩,⟨(R (R Z1465 u76 76) u84 84),Z5994,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2356 109),Z7345,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z5245 u15 15) u79 79),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u80 Z1644 80),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2591 49),(R (R Z7731 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3649⟩,⟨⟨(R u118 Z1128 118),(R (R Z5310 u15 15) u79 79),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1950 u54 54),Z6768,(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z2815,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4772 u15 15) u72 72) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1384,(R Z5666 u100 100),Z1384,Z1384⟩,⟨(R Z2236 u108 108),(R Z7108 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3035⟩,⟨⟨(R u12 Z472 12),(R (R (R Z5195 u15 15) u79 79) u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1493 93),(R (R Z6166 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R Z7501 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3397⟩,⟨⟨(R Z930 u84 84),(R (R Z5261 u15 15) u79 79),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1755,Z6580,Z1755,Z1755⟩,⟨Z2647,(R (R Z7817 u64 64) u128 128),Z2647,Z2647⟩,Z3761⟩,⟨⟨Z1175,(R Z5357 u84 84),Z1175,Z1175⟩,⟨Z1996,(R (R Z6817 u64 64) u128 128),Z1996,Z1996⟩,(R (R Z2863 u24 24) u54 54),(R (R Z4210 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4247 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1251 u72 72),(R Z5405 u84 84),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2045,Z6852,Z2045,Z2045⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z233 65),(R Z4812 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1411,Z5807,Z1411,Z1411⟩,⟨(R u45 Z2305 45),Z7182,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3082⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z5215 u15 15) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1531 93),(R (R Z6290 u64 64) u128 128),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3531⟩,⟨⟨Z993,(R (R Z5282 u15 15) u79 79),Z993,Z993⟩,⟨(R u44 Z1823 44),(R Z6719 u24 24),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u118 Z2764 118),Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4334,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1327,Z5499,Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z6895,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2985⟩,⟨⟨(R Z296 u72 72),(R Z4875 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u12 Z1430 12),Z5954,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2326 109),Z7309,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5232 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),Z6408,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3614⟩,⟨⟨(R u93 Z1082 93),(R (R Z5298 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1873 45),Z6750,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u118 Z2783 118),(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4575 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1356,Z5603,Z1356,Z1356⟩,⟨Z2187,(R (R Z7026 u64 64) u128 128),Z2187,Z2187⟩,Z3005⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5069 u15 15) u79 79),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),Z6006,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),Z7362,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5249 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6512,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),Z7742,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3677⟩,⟨⟨(R u118 Z1136 118),(R Z5322 u84 84),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u118 Z1956 118),Z6773,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z2822,Z4154⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1390,Z5701,Z1390,Z1390⟩,⟨(R Z2240 u108 108),(R Z7114 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3042⟩,⟨⟨Z492,(R (R (R Z5199 u15 15) u79 79) u84 84),Z492,Z492⟩,⟨(R u93 Z1497 93),Z6180,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R (R Z7521 u64 64) u128 128),Z2435,Z2435⟩,Z3451⟩,⟨⟨Z934,(R (R Z5266 u15 15) u79 79),Z934,Z934⟩,⟨(R Z1761 u100 100),(R (R Z6628 u64 64) u128 128),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2652,Z3767⟩,⟨⟨Z1180,(R Z5370 u84 84),Z1180,Z1180⟩,⟨Z2002,(R Z6821 u24 24),Z2002,Z2002⟩,(R u118 Z2867 118),(R (R Z4218 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4262 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1255 29),(R Z5415 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2049,Z6859,Z2049,Z2049⟩,Z2959⟩,⟨⟨Z261,(R Z4824 u72 72),Z261,Z261⟩,⟨(R u12 Z1416 12),(R Z5823 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2314 109),(R Z7227 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u12 Z567 12),(R (R Z5219 u15 15) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1535 93),(R Z6354 u24 24),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),(R Z7641 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3538⟩,⟨⟨Z1003,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1003,Z1003⟩,⟨(R u44 Z1827 44),Z6723,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u118 Z2771 118),Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4426,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1333,(R Z5563 u103 103),Z1333,Z1333⟩,⟨(R u44 Z2151 44),(R (R Z6916 u64 64) u128 128),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2989⟩,⟨⟨Z310,(R (R Z4882 u72 72) u103 103),Z310,Z310⟩,⟨Z1440,Z5962,Z1440,Z1440⟩,⟨(R u45 Z2332 45),(R Z7320 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5237 u15 15) u79 79) u100 100),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6448 u64 64) u128 128),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2576 49),(R (R Z7696 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3618⟩,⟨⟨Z1101,(R (R Z5302 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u109 Z1917 109),Z6754,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2787,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4758 u72 72) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1360,(R Z5626 u103 103),Z1360,Z1360⟩,⟨(R u44 Z2197 44),Z7059,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3026⟩,⟨⟨(R u65 Z440 65),(R Z5092 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),(R (R Z7376 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5253 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6532 u64 64) u128 128),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2615 113),Z7774,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3688⟩,⟨⟨Z1142,(R Z5341 u84 84),Z1142,Z1142⟩,⟨Z1963,(R Z6794 u24 24),Z1963,Z1963⟩,Z2835,(R (R (R Z4190 u15 15) u79 79) u84 84)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4780 u15 15) u72 72) u79 79),Z160,Z160⟩,⟨Z1395,(R (R Z5765 u100 100) u103 103),Z1395,Z1395⟩,⟨(R u44 (R u12 Z2251 12) 44),Z7128,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z3046⟩,⟨⟨Z505,(R (R (R Z5203 u15 15) u79 79) u84 84),Z505,Z505⟩,⟨(R u29 Z1503 29),Z6192,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7565 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3456⟩,⟨⟨Z960,(R (R (R Z5270 u15 15) u79 79) u100 100),Z960,Z960⟩,⟨Z1770,Z6694,Z1770,Z1770⟩,(R (R Z2677 u84 84) u100 100),Z3799⟩,⟨⟨Z1195,(R (R Z5378 u84 84) u100 100),Z1195,Z1195⟩,⟨Z2033,Z6830,Z2033,Z2033⟩,Z2873,(R (R Z4226 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4286 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1292 93),Z5459,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z6880 u64 64) u128 128),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z2973⟩,⟨⟨Z272,(R Z4848 u72 72),Z272,Z272⟩,⟨(R u12 Z1421 12),Z5838,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2318 109),Z7245,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z5224 u15 15) u79 79),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1555 29),Z6378,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3566⟩,⟨⟨(R Z1015 u24 24),(R (R (R Z5290 u15 15) u79 79) u103 103),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1831,Z6735,Z1831,Z1831⟩,(R u118 Z2775 118),Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4502,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1343,Z5578,Z1343,Z1343⟩,⟨Z2172,(R Z6971 u24 24),Z2172,Z2172⟩,Z2993⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5058 u15 15) u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5982 u24 24),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2336 45),(R Z7334 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 Z708 80),(R (R Z5241 u15 15) u79 79),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6456 u24 24),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2587 49),(R (R Z7711 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3633⟩,⟨⟨(R (R Z1121 u24 24) u54 54),(R (R Z5306 u15 15) u79 79),(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,⟨(R Z1945 u54 54),Z6761,(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z2796,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1375,Z5643,Z1375,Z1375⟩,⟨Z2230,(R Z7095 u24 24),Z2230,Z2230⟩,Z3031⟩,⟨⟨Z455,(R Z5150 u100 100),Z455,Z455⟩,⟨(R u93 Z1489 93),Z6070,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),(R (R Z7397 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3390⟩,⟨⟨Z907,(R (R Z5257 u15 15) u79 79),Z907,Z907⟩,⟨Z1712,(R (R Z6565 u64 64) u128 128),Z1712,Z1712⟩,⟨Z2628,Z7794,Z2628,Z2628⟩,Z3741⟩,⟨⟨(R Z1169 u24 24),(R Z5347 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1972,Z6807,Z1972,Z1972⟩,(R Z2839 u103 103),(R (R Z4199 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4785 u72 72) u84 84),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1402,(R Z5776 u100 100),Z1402,Z1402⟩,⟨(R u44 (R u12 Z2258 12) 44),Z7146,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3051⟩,⟨⟨(R Z509 u76 76),(R (R (R Z5207 u15 15) u79 79) u84 84),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1507 29),Z6224,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),(R Z7576 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3498⟩,⟨⟨Z981,(R (R (R Z5274 u15 15) u79 79) u100 100),Z981,Z981⟩,⟨(R (R Z1812 u100 100) u103 103),Z6704,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z2681,Z3829⟩,⟨⟨Z1199,(R Z5384 u84 84),Z1199,Z1199⟩,⟨Z2037,Z6836,Z2037,Z2037⟩,(R u118 Z2882 118),(R (R Z4234 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4242 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1242,(R Z5400 u84 84),Z1242,Z1242⟩,⟨Z2042,(R (R Z6847 u64 64) u128 128),Z2042,Z2042⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4803 u72 72) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1408,Z5802,Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R Z7176 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u44 Z3066 44)⟩,⟨⟨Z558,(R (R (R Z5212 u15 15) u79 79) u100 100),Z558,Z558⟩,⟨(R u93 Z1528 93),Z6256,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),Z7606,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3527⟩,⟨⟨Z988,(R (R Z5279 u15 15) u79 79),Z988,Z988⟩,⟨(R u44 Z1820 44),Z6715,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u113 Z2720 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1321,Z5489,Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z6890,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2982⟩,⟨⟨Z293,(R (R Z4866 u72 72) u100 100),Z293,Z293⟩,⟨(R u12 Z1427 12),Z5854,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2323 109),(R (R Z7289 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z5229 u15 15) u79 79),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1580 93),(R Z6402 u24 24),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3591⟩,⟨⟨(R u93 Z1070 93),(R (R Z5295 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1836 44),Z6742,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u118 Z2780 118),(R (R (R Z3983 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4542,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1353,Z5592,Z1353,Z1353⟩,⟨(R Z2184 u108 108),Z7001,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2998⟩,⟨⟨Z360,(R (R Z5066 u15 15) u79 79),Z360,Z360⟩,⟨(R u29 Z1468 29),Z5996,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),Z7351,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z5246 u15 15) u79 79),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u80 Z1646 80),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2602 113),Z7733,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3651⟩,⟨⟨(R u118 Z1131 118),(R (R Z5311 u15 15) u79 79),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1951,Z6769,Z1951,Z1951⟩,Z2817,Z4130⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4773 u15 15) u72 72) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1385,(R Z5671 u100 100),Z1385,Z1385⟩,⟨(R Z2237 u108 108),(R Z7109 u24 24),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3037⟩,⟨⟨(R u12 Z475 12),(R (R (R Z5196 u15 15) u79 79) u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1494 93),(R (R Z6168 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),(R Z7506 u24 24),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3399⟩,⟨⟨(R Z931 u84 84),(R (R Z5262 u15 15) u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1756,(R (R Z6597 u64 64) u128 128),Z1756,Z1756⟩,⟨Z2648,(R (R Z7841 u64 64) u128 128),Z2648,Z2648⟩,Z3762⟩,⟨⟨Z1177,(R Z5358 u84 84),Z1177,Z1177⟩,⟨Z1998,(R Z6818 u24 24),Z1998,Z1998⟩,(R (R (R Z2864 u24 24) u54 54) u64 64),(R (R Z4211 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4250 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5408 u84 84),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2046,Z6854,Z2046,Z2046⟩,Z2942⟩,⟨⟨Z244,(R Z4817 u72 72),Z244,Z244⟩,⟨Z1412,Z5808,Z1412,Z1412⟩,⟨(R u45 Z2310 45),Z7185,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3087⟩,⟨⟨(R Z562 u76 76),(R (R Z5216 u15 15) u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1532 93),(R (R Z6292 u64 64) u128 128),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2521 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3533⟩,⟨⟨Z997,(R (R Z5283 u15 15) u79 79),Z997,Z997⟩,⟨Z1824,Z6720,Z1824,Z1824⟩,(R u118 Z2768 118),Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4398,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1328,Z5527,Z1328,Z1328⟩,⟨Z2133,Z6901,Z2133,Z2133⟩,Z2986⟩,⟨⟨(R Z297 u72 72),(R (R Z4879 u72 72) u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1431,Z5956,Z1431,Z1431⟩,⟨(R u109 Z2328 109),Z7311,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5233 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1592 93),Z6426,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),Z7689,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3615⟩,⟨⟨(R u93 Z1083 93),(R (R Z5299 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1880 45),Z6751,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u118 Z2784 118),(R Z3999 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4711,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1357,Z5605,Z1357,Z1357⟩,⟨(R Z2188 u108 108),(R (R Z7036 u64 64) u128 128),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3006⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5070 u15 15) u79 79),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1477 29),Z6008,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z7367,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3331⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6518,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3679⟩,⟨⟨(R u118 Z1137 118),(R (R Z5330 u84 84) u100 100),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1957,Z6777,Z1957,Z1957⟩,Z2828,Z4162⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R (R Z4777 u15 15) u72 72) u79 79),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1391,Z5743,Z1391,Z1391⟩,⟨Z2241,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2241,Z2241⟩,Z3043⟩,⟨⟨Z502,(R (R (R (R Z5200 u15 15) u79 79) u84 84) u103 103),Z502,Z502⟩,⟨(R u93 Z1499 93),Z6182,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7537,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3452⟩,⟨⟨Z936,(R (R Z5267 u15 15) u79 79),Z936,Z936⟩,⟨(R Z1762 u100 100),(R (R Z6670 u64 64) u128 128),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2659,Z3773⟩,⟨⟨Z1181,(R (R (R Z5374 u84 84) u100 100) u103 103),Z1181,Z1181⟩,⟨Z2030,(R Z6823 u24 24),Z2030,Z2030⟩,(R u118 Z2869 118),(R (R Z4219 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4266 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1281 93),Z5430,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2050,(R (R Z6862 u64 64) u128 128),Z2050,Z2050⟩,Z2962⟩,⟨⟨Z262,(R Z4825 u72 72),Z262,Z262⟩,⟨Z1417,(R Z5824 u103 103),Z1417,Z1417⟩,⟨(R u109 Z2315 109),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u12 Z568 12),(R (R Z5220 u15 15) u79 79),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1536 93),(R Z6356 u24 24),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z7642 u24 24) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3540⟩,⟨⟨Z1004,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1004,Z1004⟩,⟨Z1828,Z6725,Z1828,Z1828⟩,(R u118 Z2772 118),Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4442,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1335,Z5573,Z1335,Z1335⟩,⟨Z2156,(R Z6947 u24 24),Z2156,Z2156⟩,Z2990⟩,⟨⟨(R Z326 u15 15),(R Z4901 u72 72),(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1443,Z5964,Z1443,Z1443⟩,⟨(R u45 Z2333 45),Z7323,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3211⟩,⟨⟨(R Z693 u16 16),(R (R Z5238 u15 15) u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6449 u24 24),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2577 49),Z7703,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3619⟩,⟨⟨(R (R Z1117 u24 24) u54 54),(R (R Z5303 u15 15) u79 79),(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,⟨(R Z1920 u103 103),Z6756,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2792,(R Z4035 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4761 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1368,(R Z5627 u103 103),Z1368,Z1368⟩,⟨(R u44 Z2198 44),Z7082,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3028⟩,⟨⟨(R u65 Z441 65),(R Z5117 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),(R (R Z7387 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3341⟩,⟨⟨Z883,(R (R Z5254 u15 15) u79 79),Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6536,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3733⟩,⟨⟨Z1148,(R (R Z5342 u84 84) u100 100),Z1148,Z1148⟩,⟨(R u118 Z1966 118),Z6795,(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R Z2836 u103 103),(R (R Z4194 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (R Z4781 u15 15) u72 72) u79 79),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1396,(R Z5768 u100 100),Z1396,Z1396⟩,⟨(R u44 (R u12 Z2252 12) 44),Z7131,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3047⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5204 u15 15) u79 79) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1504 29),Z6196,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),(R Z7567 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3458⟩,⟨⟨Z962,(R (R (R Z5271 u15 15) u79 79) u100 100),Z962,Z962⟩,⟨Z1788,(R (R Z6697 u64 64) u128 128),Z1788,Z1788⟩,(R (R Z2678 u84 84) u100 100),Z3800⟩,⟨⟨Z1196,(R (R Z5379 u84 84) u100 100),Z1196,Z1196⟩,⟨Z2034,Z6831,Z2034,Z2034⟩,Z2876,(R (R Z4227 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4298 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1293 93),(R Z5464 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6883 u64 64) u128 128),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2975⟩,⟨⟨Z281,(R (R Z4859 u72 72) u100 100),Z281,Z281⟩,⟨Z1422,Z5839,Z1422,Z1422⟩,⟨(R u109 Z2319 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R (R (R Z5225 u15 15) u79 79) u100 100),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u29 Z1557 29),Z6386,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7652 u24 24),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3568⟩,⟨⟨Z1042,(R (R (R Z5291 u15 15) u79 79) u103 103),Z1042,Z1042⟩,⟨(R u44 Z1832 44),(R Z6736 u24 24),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u118 Z2776 118),Z3884⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4510,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1347,Z5580,Z1347,Z1347⟩,⟨Z2179,(R Z6974 u24 24),Z2179,Z2179⟩,Z2994⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z5059 u15 15) u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R Z1462 u76 76),(R Z5984 u24 24),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2337 45),(R Z7341 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3254⟩,⟨⟨(R u80 Z709 80),(R (R Z5242 u15 15) u79 79),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z6472 u24 24),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2588 49),Z7720,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3639⟩,⟨⟨Z1122,(R (R Z5307 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1946,(R (R Z6763 u64 64) u128 128),Z1946,Z1946⟩,Z2797,(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4769 u15 15) u72 72) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1380,Z5644,Z1380,Z1380⟩,⟨Z2231,Z7096,Z2231,Z2231⟩,Z3032⟩,⟨⟨Z459,Z5183,Z459,Z459⟩,⟨(R u93 Z1490 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2393 45),(R Z7489 u24 24),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3392⟩,⟨⟨Z926,(R (R (R Z5258 u15 15) u79 79) u100 100),Z926,Z926⟩,⟨Z1733,(R (R Z6568 u64 64) u128 128),Z1733,Z1733⟩,⟨Z2633,(R (R Z7807 u64 64) u128 128),Z2633,Z2633⟩,Z3756⟩,⟨⟨(R Z1170 u24 24),(R Z5349 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1983,Z6809,Z1983,Z1983⟩,Z2840,(R (R Z4202 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4796 u72 72) u84 84),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1404,(R Z5777 u100 100),Z1404,Z1404⟩,⟨(R u44 (R u12 Z2260 12) 44),Z7148,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3052⟩,⟨⟨(R Z511 u76 76),(R (R Z5208 u15 15) u79 79),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1508 29),(R (R Z6232 u64 64) u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3500⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5275 u15 15) u79 79) u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6708 u64 64) u128 128),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u118 (R u113 Z2708 113) 118),Z3830⟩,⟨⟨Z1200,(R (R Z5391 u84 84) u103 103),Z1200,Z1200⟩,⟨Z2038,(R (R Z6838 u64 64) u128 128),Z2038,Z2038⟩,Z2885,(R (R Z4235 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22678 ok22678)
