import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s27216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139647641436176) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 1130500273425743892) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453701) (lf 1062926485121859596) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307833233580) (lf 1107993268392230980) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 110511187370117) (lf 116558702215196) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460010125) (lf 882795697320525860) (lf 103915460010125) (lf 103915460010125)) (node (lf 999913480043151502) (lf 8707610882799672016918) (lf 999913480043151502) (lf 999913480043151502)) (lf 140753864818872)) (node (node (lf 26939175837705) (lf 117659421818926) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412501) (lf 1130533261996294212) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972287513) (lf 129755660517446) (lf 48933972287513) (lf 48933972287513)) (lf 3457321)) (node (node (lf 47830836387863) (lf 1130511267736879112) (lf 47830836387863) (lf 47830836387863)) (node (lf 499757) (lf 1153011673687425032) (lf 499757) (lf 499757)) (node (lf 1990887) (lf 8560118003799113007142) (lf 1990887) (lf 1990887)) (lf 3277173))) (node (node (node (lf 2483134469) (lf 86871619387416) (lf 2483134469) (lf 2483134469)) (node (lf 11678310534) (lf 738675561106538518) (lf 11678310534) (lf 11678310534)) (node (lf 57730333810761) (lf 8560081961807954444302) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852679251) (lf 1062963868517204048) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155085) (lf 94568603549726) (lf 1155085) (lf 1155085)) (node (lf 61026049810447) (lf 891803996086911014) (lf 61026049810447) (lf 61026049810447)) (node (lf 12470512451469814947858) (lf 101166076067876) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 9408965512754617893054)) (node (node (lf 114910844559497) (lf 139650057355316) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702591025301) (lf 138002668650576) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056415) (lf 129757942218856) (lf 2056415) (lf 2056415)) (lf 3506497)) (node (node (lf 1253401) (lf 1130481581190922252) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 7305739390291907379208) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 1153049059096592422) (lf 15638241445) (lf 15638241445)) (lf 3539325))) (node (node (node (lf 1006706695) (lf 105563317338136) (lf 1006706695) (lf 1006706695)) (node (lf 3288637449) (lf 140754333909014) (lf 3288637449) (lf 3288637449)) (node (lf 1044949476249747652) (lf 107762072190996) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16443662517)) (node (node (lf 774698310208405636) (lf 139648580960286) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651726) (lf 891809493645049904) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134705007206597) (lf 130853024677926) (lf 134705007206597) (lf 134705007206597)) (lf 3178761)) (node (node (lf 7748434236364146507923) (lf 117660629778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 1108016360619688046) (lf 12953526453) (lf 12953526453)) (node (lf 6376054815) (lf 8707610890496253411364) (lf 6376054815) (lf 6376054815)) (lf 3457357)) (node (node (lf 84122707067016) (lf 1130531059214909452) (lf 84122707067016) (lf 84122707067016)) (node (lf 141300197695665) (lf 8707754990291166740488) (lf 141300197695665) (lf 141300197695665)) (node (lf 6912794663) (lf 8707800048277673082928) (lf 6912794663) (lf 6912794663)) (lf 6346382602065745772560))) (node (node (node (lf 13355835527) (lf 6420178592157042720796) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 2056280) (lf 15772016811) (lf 15772016811)) (node (lf 7315529741) (lf 8707908119275567382548) (lf 7315529741) (lf 7315529741)) (lf 16577781975)) (node (node (lf 96217938927759) (lf 9371909854331165917228) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751783057) (lf 138001058037816) (lf 106114751783057) (lf 106114751783057)) (node (lf 135804116164759) (lf 12348751928) (lf 135804116164759) (lf 135804116164759)) (lf 3424537)) (node (node (lf 117108525703317) (lf 698136016694919176) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056383) (lf 91268592222216) (lf 2056383) (lf 2056383)) (node (lf 193520556818512) (lf 9002893903664964468772) (lf 193520556818512) (lf 193520556818512)) (lf 3490145)) (node (node (lf 121506572181645) (lf 1130512367651176462) (lf 121506572181645) (lf 121506572181645)) (node (lf 125357748953220) (lf 81373255860236) (lf 125357748953220) (lf 125357748953220)) (node (lf 128108541542600) (lf 1153035866164822072) (lf 128108541542600) (lf 128108541542600)) (lf 6641602564839673528336)))) (node (node (node (node (lf 1138821) (lf 109960827043856) (lf 1138821) (lf 1138821)) (node (lf 6778429477) (lf 1130511268542185492) (lf 6778429477) (lf 6778429477)) (node (lf 48933703852103) (lf 81373390077966) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 1153056757691367492) (lf 1957999) (lf 1957999))) (node (node (lf 900799099506311300) (lf 7822284264148849655836) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 137999715860516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071978770662473870) (lf 882787996242837526) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 25502318652)) (node (node (lf 10035244958226898321416) (lf 139650057355316) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64324987297813) (lf 1107993270875504708) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691760790363645214744) (lf 13959364688) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3277107)) (node (node (lf 118207768879251) (lf 85221278679048) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559197) (lf 7674593206973476683784) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 882796792335859750) (lf 7315726437) (lf 7315726437)) (lf 3277175))) (node (node (node (lf 4630814725) (lf 7895981166252251250712) (lf 4630814725) (lf 4630814725)) (node (lf 126455515504774) (lf 882790749182656534) (lf 126455515504774) (lf 126455515504774)) (node (lf 99135164195684672269221896) (lf 882783598196326414) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577896691) (lf 1062977062656868440) (lf 16577896691) (lf 16577896691))) (node (node (lf 3020038157) (lf 7822203200455068467230) (lf 3020038157) (lf 3020038157)) (node (lf 105015240155303) (lf 137999850078246) (lf 105015240155303) (lf 105015240155303)) (node (lf 16309215443) (lf 127554355527716) (lf 16309215443) (lf 16309215443)) (lf 141304291655872)) (node (node (lf 936845489248256140) (lf 1638472) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 6936804533563976614036) (lf 130852286480472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728667) (lf 135255768875116) (lf 1728667) (lf 1728667)) (lf 3195205)) (node (node (lf 48929945346057) (lf 738675560435449868) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325167) (lf 8707691939896383438856) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 7674674293757002055728) (lf 16443547845) (lf 16443547845)) (lf 3506559))) (node (node (node (lf 1543626759) (lf 139648178307096) (lf 1543626759) (lf 1543626759)) (node (lf 7046733833) (lf 16845684774) (lf 7046733833) (lf 7046733833)) (node (lf 1044949476249731208) (lf 134150351650836) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16443416757)) (node (node (lf 1171471) (lf 7822230229749414133804) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 1044931880975925296) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269653364884) (lf 107763951239216) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3162383)) (node (node (lf 46732801155093) (lf 7896161336625625464904) (lf 46732801155093) (lf 46732801155093)) (node (lf 516157) (lf 78074452492296) (lf 516157) (lf 516157)) (node (lf 17114603743) (lf 792723700276658212) (lf 17114603743) (lf 17114603743)) (lf 3539285)) (node (node (lf 101165338624136) (lf 1098963530625744908) (lf 101165338624136) (lf 101165338624136)) (node (lf 1153027620231151792) (lf 8707800026287440527368) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257831) (lf 8781695110963702595632) (lf 15638257831) (lf 15638257831)) (lf 7822122127965194256400))) (node (node (node (lf 7305658333200028598407) (lf 9371657643955939688476) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 16846258284) (lf 59926672416805) (lf 59926672416805)) (node (lf 1495254455284170764) (lf 91269531746326) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 16577896633)) (node (node (lf 11745222795) (lf 98967723868206) (lf 11745222795) (lf 11745222795)) (node (lf 97318457409680) (lf 1071957876786708536) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568553951382) (lf 17181376568) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3490077)) (node (node (lf 99516339626117) (lf 1130485978969063432) (lf 99516339626117) (lf 99516339626117)) (node (lf 1400987) (lf 108860778528776) (lf 1400987) (lf 1400987)) (node (lf 123709958095056) (lf 140748494929956) (lf 123709958095056) (lf 123709958095056)) (lf 3195235)) (node (node (lf 990895282651873420) (lf 1130533258372415502) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1468229559387750471) (lf 107761535320076) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15906726091) (lf 1153051259327840312) (lf 15906726091) (lf 15906726091)) (lf 95667175669776)))) (node (node (node (node (lf 1204363) (lf 123154966773776) (lf 1204363) (lf 1204363)) (node (lf 98967590576260) (lf 1044920335634071572) (lf 98967590576260) (lf 98967590576260)) (node (lf 48933166964745) (lf 114358739402766) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538450182190) (lf 1153035867104346182) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1138699) (lf 7822320292945868685340) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1130537657895387172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223377) (lf 936831191771381782) (lf 6510223377) (lf 6510223377)) (lf 1720444884563640414)) (node (node (lf 79724190736521) (lf 9371810779537410097204) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740197) (lf 138001997561926) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558297153620230170) (lf 134154378182736) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3522869)) (node (node (lf 118208171532435) (lf 1130533257969762312) (lf 118208171532435) (lf 118208171532435)) (node (lf 864795044384964764) (lf 9002758780282980319240) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7852630117) (lf 891803991590617126) (lf 7852630117) (lf 7852630117)) (lf 3187075))) (node (node (node (lf 13221568645) (lf 95667712540696) (lf 13221568645) (lf 13221568645)) (node (lf 7046750245) (lf 1130531059885998102) (lf 7046750245) (lf 7046750245)) (node (lf 110514274869385) (lf 8707908115977032499214) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224480056519836713138) (lf 140753998102616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95117487743115) (lf 1294366) (lf 95117487743115) (lf 95117487743115)) (node (lf 131404458762415) (lf 1130534359494672422) (lf 131404458762415) (lf 131404458762415)) (node (lf 64327403610195) (lf 96768163708966) (lf 64327403610195) (lf 64327403610195)) (lf 3219847)) (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 1071984265065775208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305045) (lf 135256305746036) (lf 15101305045) (lf 15101305045)) (lf 3162439)) (node (node (lf 48932092846101) (lf 1130500272888872972) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806208975238779568176) (lf 7674728314962298044424) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449944167) (lf 7674728336952530599984) (lf 7449944167) (lf 7449944167)) (lf 6641512492847125954576))) (node (node (node (lf 4764917767) (lf 7822320290746845429784) (lf 4764917767) (lf 4764917767)) (node (lf 7046897673) (lf 16845832248) (lf 7046897673) (lf 7046897673)) (node (lf 1925323) (lf 6789194534027151147028) (lf 1925323) (lf 1925323)) (lf 13798732086116386390102)) (node (node (lf 25840603750407) (lf 139649520484396) (lf 25840603750407) (lf 25840603750407)) (node (lf 3288719377) (lf 1130537658700693552) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 127555160834096) (lf 1761367) (lf 1761367)) (lf 3375377)) (node (node (lf 86321931657363) (lf 139651399532616) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564861) (lf 1153002877594271752) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 8560118002699601379364) (lf 14967038111) (lf 14967038111)) (lf 3293529)) (node (node (lf 1302683) (lf 1130485979371716622) (lf 1302683) (lf 1302683)) (node (lf 5704851525) (lf 1107960283043397640) (lf 5704851525) (lf 5704851525)) (node (lf 16577781959) (lf 8707746009480191049784) (lf 16577781959) (lf 16577781959)) (lf 6641539514444890226704))) (node (node (node (lf 4899086345) (lf 9371720694350722990108) (lf 4899086345) (lf 4899086345)) (node (lf 97318390292645) (lf 16846323828) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027382927) (lf 114359276273686) (lf 14027382927) (lf 14027382927)) (lf 17248985321)) (node (node (lf 6420178585566483398790) (lf 1425454) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1378164161628233746) (lf 140754334187576) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 53332287348821) (lf 127556503011396) (lf 53332287348821) (lf 53332287348821)) (lf 3473695)) (node (node (lf 6641530511650192507012) (lf 1130493675550572552) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548349) (lf 129751499767816) (lf 1548349) (lf 1548349)) (node (lf 140752589652176) (lf 1153051257985663012) (lf 140752589652176) (lf 140752589652176)) (lf 3309929)) (node (node (lf 10551960982613777399830) (lf 698140415546802196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14430052551) (lf 135249326424076) (lf 14430052551) (lf 14430052551)) (node (lf 9224444023324234301610) (lf 8707755023276515573828) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 7084360451406527102992)))) (node (node (node (node (lf 1409359877) (lf 7379400274593406222360) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049348) (lf 1130537656821645332) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120437257) (lf 738668410120208398) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 8707908146763358076998) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 117658213859356) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060971) (lf 828753601303609382) (lf 61026184060971) (lf 61026184060971)) (node (lf 15101206673) (lf 8707908120375079010326) (lf 15101206673) (lf 15101206673)) (lf 141304358953199)) (node (node (lf 114910844559503) (lf 9371900851529957670964) (lf 114910844559503) (lf 114910844559503)) (node (lf 103916265447589) (lf 1071965573368102982) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056413) (lf 15838576728) (lf 2056413) (lf 2056413)) (lf 3350935)) (node (node (lf 963857191877664914) (lf 1107970729612066824) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523358271) (lf 7674638242969750470664) (lf 8523358271) (lf 8523358271)) (node (lf 6778560549) (lf 1153035864956862502) (lf 6778560549) (lf 6778560549)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 7084360455804573614104) (lf 11074183301) (lf 11074183301)) (node (lf 3825524745) (lf 1130537656955863062) (lf 3825524745) (lf 3825524745)) (node (lf 128107132035269) (lf 1153003977911222292) (lf 128107132035269) (lf 128107132035269)) (lf 7852564565)) (node (node (lf 95118293082253) (lf 116558836432926) (lf 95118293082253) (lf 95118293082253)) (node (lf 131404458745999) (lf 140754334040102) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135043605) (lf 114360350015526) (lf 64327135043605) (lf 64327135043605)) (lf 3293443)) (node (node (lf 12013707411) (lf 2080894) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 140753058881640) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338135) (lf 6789149506826970382372) (lf 6510338135) (lf 6510338135)) (lf 3293511)) (node (node (lf 101715094462613) (lf 891797947766325260) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441187619047669808) (lf 1153029265873731592) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7986864231) (lf 891809489148756016) (lf 7986864231) (lf 7986864231)) (lf 7822104113566684741648))) (node (node (node (lf 11208302727) (lf 9371900836136794882072) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 16845946950) (lf 11745468587) (lf 11745468587)) (node (lf 5033730061) (lf 828743701202665492) (lf 5033730061) (lf 5033730061)) (lf 17114783987)) (node (node (lf 9731956875) (lf 9371810775139363586092) (lf 9731956875) (lf 9731956875)) (node (lf 35737416605713) (lf 882806692436803640) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426915254295) (lf 17181311024) (lf 65426915254295) (lf 65426915254295)) (lf 3522833)) (node (node (lf 117108525670547) (lf 139652204838996) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056381) (lf 675614716802023432) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 7305793448880598712356) (lf 1843297) (lf 1843297)) (lf 3375457)) (node (node (lf 1279038238836817932) (lf 828747553117241358) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853765) (lf 1153051256106614792) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258185) (lf 8560181064089500958776) (lf 7047258185) (lf 7047258185)) (lf 7822131135164449013776))) (node (node (node (lf 110510650499207) (lf 7084360458003596869660) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390243469) (lf 2097403) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845511) (lf 134150485868566) (lf 16040845511) (lf 16040845511)) (lf 140753999134952)) (node (node (lf 44531361898509) (lf 9371810776238875213870) (lf 44531361898509) (lf 44531361898509)) (node (lf 133052988022930) (lf 107762542116932) (lf 133052988022930) (lf 133052988022930)) (node (lf 53332287348761) (lf 17181474884) (lf 53332287348761) (lf 53332287348761)) (lf 3211559)) (node (node (lf 7822230220957683957892) (lf 1130500272620437512) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 532541) (lf 7231862342004387381256) (lf 532541) (lf 532541)) (node (lf 1892581) (lf 792724799788285990) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 855771350710796430) (lf 738675560972320788) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15503909063) (lf 8560081960708442816524) (lf 15503909063) (lf 15503909063)) (node (lf 893029) (lf 8707800059272789360708) (lf 893029) (lf 893029)) (lf 105562780467216))))) (node (node (node (node (node (lf 155655) (lf 7822284257551779889168) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 828747553519894548) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 140746884317196) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906717868) (lf 140750642413636) (lf 15906717868) (lf 15906717868))) (node (node (lf 110511187435657) (lf 117658213859356) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812884133) (lf 1130511269615927332) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071971074081079438) (lf 7305739397988488773654) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 2089211)) (node (node (lf 44531361882121) (lf 139649654702126) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 1130534361507938372) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287234073) (lf 134153707094086) (lf 53332287234073) (lf 53332287234073)) (lf 3391789)) (node (node (lf 84023517438318590189256710) (lf 891797947497889800) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 499741) (lf 6494001586253917896712) (lf 499741) (lf 499741)) (node (lf 1990891) (lf 8707691956389057855526) (lf 1990891) (lf 1990891)) (lf 3309941))) (node (node (node (lf 4630618117) (lf 9371657641756916432920) (lf 4630618117) (lf 4630618117)) (node (lf 15436464295) (lf 1130494776001740822) (lf 15436464295) (lf 15436464295)) (node (lf 48933703852041) (lf 7674674275065304383502) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852679219) (lf 140751447720016) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946263563) (lf 94568603549726) (lf 1946263563) (lf 1946263563)) (node (lf 61026049777679) (lf 1130512369261789222) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 108862657576996) (lf 14430150867) (lf 14430150867)) (lf 17249067233)) (node (node (lf 792713258540826760) (lf 116561118134336) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103915996881045) (lf 1044949473161969744) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826971) (lf 135255500439656) (lf 1826971) (lf 1826971)) (lf 3522881)) (node (node (lf 13745439023113) (lf 698139315498287116) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 7674674271766769500168) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 9003074048749571244070) (lf 16443613413) (lf 16443613413)) (lf 3359103))) (node (node (node (lf 1543577607) (lf 116558433779736) (lf 1543577607) (lf 1543577607)) (node (lf 7046832165) (lf 11007123492) (lf 7046832165) (lf 7046832165)) (node (lf 936859236700815496) (lf 114359142055956) (lf 936859236700815496) (lf 936859236700815496)) (lf 134706483601589)) (node (node (lf 774704907479523466) (lf 7084333445201925619756) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8781505959783715618958) (lf 1130512369932877872) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704470204565) (lf 135251071254566) (lf 134704470204565) (lf 134704470204565)) (lf 3211529)) (node (node (lf 1220629) (lf 9371909865326282195008) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 140754334679156) (lf 12416622745) (lf 12416622745)) (node (lf 8523603999) (lf 9002758795676143108132) (lf 8523603999) (lf 8523603999)) (lf 3539277)) (node (node (lf 101165338640532) (lf 1062934733606715404) (lf 101165338640532) (lf 101165338640532)) (node (lf 869299194305118384) (lf 1153030365385375752) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 1044931877553242160) (lf 16040927463) (lf 16040927463)) (lf 6641530507245635469328))) (node (node (node (lf 11208417415) (lf 86871887822876) (lf 11208417415) (lf 11208417415)) (node (lf 1053937981860438154) (lf 15570526312) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7315431437) (lf 1153049057888632852) (lf 7315431437) (lf 7315431437)) (lf 1144050111280365782)) (node (node (lf 10671497359) (lf 123156845821996) (lf 10671497359) (lf 10671497359)) (node (lf 106114751766673) (lf 1044936279022436408) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804116066455) (lf 127555697705016) (lf 135804116066455) (lf 135804116066455)) (lf 3375389)) (node (node (lf 99516071190661) (lf 698139315229851656) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466539) (lf 96766150443016) (lf 1466539) (lf 1466539)) (node (lf 193520556769360) (lf 1153029267752779812) (lf 193520556769360) (lf 193520556769360)) (lf 3514795)) (node (node (lf 846763051944411276) (lf 85221681332238) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026937276696404100) (lf 675616915825278988) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1925227) (lf 1062950674377670712) (lf 1925227) (lf 1925227)) (lf 7084324422609508073488)))) (node (node (node (node (lf 1204357) (lf 116557896908816) (lf 1204357) (lf 1204357)) (node (lf 10773348927599370608644) (lf 891797948303196180) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 57729796874311) (lf 96766553096206) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438324271) (lf 936857580050448454) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 900803497552822404) (lf 7896071240443822080028) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486564) (lf 1044925283906158628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 1153029266813255702) (lf 1712209) (lf 1712209)) (lf 25502253116)) (node (node (lf 10035389090457605750796) (lf 7379562419573154644020) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93089501971846011145191444) (lf 1130538759554515012) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12691792317210304249880) (lf 127557308317776) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3309875)) (node (node (lf 87421443301511) (lf 137997836812296) (lf 87421443301511) (lf 87421443301511)) (node (lf 12685058221) (lf 747672310840082440) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 8560172046994641551398) (lf 7852597349) (lf 7852597349)) (lf 3309943))) (node (node (node (lf 9463472261) (lf 94568200896536) (lf 9463472261) (lf 9463472261)) (node (lf 3288653861) (lf 1130511268676403222) (lf 3288653861) (lf 3288653861)) (node (lf 99135754527527676485877768) (lf 891790797451083790) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577880275) (lf 140753058463832) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946263557) (lf 95668115193886) (lf 1946263557) (lf 1946263557)) (node (lf 97318524477583) (lf 1044926383417786406) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 129753378816036) (lf 14430134419) (lf 14430134419)) (lf 3162371)) (node (node (lf 936845489248256136) (lf 139651399532616) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9002857885867424759972) (lf 134150821412952) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056395) (lf 17181802604) (lf 2056395) (lf 2056395)) (lf 3260741)) (node (node (lf 48932092846103) (lf 747682759690207244) (lf 48932092846103) (lf 48932092846103)) (node (lf 17114325151) (lf 9002839845076273135624) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 828759094365454384) (lf 16443547813) (lf 16443547813)) (lf 3539327))) (node (node (node (lf 2617368583) (lf 7822284261949826400280) (lf 2617368583) (lf 2617368583)) (node (lf 3825606665) (lf 11812429872) (lf 3825606665) (lf 3825606665)) (node (lf 1663051) (lf 135249863294996) (lf 1663051) (lf 1663051)) (lf 1103514964915290292)) (node (node (lf 17043571204107) (lf 98967589650476) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737416622125) (lf 1130531061630828592) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098995421161226388) (lf 108863462883376) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244303)) (node (node (lf 46731190509573) (lf 116561655005256) (lf 46731190509573) (lf 46731190509573)) (node (lf 516147) (lf 1152999579059339272) (lf 516147) (lf 516147)) (node (lf 15101321375) (lf 8560081973902582349860) (lf 15101321375) (lf 15101321375)) (lf 3178841)) (node (node (lf 237595) (lf 1107970729880502284) (lf 237595) (lf 237595)) (node (lf 1153027620231119024) (lf 1153035862943596552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577847527) (lf 9076843016143592292400) (lf 16577847527) (lf 16577847527)) (lf 85771570872336))) (node (node (node (lf 1122313) (lf 7084324429206577840156) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 15973179502) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027415751) (lf 101165136543766) (lf 14027415751) (lf 14027415751)) (lf 17249001705)) (node (node (lf 10671480967) (lf 105564793733166) (lf 10671480967) (lf 10671480967)) (node (lf 864788446912544912) (lf 1130534360702631992) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108003719927611542) (lf 108864805060676) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522845)) (node (node (lf 117108525670533) (lf 10402988040) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056363) (lf 114358336749576) (lf 2056363) (lf 2056363)) (node (lf 140752589668572) (lf 8707908128071660404772) (lf 140752589668572) (lf 140752589668572)) (lf 3309923)) (node (node (lf 8117414155484147122316) (lf 1071941932995690510) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1468220762355195910) (lf 114358605185036) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15906726059) (lf 1153055657374416952) (lf 15906726059) (lf 15906726059)) (lf 7084333429808762830864)))) (node (node (node (node (lf 80273610948740) (lf 139647641436176) (lf 80273610948740) (lf 80273610948740)) (node (lf 125356406571173) (lf 1130531059751780372) (lf 125356406571173) (lf 125356406571173)) (node (lf 57729259986953) (lf 9530179598) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718443) (lf 1044943972181147718) (lf 17114718443) (lf 17114718443))) (node (node (lf 1006739467) (lf 109961632350236) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 140748495478820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750363153) (lf 1153035863883120662) (lf 53331750363153) (lf 53331750363153)) (lf 1720444884563509310)) (node (node (lf 97316511015053) (lf 7822320306140008218676) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716973740181) (lf 1044943975603830854) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827037) (lf 135253889826896) (lf 1827037) (lf 1827037)) (lf 3359035)) (node (node (lf 118208171532423) (lf 1071941932593037320) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 1153012773199069192) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 936839987864404006) (lf 7315693637) (lf 7315693637)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 7822203197156533583896) (lf 10000375941) (lf 10000375941)) (node (lf 3825606695) (lf 1130533258909286422) (lf 3825606695) (lf 3825606695)) (node (lf 128107132035271) (lf 1153049057485979662) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007157) (lf 9003074085033454960744) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049483) (lf 139648580960286) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971407) (lf 1130537658029604902) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 101166210285606) (lf 64327403610181) (lf 64327403610181)) (lf 3227907)) (node (node (lf 3422740499) (lf 1753174) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424645268) (lf 1130537662458789992) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101304989) (lf 17181868148) (lf 15101304989) (lf 15101304989)) (lf 3211591)) (node (node (lf 48932092846089) (lf 828747552983023628) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806208975238779568176) (lf 882780299661443080) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986815079) (lf 882802289893998640) (lf 7986815079) (lf 7986815079)) (lf 83572547584016))) (node (node (node (lf 4765048839) (lf 109961363914776) (lf 4765048839) (lf 4765048839)) (node (lf 10920724719606016802824) (lf 13154607172) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1663115) (lf 7674638249566820237332) (lf 1663115) (lf 1663115)) (lf 1684415537856004182)) (node (node (lf 9961448974183116652550) (lf 7822284272944942678060) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737416622097) (lf 1130538758212337712) (lf 35737416622097) (lf 35737416622097)) (node (lf 48934106587159) (lf 129754184122416) (lf 48934106587159) (lf 48934106587159)) (lf 3408145)) (node (node (lf 99516071190675) (lf 117661971955796) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548467) (lf 82472499068936) (lf 1548467) (lf 1548467)) (node (lf 2089183) (lf 8707691955289546227748) (lf 2089183) (lf 2089183)) (lf 3359067)) (node (node (lf 1269907) (lf 10403037198) (lf 1269907) (lf 1269907)) (node (lf 6778593349) (lf 140746615881736) (lf 6778593349) (lf 6778593349)) (node (lf 16577781927) (lf 9002893914660080746552) (lf 16577781927) (lf 16577781927)) (lf 86871082516496))) (node (node (node (lf 4899151881) (lf 95667980976156) (lf 4899151881) (lf 4899151881)) (node (lf 97318390292621) (lf 16510050422) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730767) (lf 10067050518) (lf 16040730767) (lf 16040730767)) (lf 17248985273)) (node (node (lf 1187857) (lf 139649654702126) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 891820488761327684) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 129755526299716) (lf 48934106603593) (lf 48934106603593)) (lf 3490079)) (node (node (lf 7822122132367603810436) (lf 747682759421771784) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575925) (lf 135249057988616) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 6789194543922755797030) (lf 942181) (lf 942181)) (lf 3162479)) (node (node (lf 10551960982613777399822) (lf 1130485979774369812) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 17181016076) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 1153030369411907652) (lf 1941613) (lf 1941613)) (lf 7822230214356251344912)))) (node (node (node (node (lf 2483101701) (lf 7895909108658213191704) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1107970730417373204) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 7674593210272011567118) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114718383) (lf 1153049061244076102) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476787339) (lf 9371909845535072895004) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 1130504672680280102) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085524113) (lf 1153049058022850582) (lf 123709085524113) (lf 123709085524113)) (lf 9445881521099734106334)) (node (node (lf 97316510998665) (lf 117659824472116) (lf 97316510998665) (lf 97316510998665)) (node (lf 103916265447573) (lf 1130534361642156102) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810587) (lf 16375513176) (lf 1810587) (lf 1810587)) (lf 3375425)) (node (node (lf 963853893275631750) (lf 1130538755527983112) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228243487) (lf 792708307113869320) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 1044926379995103270) (lf 15906709733) (lf 15906709733)) (lf 3441021))) (node (node (node (lf 13221666949) (lf 7379508360984463310872) (lf 13221666949) (lf 13221666949)) (node (lf 7046897703) (lf 1107970730551590934) (lf 7046897703) (lf 7046897703)) (node (lf 114912455598217) (lf 91269397528596) (lf 114912455598217) (lf 114912455598217)) (lf 7852433461)) (node (node (lf 95118293049477) (lf 9371900839435329765406) (lf 95118293049477) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 828759098861748272) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308436063486623764) (lf 11140792358) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3318163)) (node (node (lf 14161191059) (lf 109964048269376) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 140754334580840) (lf 3825639449) (lf 3825639449)) (node (lf 8523620447) (lf 7231871364596804927524) (lf 8523620447) (lf 8523620447)) (lf 3342663)) (node (node (lf 101715094462601) (lf 1130512367516958732) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187618913452080) (lf 7674737322161552801800) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7449927751) (lf 8560181059691454447664) (lf 7449927751) (lf 7449927751)) (lf 7895891089861657165840))) (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 13959913552) (lf 11611234443) (lf 11611234443)) (node (lf 7315480589) (lf 8560117993903508357140) (lf 7315480589) (lf 7315480589)) (lf 16577880279)) (node (node (lf 87420906365063) (lf 109962706092076) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362477585) (lf 1130511270958104632) (lf 4362477585) (lf 4362477585)) (node (lf 65426781003799) (lf 107764488110136) (lf 65426781003799) (lf 65426781003799)) (lf 3277077)) (node (node (lf 117110136283283) (lf 139652339056726) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 8707538817509052563464) (lf 1564851) (lf 1564851)) (node (lf 1585320401457315920) (lf 882795692824231972) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408225)) (node (node (lf 1279055281468424212) (lf 882790748645785614) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 125907571875973) (lf 1153055654153191432) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621353597059760200) (lf 1153030368606601272) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 86871082516496))) (node (node (node (lf 110511187370119) (lf 7379508363183486566428) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577765) (lf 747687708499165220) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966907023) (lf 135249997512726) (lf 14966907023) (lf 14966907023)) (lf 140753999134904)) (node (node (lf 26939175854089) (lf 109962840309806) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 138001863344196) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 114362497499206) (lf 48934106505241) (lf 48934106505241)) (lf 3227943)) (node (node (lf 7822230220957885309060) (lf 828747552714588168) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074909) (lf 738665111585325064) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 8560081975002093977638) (lf 1925349) (lf 1925349)) (lf 3342703)) (node (node (lf 999886538786652302) (lf 747682760227078164) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14430036103) (lf 1153022669072302092) (lf 14430036103) (lf 14430036103)) (node (lf 892973) (lf 1153035866970128452) (lf 892973) (lf 892973)) (lf 109960827043856))))) (node (node (node (node (node (lf 1161938600137375748) (lf 105562780467216) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3557138469) (lf 1130504671472320532) (lf 3557138469) (lf 3557138469)) (node (lf 57729259987013) (lf 8707908114877520871436) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307833233580) (lf 1153049061109858372) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 684626317392527492) (lf 1277980) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130303739076749) (lf 891802896575283236) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065159822) (lf 7674674279463350894614) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 2056435)) (node (node (lf 44533509398541) (lf 105565196386356) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864357) (lf 1098986071620747332) (lf 64325255864357) (lf 64325255864357)) (node (lf 12691792317210438565960) (lf 135253218738246) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3457325)) (node (node (lf 10256777027746147745798) (lf 1130512367248523272) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953559221) (lf 6789149491433807593480) (lf 12953559221) (lf 12953559221)) (node (lf 133056612319460) (lf 9002839861568947552294) (lf 133056612319460) (lf 133056612319460)) (lf 3211639))) (node (node (node (lf 2483200005) (lf 94568200896536) (lf 2483200005) (lf 2483200005)) (node (lf 126455515504774) (lf 792718756635082774) (lf 126455515504774) (lf 126455515504774)) (node (lf 57729796874249) (lf 828740402667782158) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986896979) (lf 8707908152260916215888) (lf 7986896979) (lf 7986896979))) (node (node (lf 24740957921293) (lf 9371720695450234617886) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510375) (lf 936839992360697894) (lf 97318524510375) (lf 97318524510375)) (node (lf 16309199059) (lf 114360215797796) (lf 16309199059) (lf 16309199059)) (lf 17249067201)) (node (node (lf 936828446616682632) (lf 1572928) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702859460773) (lf 127553751547992) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728715) (lf 17181769832) (lf 1728715) (lf 1728715)) (lf 3547567)) (node (node (lf 48929945346069) (lf 1130484879725854732) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114341567) (lf 828737104132898824) (lf 17114341567) (lf 17114341567)) (node (lf 15906676933) (lf 1153051258119880742) (lf 15906676933) (lf 15906676933)) (lf 3383707))) (node (node (node (lf 2617319431) (lf 117657945423896) (lf 2617319431) (lf 2617319431)) (node (lf 3825508361) (lf 16845668388) (lf 3825508361) (lf 3825508361)) (node (lf 1044945627757707400) (lf 9932832788) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443547861)) (node (node (lf 774704907278172292) (lf 95669054717996) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959233624260750) (lf 96767425839152) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364932) (lf 17181229094) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3260681)) (node (node (lf 29139004497941) (lf 123158187999296) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526425) (lf 76974940848136) (lf 12953526425) (lf 12953526425)) (node (lf 15101321431) (lf 1153012775078117412) (lf 15101321431) (lf 15101321431)) (lf 3342675)) (node (node (lf 828746454143238280) (lf 1130533258238197772) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9445602264933595545776) (lf 936823495189987336) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577798375) (lf 140749300236336) (lf 16577798375) (lf 16577798375)) (lf 85771570872336))) (node (node (node (lf 13355901063) (lf 7379409283991684235292) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 16846225512) (lf 1417261) (lf 1417261)) (node (lf 1495239061718728716) (lf 9003074038853966594068) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 17249001717)) (node (node (lf 11745239183) (lf 139649520484396) (lf 11745239183) (lf 11745239183)) (node (lf 864788446912544912) (lf 1130531062167699512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568553951430) (lf 129754720993336) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3391773)) (node (node (lf 117108257235077) (lf 1130484879457419272) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466523) (lf 101164197019656) (lf 1466523) (lf 1466523)) (node (lf 141302345474257) (lf 1044925280483475492) (lf 141302345474257) (lf 141302345474257)) (lf 3539297)) (node (node (lf 990878240020267148) (lf 1044920335231418382) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125358554259588) (lf 96766418878476) (lf 125358554259588) (lf 125358554259588)) (node (lf 7449976939) (lf 140749837107256) (lf 7449976939) (lf 7449976939)) (lf 7895981161854204739600)))) (node (node (node (node (lf 1138823) (lf 9371900831738748370960) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 1130512368053829652) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 101164599672846) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291503) (lf 8560226107782356140102) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 900803498022609030) (lf 105563585773596) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707655931444491223180) (lf 1062939682415673380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223433) (lf 891795195497594902) (lf 6510223433) (lf 6510223433)) (lf 208914994790460)) (node (node (lf 10035389090457605750792) (lf 7822284277342989189172) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93091568025198314593337364) (lf 140754334285892) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778323) (lf 129756331606096) (lf 778323) (lf 778323)) (lf 3326259)) (node (node (lf 118208171548823) (lf 1044920334828765192) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058205) (lf 8560036922513145774088) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 8707745999584586399782) (lf 7047258181) (lf 7047258181)) (lf 3342711))) (node (node (node (lf 10000343173) (lf 9371720692151699734552) (lf 10000343173) (lf 10000343173)) (node (lf 3825524773) (lf 85222218203158) (lf 3825524773) (lf 3825524773)) (node (lf 114912455614661) (lf 936826793724870670) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577880243) (lf 1099008059235991640) (lf 16577880243) (lf 16577880243))) (node (node (lf 3020136461) (lf 9371729702649489375262) (lf 3020136461) (lf 3020136461)) (node (lf 131403519221927) (lf 1130531060959739942) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309182611) (lf 135250937036836) (lf 16309182611) (lf 16309182611)) (lf 3187075)) (node (node (lf 936845489248239752) (lf 117661971955796) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9002857885867424759956) (lf 17181139032) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1663131) (lf 135255903092846) (lf 1663131) (lf 1663131)) (lf 3293509)) (node (node (lf 31337759285257) (lf 1130494775330652172) (lf 31337759285257) (lf 31337759285257)) (node (lf 1144019871287591070) (lf 1153022668803866632) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15369543845) (lf 8560118009296671146032) (lf 15369543845) (lf 15369543845)) (lf 5756068777307456864272))) (node (node (node (lf 4764852231) (lf 105563317338136) (lf 4764852231) (lf 4764852231)) (node (lf 7046897713) (lf 16845766704) (lf 7046897713) (lf 7046897713)) (node (lf 876619) (lf 17181081620) (lf 876619) (lf 876619)) (lf 2023543)) (node (node (lf 17043571204103) (lf 105564659515436) (lf 17043571204103) (lf 17043571204103)) (node (lf 26941189365777) (lf 1130533260654116912) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002017000365523092) (lf 114361021104176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293455)) (node (node (lf 46732801187861) (lf 117661166649416) (lf 46732801187861) (lf 46732801187861)) (node (lf 516139) (lf 81372987424776) (lf 516139) (lf 516139)) (node (lf 1827031) (lf 7231952429390097743908) (lf 1827031) (lf 1827031)) (lf 3211609)) (node (node (lf 253979) (lf 140747891376140) (lf 253979) (lf 253979)) (node (lf 1153027620096901296) (lf 1044909887320686600) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040911047) (lf 7305793459875714990136) (lf 16040911047) (lf 16040911047)) (lf 9371648630159615164432))) (node (node (node (lf 1677860873) (lf 7895981168451274506268) (lf 1677860873) (lf 1677860873)) (node (lf 59926403915789) (lf 16846274670) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966988999) (lf 107762206408726) (lf 14966988999) (lf 14966988999)) (lf 17249001657)) (node (node (lf 11745222791) (lf 109962840309806) (lf 11745222791) (lf 11745222791)) (node (lf 105564995960976) (lf 1130537659237564472) (lf 105564995960976) (lf 105564995960976)) (node (lf 1108007568553853078) (lf 114362363281476) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3359007)) (node (node (lf 117110136348821) (lf 16845438984) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056347) (lf 9127526408) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942032) (lf 1153049058962374692) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178857)) (node (node (lf 10551816850382935736334) (lf 1130534357884059662) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1468229558448218118) (lf 9395961868) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040943819) (lf 7674737355146901635140) (lf 16040943819) (lf 16040943819)) (lf 95667175669776)))) (node (node (node (node (lf 1089541) (lf 85772107743256) (lf 1089541) (lf 1089541)) (node (lf 125355869642884) (lf 1130533258775068692) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852101) (lf 135249460641806) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943791) (lf 1062958370959065158) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 116558702215196) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 792724804284579878) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 1062931982679998486) (lf 15101206729) (lf 15101206729)) (lf 1720444884026638398)) (node (node (lf 97316511015049) (lf 109963242962996) (lf 97316511015049) (lf 97316511015049)) (node (lf 99517816152213) (lf 1130531063107223622) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810643) (lf 17181573200) (lf 1810643) (lf 1810643)) (lf 3391803)) (node (node (lf 711652314142883974) (lf 1098963530357309448) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362592303) (lf 6789194527430081380360) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 8560226090190170095654) (lf 7852564549) (lf 7852564549)) (lf 3375485))) (node (node (node (lf 11074117765) (lf 95667712540696) (lf 11074117765) (lf 11074117765)) (node (lf 3288653833) (lf 1071941933532561430) (lf 3288653833) (lf 3288653833)) (node (lf 114912455614601) (lf 82473304375316) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852679253) (lf 1153055660595642472) (lf 7852679253) (lf 7852679253))) (node (node (lf 86321394720901) (lf 105563719991326) (lf 86321394720901) (lf 86321394720901)) (node (lf 105015105872015) (lf 1130538757541249062) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972254741) (lf 107763280150566) (lf 48933972254741) (lf 48933972254741)) (lf 3260675)) (node (node (lf 5570224147) (lf 139652339056726) (lf 5570224147) (lf 5570224147)) (node (lf 1515577) (lf 1108013062084804712) (lf 1515577) (lf 1515577)) (node (lf 14832803997) (lf 17181884534) (lf 14832803997) (lf 14832803997)) (lf 3227975)) (node (node (lf 10330573028832560988180) (lf 1130504670935449612) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047702584) (lf 8560172030501967134728) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274567) (lf 8560172052492199690288) (lf 7047274567) (lf 7047274567)) (lf 7084234350616960499728))) (node (node (node (lf 9597689991) (lf 7896161310237346398232) (lf 9597689991) (lf 9597689991)) (node (lf 10920940896786848202788) (lf 16845930564) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 15772246155) (lf 7231952420594004721684) (lf 15772246155) (lf 15772246155)) (lf 1684411689229664342)) (node (node (lf 87420906365067) (lf 7896071249239915102252) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477613) (lf 140749300785200) (lf 4362477613) (lf 4362477613)) (node (lf 65426915254343) (lf 130853695766576) (lf 65426915254343) (lf 65426915254343)) (lf 3457297)) (node (node (lf 117108257235091) (lf 9371909876321398472788) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548459) (lf 7305586267904576503816) (lf 1548459) (lf 1548459)) (node (lf 1826975) (lf 9002839860469435924516) (lf 1826975) (lf 1826975)) (lf 3539291)) (node (node (lf 1269899) (lf 738675560569667598) (lf 1269899) (lf 1269899)) (node (lf 4899512325) (lf 8707908112678497615880) (lf 4899512325) (lf 4899512325)) (node (lf 15503777959) (lf 1153029269094957112) (lf 15503777959) (lf 15503777959)) (lf 7084261372214724771856))) (node (node (node (lf 79791760533807327459983364) (lf 95667980976156) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125925) (lf 16846340214) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681671) (lf 127553416003606) (lf 16040681671) (lf 16040681671)) (lf 16443580601)) (node (node (lf 9346855575561) (lf 8265006131814288850990) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308936883) (lf 1130512371275055172) (lf 16308936883) (lf 16308936883)) (node (lf 48934106603545) (lf 134153572876356) (lf 48934106603545) (lf 48934106603545)) (lf 3522847)) (node (node (lf 7822230220957885309074) (lf 1130494775062216712) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575917) (lf 17180983304) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 7231916401692590342182) (lf 942183) (lf 942183)) (lf 3211631)) (node (node (lf 86441664369572064459407374) (lf 10403086356) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13490512007) (lf 1153011673955860492) (lf 13490512007) (lf 13490512007)) (node (lf 893035) (lf 936856480538820676) (lf 893035) (lf 893035)) (lf 98965710602256)))) (node (node (node (node (lf 4630585349) (lf 85772107743256) (lf 4630585349) (lf 4630585349)) (node (lf 1324114368627269638) (lf 140754333892628) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 48933166948361) (lf 747675609374965774) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144045712696983726) (lf 1153056757825585222) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13624270987) (lf 123155772080156) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060967) (lf 882796796832153638) (lf 61026184060967) (lf 61026184060967)) (node (lf 123159329702032) (lf 91270471270436) (lf 123159329702032) (lf 123159329702032)) (lf 9445881521099733975230)) (node (node (lf 114908697043081) (lf 9371909858729212428340) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973625493) (lf 1130537660177088582) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827027) (lf 16509747288) (lf 1827027) (lf 1827027)) (lf 3408193)) (node (node (lf 963857191877664902) (lf 140747891343368) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8523341871) (lf 8560081958509419560968) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 140748629147686) (lf 16443580645) (lf 16443580645)) (lf 3473789))) (node (node (node (lf 13221798021) (lf 98966247473176) (lf 13221798021) (lf 13221798021)) (node (lf 7046750217) (lf 1130538756467507222) (lf 7046750217) (lf 7046750217)) (node (lf 128106595131529) (lf 96766955749396) (lf 128106595131529) (lf 128106595131529)) (lf 13724904574675183108148)) (node (node (lf 6346382602072256233604) (lf 117658348077086) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 1130504673351368752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308434414017740820) (lf 127554489745446) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3514795)) (node (node (lf 12013723795) (lf 116561118134336) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 1130537662727225452) (lf 4362543129) (lf 4362543129)) (node (lf 6510338079) (lf 747687704002871332) (lf 6510338079) (lf 6510338079)) (lf 3457353)) (node (node (lf 101715094446217) (lf 85221547114508) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691389105) (lf 891787498916200456) (lf 106115691389105) (lf 106115691389105)) (node (lf 7986798663) (lf 936845485422542896) (lf 7986798663) (lf 7986798663)) (lf 83572547584016))) (node (node (node (lf 10134610055) (lf 123155503644696) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 16846028880) (lf 15772000427) (lf 15772000427)) (node (lf 7315529797) (lf 8707691946493453205524) (lf 7315529797) (lf 7315529797)) (lf 17114783975)) (node (node (lf 96216999387271) (lf 116559775957036) (lf 96216999387271) (lf 96216999387271)) (node (lf 106114751783085) (lf 1130512370469748792) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 108863999754296) (lf 65426780905495) (lf 65426780905495)) (lf 3211543)) (node (node (lf 86321931657349) (lf 698134917183275016) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564843) (lf 1153003977105915912) (lf 1564843) (lf 1564843)) (node (lf 1585320401457315920) (lf 8560172045895129923620) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440993)) (node (node (lf 1279055281468424204) (lf 1130511268139532302) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 125358554284229) (lf 1153056753664835592) (lf 125358554284229) (lf 125358554284229)) (node (lf 15638257865) (lf 936849883469054008) (lf 15638257865) (lf 15638257865)) (lf 9371657637358869921808))) (node (node (node (lf 84122371432581) (lf 98966515908636) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915728511117) (lf 792723704772952100) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040648847) (lf 17181098006) (lf 16040648847) (lf 16040648847)) (lf 135256306679992)) (node (node (lf 44531361898505) (lf 7896161322331974303790) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579221) (lf 1044942876092203076) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287332425) (lf 13288276038) (lf 53332287332425) (lf 53332287332425)) (lf 3309863)) (node (node (lf 1237015) (lf 1130504670667014152) (lf 1237015) (lf 1237015)) (node (lf 499765) (lf 8707601867903835865096) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 7231952430489609371686) (lf 1990885) (lf 1990885)) (lf 3482023)) (node (node (lf 999903581552459926) (lf 1130494775867523092) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035945575462789254) (lf 882782498684698636) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906717924) (lf 1044942872669519940) (lf 15906717924) (lf 15906717924)) (lf 116557896908816))))) (node (node (node (node (node (lf 1106053) (lf 7822320286348798918672) (lf 1106053) (lf 1106053)) (node (lf 3557072901) (lf 882790749048438804) (lf 3557072901) (lf 3557072901)) (node (lf 40136939708425) (lf 1153049057351761932) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906668716) (lf 9003074065242245660740) (lf 15906668716) (lf 15906668716))) (node (node (lf 7379382255801213173892) (lf 139648446742556) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304812884109) (lf 90170356072484) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071978771065127054) (lf 8707691947592964833302) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2056427)) (node (node (lf 44533509398537) (lf 1474612) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864341) (lf 1130537660042870852) (lf 64325255864341) (lf 64325255864341)) (node (lf 12691792317210438565912) (lf 17181491270) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3195187)) (node (node (lf 87421443301523) (lf 936833943771676680) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953559213) (lf 7231871349203642138632) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 1153022670817132582) (lf 1876069) (lf 1876069)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 7084324427007554584600) (lf 4630683653) (lf 4630683653)) (node (lf 15436406918) (lf 1130500273559961622) (lf 15436406918) (lf 15436406918)) (node (lf 57730333745161) (lf 1153022669206519822) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986896947) (lf 1153049061915164752) (lf 7986896947) (lf 7986896947))) (node (node (lf 1946296333) (lf 7084333437505344225310) (lf 1946296333) (lf 1946296333)) (node (lf 131403519221931) (lf 91269867700262) (lf 131403519221931) (lf 131403519221931)) (node (lf 14295916691) (lf 11006574628) (lf 14295916691) (lf 14295916691)) (lf 17248821441)) (node (node (lf 7674638247921714299016) (lf 139650862661696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702322458773) (lf 138004279394392) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 134156257230956) (lf 2056403) (lf 2056403)) (lf 3178821)) (node (node (lf 31337759301641) (lf 10403020812) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819226783) (lf 8560117987306438590472) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 7231952435987167510576) (lf 15906676901) (lf 15906676901)) (lf 3408255))) (node (node (node (lf 4764803079) (lf 1245208) (lf 4764803079) (lf 4764803079)) (node (lf 7046897701) (lf 11141341222) (lf 7046897701) (lf 7046897701)) (node (lf 1044949476249747592) (lf 129752305074196) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16443547829)) (node (node (lf 774704907479523460) (lf 7084360466799689891884) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1450033) (lf 138000521166896) (lf 1450033) (lf 1450033)) (node (lf 990909030104334484) (lf 101166881374256) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326217)) (node (node (lf 46731190542357) (lf 139650862661696) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565532881048) (lf 1152998479547695112) (lf 105565532881048) (lf 105565532881048)) (node (lf 1843423) (lf 6789194542823244169252) (lf 1843423) (lf 1843423)) (lf 3424597)) (node (node (lf 101165338640520) (lf 1071941932861472780) (lf 101165338640520) (lf 101165338640520)) (node (lf 1153027620231151800) (lf 8560226073697495678984) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 8707908134668730171440) (lf 15638257863) (lf 15638257863)) (lf 7084252365015470014480))) (node (node (node (lf 13356032135) (lf 86871887822876) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 15838961772) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495254455284219916) (lf 90170020102166) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 16577896681)) (node (node (lf 10671480971) (lf 7822230230848925761582) (lf 10671480971) (lf 10671480971)) (node (lf 105564995961004) (lf 1130533261190987832) (lf 105564995961004) (lf 105564995961004)) (node (lf 999917328870719638) (lf 135252279214136) (lf 999917328870719638) (lf 999917328870719638)) (lf 3440925)) (node (node (lf 117110136316053) (lf 698140414741495816) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056371) (lf 107761266884616) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942032) (lf 1062939679261392932) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162467)) (node (node (lf 990895282651873428) (lf 1130531059349127182) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 101164465455116) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 9003074058645175894072) (lf 16040960235) (lf 16040960235)) (lf 94567664025616)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 85222083985428) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745223) (lf 107761669537806) (lf 57730333745223) (lf 57730333745223)) (node (lf 1648378493627318318) (lf 8707800060372300988486) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 900803498022609028) (lf 9371810766343270563868) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707709976289488486540) (lf 1071946881670430756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416017) (lf 1153030366324899862) (lf 5436416017) (lf 5436416017)) (lf 2089087)) (node (node (lf 10035389090457605734408) (lf 105565196386356) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93091568025198314593222676) (lf 1130517868967493702) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778315) (lf 130855843250256) (lf 778315) (lf 778315)) (lf 3424565)) (node (node (lf 118207768879239) (lf 1130531058946473992) (lf 118207768879239) (lf 118207768879239)) (node (lf 12684992669) (lf 8707610875103090622472) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 9002893904764476096550) (lf 7047258149) (lf 7047258149)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 6641611576436974796824) (lf 11074084997) (lf 11074084997)) (node (lf 2617548809) (lf 1044920335768289302) (lf 2617548809) (lf 2617548809)) (node (lf 128106595147973) (lf 140747018534926) (lf 128106595147973) (lf 128106595147973)) (node (lf 16309182643) (lf 140753461166168) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720907) (lf 98966650126366) (lf 86321394720907) (lf 86321394720907)) (node (lf 105015240155279) (lf 1130533259983028262) (lf 105015240155279) (lf 105015240155279)) (node (lf 1744981) (lf 17181212708) (lf 1744981) (lf 1744981)) (lf 3195139)) (node (node (lf 1204243) (lf 1736788) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 1130533264412213352) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956932425629850) (lf 17181818990) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3342661)) (node (node (lf 48929945329673) (lf 792718755963994124) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 7305793433487435923464) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7305793455477668479024) (lf 1892455) (lf 1892455)) (lf 5829855753602429288464))) (node (node (node (lf 2617434119) (lf 9371810764144247308312) (lf 2617434119) (lf 2617434119)) (node (lf 7046832137) (lf 12349300792) (lf 7046832137) (lf 7046832137)) (node (lf 614411) (lf 8707601874500905631764) (lf 614411) (lf 614411)) (lf 69826975260759)) (node (node (lf 25840603766799) (lf 1409068) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362477615) (lf 1130534360165761072) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653250196) (lf 11811881008) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326223)) (node (node (lf 83418980840614172431630340) (lf 123158724870216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11584834534455200006170) (lf 9002677715489687502856) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 17114587351) (lf 828752497295687716) (lf 17114587351) (lf 17114587351)) (lf 3277145)) (node (node (lf 1286299) (lf 698139315632504846) (lf 1286299) (lf 1286299)) (node (lf 1613893) (lf 1062924286098604040) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 882806687940509752) (lf 16040911015) (lf 16040911015)) (lf 6420178585559972954128))) (node (node (node (lf 40133852274697) (lf 94568469331996) (lf 40133852274697) (lf 40133852274697)) (node (lf 90673421238059478307651596) (lf 16375832692) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040730823) (lf 108861718052886) (lf 16040730823) (lf 16040730823)) (lf 16577798329)) (node (node (lf 11745353871) (lf 116559910174766) (lf 11745353871) (lf 11745353871)) (node (lf 105564995944592) (lf 1130538758749208632) (lf 105564995944592) (lf 105564995944592)) (node (lf 9076798001593970114710) (lf 13154058308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408159)) (node (node (lf 117110136283269) (lf 738675560167014408) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227824150015983770) (lf 127552476479496) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668560) (lf 9003074047650059616292) (lf 140752589668560) (lf 140752589668560)) (lf 3211625)) (node (node (lf 10551960965571011592206) (lf 1098963530759962638) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12027736550504451858438) (lf 129751768203276) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040943787) (lf 891820484265033796) (lf 16040943787) (lf 16040943787)) (lf 9371729694952907980816)))) (node (node (node (node (lf 872488965) (lf 7084252369413516525592) (lf 872488965) (lf 872488965)) (node (lf 125356406513796) (lf 1098963531162615828) (lf 125356406513796) (lf 125356406513796)) (node (lf 57729796874309) (lf 17181032462) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718439) (lf 140750776631366) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476770955) (lf 9371900838335818137628) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349391) (lf 1130500274633703462) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027399313) (lf 140747555405846) (lf 14027399313) (lf 14027399313)) (lf 14093884494345342271550)) (node (node (lf 114908697059465) (lf 116560312827956) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573477) (lf 1130533262130511942) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810635) (lf 15570108504) (lf 1810635) (lf 1810635)) (lf 3522875)) (node (node (lf 7895918115861830975622) (lf 1130537656016338952) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592287) (lf 7305703361494888349704) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 8707800042780114944038) (lf 7852564517) (lf 7852564517)) (lf 3391869))) (node (node (node (lf 13221601413) (lf 9371729699350954491928) (lf 13221601413) (lf 13221601413)) (node (lf 7046832167) (lf 1098963531296833558) (lf 7046832167) (lf 7046832167)) (node (lf 128106595147913) (lf 8707538824106122330132) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852679221) (lf 1153056760107286632) (lf 7852679221) (lf 7852679221))) (node (node (lf 95117487743109) (lf 109961766567966) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 140748629696550) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 108862791794726) (lf 64327403610133) (lf 64327403610133)) (lf 3285391)) (node (node (lf 10134659219) (lf 1835104) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 1130538761970434152) (lf 4362543157) (lf 4362543157)) (node (lf 123160135106716) (lf 6494001601647080685604) (lf 123160135106716) (lf 123160135106716)) (lf 3260743)) (node (node (lf 84122774184073) (lf 882790748511567884) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047702576) (lf 8707745983091911983112) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047274535) (lf 7674737344151785357360) (lf 7047274535) (lf 7047274535)) (lf 7379382255796850196496))) (node (node (node (lf 10134560903) (lf 116558433779736) (lf 10134560903) (lf 10134560903)) (node (lf 3154485291) (lf 13288824902) (lf 3154485291) (lf 3154485291)) (node (lf 7315529803) (lf 7305739396888977145876) (lf 7315529803) (lf 7315529803)) (lf 1684415537855905878)) (node (node (lf 96216999387275) (lf 105564659515436) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288702993) (lf 140754334122032) (lf 3288702993) (lf 3288702993)) (node (lf 48934106488855) (lf 135251742343216) (lf 48934106488855) (lf 48934106488855)) (lf 3490065)) (node (node (lf 99516339626131) (lf 123159530176596) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548443) (lf 7674521149379438624776) (lf 1548443) (lf 1548443)) (node (lf 17114587295) (lf 1153022670682914852) (lf 17114587295) (lf 17114587295)) (lf 3318163)) (node (node (lf 10478020865789331144716) (lf 792718756098211854) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953940565910847266820) (lf 1153049057083326472) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1908841) (lf 891813887195267128) (lf 1908841) (lf 1908841)) (lf 7379409277394614468624))) (node (node (node (lf 84122371432583) (lf 9371729701549977747484) (lf 84122371432583) (lf 84122371432583)) (node (lf 103915728511141) (lf 2097307) (lf 103915728511141) (lf 103915728511141)) (node (lf 13624729743) (lf 129752439291926) (lf 13624729743) (lf 13624729743)) (lf 17248886969)) (node (node (lf 26939175854093) (lf 105564793733166) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308920467) (lf 1130517868833275972) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348809) (lf 135253084520516) (lf 53332287348809) (lf 53332287348809)) (lf 3195173)) (node (node (lf 7822230218758660702340) (lf 792718755695558664) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575901) (lf 6493992579054663139336) (lf 4362575901) (lf 4362575901)) (node (lf 1594336947366314084) (lf 7674638259462424887334) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3244399)) (node (node (lf 105014031999119) (lf 16845537300) (lf 105014031999119) (lf 105014031999119)) (node (lf 118210990497927) (lf 1153012773467504652) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742765) (lf 8560226106682844512324) (lf 7315742765) (lf 7315742765)) (lf 9371756716550672252944)))) (node (node (node (node (lf 1409392645) (lf 6420178589958019465240) (lf 1409392645) (lf 1409392645)) (node (lf 127005338427527) (lf 10403102742) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259970569) (lf 1153012773601722382) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986913395) (lf 1044949469739286608) (lf 7986913395) (lf 7986913395))) (node (node (lf 7453250302387237781643) (lf 139648446742556) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060943) (lf 1130511269750145062) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 96768029491236) (lf 5839167571) (lf 5839167571)) (lf 9445881521099197104318)) (node (node (lf 114910844559501) (lf 123157382692916) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702591025317) (lf 140754334302278) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827019) (lf 2097240) (lf 1827019) (lf 1827019)) (lf 3473729)) (node (node (lf 963857191810515078) (lf 140754333794312) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341855) (lf 7231952413996934955016) (lf 8523341855) (lf 8523341855)) (node (lf 15638241477) (lf 8707908129171172032550) (lf 15638241477) (lf 15638241477)) (lf 3506557))) (node (node (node (lf 1105927) (lf 9371756720948718764056) (lf 1105927) (lf 1105927)) (node (lf 3825606693) (lf 140747891458070) (lf 3825606693) (lf 3825606693)) (node (lf 128107132035209) (lf 101165002326036) (lf 128107132035209) (lf 128107132035209)) (lf 16443662549)) (node (node (lf 702640716170477700) (lf 9371909846634584522782) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8781442908838841073806) (lf 1130511270421233712) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704470319301) (lf 129753513033766) (lf 134704470319301) (lf 134704470319301)) (lf 3547567)) (node (node (lf 14161207443) (lf 9371900858127027437632) (lf 14161207443) (lf 14161207443)) (node (lf 106115288703129) (lf 1130537662861443182) (lf 106115288703129) (lf 106115288703129)) (node (lf 8523604055) (lf 8560036937906308562980) (lf 8523604055) (lf 8523604055)) (lf 3391821)) (node (node (lf 828746454143238280) (lf 1044920335097200652) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197744817) (lf 8560181037701221892104) (lf 141300197744817) (lf 141300197744817)) (node (lf 7986798631) (lf 8560226095687728234544) (lf 7986798631) (lf 7986798631)) (lf 9371630615761105649680))) (node (node (node (lf 11208351879) (lf 139648178307096) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 1269848) (lf 11745452171) (lf 11745452171)) (node (lf 5436383245) (lf 140747421188116) (lf 5436383245) (lf 5436383245)) (lf 17114783959)) (node (node (lf 9731956871) (lf 117659287601196) (lf 9731956871) (lf 9731956871)) (node (lf 97318524526737) (lf 101165472350264) (lf 97318524526737) (lf 97318524526737)) (node (lf 118211661586583) (lf 114361557975096) (lf 118211661586583) (lf 118211661586583)) (lf 3277079)) (node (node (lf 99516339658901) (lf 1130480481410842632) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564827) (lf 90169080578056) (lf 1564827) (lf 1564827)) (node (lf 193520556818520) (lf 8707745998485074772004) (lf 193520556818520) (lf 193520556818520)) (lf 3473761)) (node (node (lf 103914386137229) (lf 891797947900542990) (lf 103914386137229) (lf 103914386137229)) (node (lf 116561655931012) (lf 78074720927756) (lf 116561655931012) (lf 116561655931012)) (node (lf 15638241481) (lf 8707800052675719594040) (lf 15638241481) (lf 15638241481)) (lf 6420241635954756255760))) (node (node (node (lf 110510650499205) (lf 105563585773596) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304007577741) (lf 828752501791981604) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065159878) (lf 8707601875600417259542) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 140753999036600)) (node (node (lf 44533509398543) (lf 116559910174766) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325255864371) (lf 1130531062973005892) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287332377) (lf 127556637229126) (lf 53332287332377) (lf 53332287332377)) (lf 3326247)) (node (node (lf 17044108140563) (lf 882790748243132424) (lf 17044108140563) (lf 17044108140563)) (node (lf 4094009373) (lf 9002749773083725561864) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 828753596807315494) (lf 1925351) (lf 1925351)) (lf 3195253)) (node (node (lf 999903581552459918) (lf 792718756500865044) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1646665) (lf 936825694213242892) (lf 1646665) (lf 1646665)) (node (lf 130307833233580) (lf 1062957271447437380) (lf 130307833233580) (lf 130307833233580)) (lf 1179664))))))
set_option maxRecDepth 524288 in
private def p27216 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34a7cdc5d304453e662c68f449f2f398c1d84f9580c63c6a7c9c5b507d93e4607480129f1f135c1f74f8d813214ba7c5c5e90a5d3e262f385fc9d87186c7614f7f837a3dfa23dc47b0a5d1dd603284e307f91da630785770eea1e4c3b44f8780760f82765c3990f0b14ec76544878caa1cb43c244838906147c24347878b2a12e431e46c98f221b223bbc7870eed1c4e3d28713069d3e1609881a51f0712d4013814e8f1706bc25b85088ea31d4403a46018b36179c30047518d8e1c6439d83ea8e5306c439444cf805a021a265c4cb0a2a133a394c4b5004e14243a687510f261d5c394878b07ae15cc32a4f818d7618f27bfc02d01153df61f68f7b81a61b2c39a4f798a6a07927bbc5250a3e13927b0c7290f26014c7b04f758a4a13927b9c03707c13dc614a860e9edf1ca425a87930e9a142a7b6c2ab1d793dae2dd83ec9ed3011c1f64f678cb216127b2c0471ea93d8e21785e08e5b1e4c3b485768d771aec39646538ca601d27b0c7331e153d5e7ab80749ebf00741eb4f5d83723aca77dc6e50ddd195e23e812a8ca73bec39445758cae15d43294f5b803a13b27acc5c9044d3d5e36387190e763c2a7aac5bd09aa0fba7a9c2ad1d793d461d5855703f909f613e827306dd3d3e74487329e971ce47a585da8d5b1ab43934f4d8b0618727a5c7570ee13d26775876c89db165425983d689d713ac28e84ec9e8f128c2744f45896a0f5a7a1c5d11e83016c1fe4f3f8056044478a46cb8f0e1b2a79ec00b000e065236fc007032d0d4e3bc86de86671264772432f86660d4c1974f3b839a14ec1cf86931c9607c279cc54d07e2139279bc5311e6b15142b44e8780ce3a1a747c18d0aa213a261fc1610a6a13220d6c3a91d1d06760ce8c3f035e33820cec1ad036631120ccc19d001e0662799c03504213cc61cb853d1da93cbe09b81708c0f14c42b446038c0e15ec3014f2d81523b6c2fd826f0f3a1c163be87049e57121c23f809d01e13ca607380129e4f04dc0cb4f258af215ec30e4f238d4e15ba3a1c6d908d21c943a14f21826e05da78fc09501e13c762a6852e9e2b0254060415982b23c5278dc5d304513b461d08ed09e2f144c78b4f198a8e15a478bc51708fd15c629883e48adf15c4289856e8e2f0d3c39287169e2b14d41dd4f1385160a4c12d80be83ff0e9c0ff41e9839e07a2788c54b0ad13c3e04a80be894b1294318477f8e661e4c3bf4f0d84b6004a34cc6990c391cc61d083c28d5b1ab439883ec9e1717041f64f0980a60fba3c0c7790f013c1e1ab836905113c1601d81729e07173c2c24f018a8e120277fc5cf00b2089277ec0551dc53bee3c986c29df31cc43c886c09def096415d4ef58f361d1e3c787468c571614342862b0a5d3bce010858f04153bc61ca83b29ddf1d6c2af4eed86ee0ed2775c7910e613ba67748eeb197a08ac6544eeb848608dc64e4ee9993e33441188cb09dcf015402d84809dcb151c2b44ee384b2026c0784ee19dc2041407b8c109dc32f7c07f8bea818f155c1d5869e8187030c00480c69dbf12440854ed59daa157a76ec3950e9d3b6e1c085fb0d153b661bc85391daf158476ac3b71da71d843b1872083fb07440fe4ed184b20b7416041db89fa156a0bdc1cb0abe12dc0ed417582ea002c0bd4ecf805e0f362d583cb863e085a047c3cd06a20f2a046c08f000e0232766c05701191ac601d83de8d5f001435886ae9d971584764c6951d8f1e8c3ac4e6d85ba39b2370c78f0dc13b160008e7a9d870ea43504ec18b3e0f7275fc5a10bc1130674086c4897f12fc260852e9d7b17241124ebb8c9219f275cc4331d6f171c1fe4eb5807605da3a7c379076d1ade35b874f0a113ace09b819a8d431a0c3504eb1807a004a4f6c5a507b91e0e2d283e48ee71e443b946bb8d761e0a236c46b08da137c29749eb93da27ac2974eaf8b5a00f41f04ead8e9a1bde3c986f69d5713442844ea9896a2142753c13906dd027e0ea809e854b0aa4152836e9cf7142473d83d69d031de43a746ed9d021bb237ac47108de0b0235fc6f50ac21afc3b24ea58022067a74bce970dd93a8e30482c09d431a0c11485cf0ba61a8274fc5d3044d3a7609e81949d3704dc0ca4e458a66391274cc38f03cd3a5e3d287589d2b05ac0ac80129d2705540b280129d23096416041e78a6a079a0ffc55503a203bc0ff4e8f8d06154c30d869e9d1b17541144e7f839e39fa745c72b0db71de436d47118d7e1c42744c7930e513a1e2ea82269d0b1b943ad47038f321c0a741c7970eb53a063d287949cff0e240f44e7d8a1239ee39487930e9939e639487930edd39de387878f0f3539d612c82bc9ce71ba43cf4e71814217cc7344e6f8f461e52736c387078539ae19f8e469cd309641474e67846232b2732ce5d0769398e38e86e58f321b9236bce5d07651af635e86d69cc309641c5836e9cbf072c0ed4e5d8f2e1c7272dc38d02be0eea72cc1670391395e2d483e28e471afc39147678d5a1d9c2bb4e55826e004a729c1d103fd394625184c88f2f1e643cb4e4f8e3639363d286ec9c971ea4379c7630de51e8e3d287a29c9302841474e47870a0f0a722c38f03d11ba635e86e89c87042c720c6e50f321b4a0f3c1cf02c2079a1ddc1cf03cd0ee61dd8349077138fe0e5837703b538f60e6853d072e07c271dc5f106d214ba71cc45108fd) (q (ReplayFast.packedGroup 6 0x435e12c82df01ca186c1d482c0a1ab02c400950d38d4642b2868c0d9013d0ece1d990cf9cba1a2a866c16709910c361be830d0d11432e2d483e0a18f173c1114749871e431a388c22f1af50c3e3a48711061d43263758748a18f14cc84150c5868a0f0a861c28f217742ec14450c18a66428a85fc3a50d4a0e1c85ec345078d42ee2d38216a1730e0c2f9868aa11f0e1c16e908ea16f128c27350b587f21612859c633065942c605c81e2a15f0d1404750ad893215ba855c515066542a60b3832ca14f14c4199507d8afa41f2852c5330d4e428e2a3856aa1431e7c38c855aa13f1a941e4509d873e1a4c84dce4b03e539de0a28e5e861b39dc186509986c60a2a84bc60911e20324768509586ba0a2a849c16d07754246170908f87420f22846c6a72111422e2a2856a83af05340eb50898a6215aa843c02f011542163ce873f08cd420e05c81e8a1030a2412e85fca0ff00ec7db507d8b0617f283dc039042141e62d08212a0ef14cc73f50758a6607a2839c0a9019e0b340f98edf9dbe1bc636a86f08a1712d42858e81004e1cac7a25071836e3c9a73dc1b1096a009c73d506f8b4241b601782149f9b10dc7e641e1806605e40e781e10a5d3e1e2cf8f869cab017472a413982720be27f0c4b91fc13ffe02f8ffea0d7006420e8f44a0d30efc1b74f638b3e3d8a82ec5ad20b9416601c9058a0cf1544729432380720c8c108838f1e5d419601c85ab064e085a831c03707bd41862d685ef807a0f92131c5ef04c541461559050a0bf04dc18e8176a0bb00f41f1505b885a3dca823c59f08723dca72bc03b1cad11ee2cf904688ef11dc23d50598b42415e18e8216a0ab10e42f050538b8e1782828c11905d13f967f286c0a09f019c113504da092089c2bc821720970c441528220a09309dc18c8210a08f10bc1f0504584e20dba157c2af077a0bb2821c01701ea40fa820c5bb008e005c081903d07d940fe0208f6b207b3be403a503b8b56085a81cc51309d139a61c58e68a06f06240a0503580b23d62819c5a104293c762518f1ca06314742b4502f80ae0212816c649099540ae0db8084a053015c04443ef89ae10241f750278b5a085a812c3870786408e1ae828ea04310fc2f0501f806210ec044501d8b5a08527f9c58d1fe5406e13c8214a033069480bcf8f09ae1ade35b87368d5f04c4049801f0d5d405602b81bb01091abe3578f8ea02700bc108501180620222807c02702621dac7c2500d80b20212805c54d09c9402602d84370111401e018843d0111401602a8084a00717540728228a00304dc06a8f269fff0adc3be4f8f80a23e3a7fec61f09da1954386872a9ef701347b5829f1ef53fee28e852509093fe6291852d09011e3e02c878e8987130c1f24ff787ce120a7fac57f0bf93fce3928e799cf2176a7f8c3a307913fbe11b8d649fdb0f0417646fd8dfa08727f5c58b0bb53fa62c485da86430c842624f6f9ede1c927f3c5590d513f967758f0a9fc7155c7294fe18b2a0f5a359c6b301a53f7e0188d389fbb016c0454fdb87120eea7ecc3a303f13f5e17981409aa300ac0444d4780b2022269cc59f07c11e4e3c98d511a7208dc6a346b38d961aca7eac51f0ad11ab62da86ac9fa70ab477f4fd18a9607ea633cca3194e135c6334e578986395a7e7c05b07fa15e401883e09f9b016c75b4fcb8b86120a7e4c55503f53f1e02b819a9f8b17341fe46298d0218a433f4fb78b4a0f827d8c51d0a4a12027d4c0af00253e66353808e9e5b152c7294e3b8a660e340f44d3f8d4615ba3d2c53303c91e6628e84c88f271e4c6a582331a7d1e4e11d824d1a6d1e4677285471f591e3e2418789855a1df62e782288ef315541d58e528ed71b6c00247638baa0ff23b0cee50a8e3ea23abc0631f6d1d561c08f2c8ea71a1c71d474580563ec23a0c5c30bc107b60e681ec83e707340f941dd839607720ebc1cb03ad07660e581d883eb07340fa41f1839a07c20f7c1cd03dd1c9620d8f988dd71c9437546d98e4a1b6238cc7630ec11c2638c87088d9f1c6436746c78e321b1a35cc7570d711ce63ab87388d9b1d5c366473f8efa1d0239ec77d0e791c063be87008dab1df436a470f8f1e1c3a1a7c799069d1c563cc873e8e171e9438546b58ef21ad2386c7790f111c1e3c987068d571e4435545778ed615da288c7550a211c2e3a9851089431d14250434f8e2a0d3a178c70b05e11c1e38382f08e131c3417846b58e120bc2002c6b500091ace35980048d571aac00246b98d7200127bcc1cf1ef13dae0268f6a9f8714cc7884f6588223d92252c68509493c2e0298f0a9cdb0e847364fc180c6089a7dfc5c91d7d39160e78e448283074c0a046318d0a18c234dc6830d351a76341869c8d3f1a0c34f41e3839e078a0f2c1cf03c907ae0e781ea8be31a1c2f841fb83a207ea100c1d1040107e60e881f89f7b0e0c3444fbb80c63a7a761c5531d851dd62e887749f73018c7ac4f6d80be3db2063c683018d3a360338e8c9f6f066407082209f6b128c2724fb3830e004a7d8c11b0109035606a80129f5f015c0dd808a9d9b06ec766422580b20aac112429388a614ba146c28d06aa0a4a7d6c51709093e660138f989f57144c7d4c51709013e9e02c85cf044d3e9602c8e9e8dff1c6437f4fa38bce38e27d0c05901151abe35787329f3f14942774f9d852a) (ReplayFast.packedGroup 6 0x26a61218a428aff15fc00e8a4b03a607544d48b23002600bc1218ca4935300740e981d514de292c00e857f22b626a422f8afd04862a024d4d14f135115fe7ac857e9ed305248914aa5805a070a2bfc01d1496099c5528f691efa454c2cd857f22ab10dc2f04f69a2aa3da423e8a56a2b7074c0ea803100254556525836906ae2a9414482670a5a148c8a9860109093da61f38aa514963df48a982670bce0d5c1b48aa50512459a552c8fd003929be017801291fb00bc8ac401d84ce292c8ad801d11fa29bc2cd8f891ef928d67dc8a3494df26fc4c68b2303a6075422f8afd1d621d4a4d5c59b1f1123f674388fc930f19bc27448fd91fa00744c3895d1496074c0ea91551d62117c4bf49938b360d9429485e70b0a19d4337863091fb007452581d303aa08d48aa89ab154a3ac422f8a9c853b092c571401da2b6298c8b08a4b04ce0da41ab859b22d20a2400e895d053a29bc4c1899306d20d7c2f083ff1ef625848b5822705790a764c981d503a63ac41b4835f0b92171c2e2915912e60af401c829d12c626644c1897f0a46146c294898909ca131c25a84d511f9007600e91610a5a148c7b485c709113da600e916104ce166c8ba8a6f8866178200ec267003a0ffc535c59b1fea178200ec1d503a60d5c1b4916905123ac48b08a4b14a6007453587331d12092c527867520b245bc5374a6b94d611c452b85bb1ed145de25a86b6a2eb14b42918488a2e71fb4402917185961f9a8b7cfe11eb6283a8b6c241049629fa8b5c1d503a2125c07851698c06099a8b1c35706ca41e48ac80390659458613385e722c2458c8b3c59b0bfd459600d80171351458e8ad8a62a2c3099c2f3835706d2457e144915d8b4e17f28adca4b049e25aa7bec52d0a4611fa7bdc09301ee3dea4e6c04d1ef9270e24b812c9347067c74384e48643074c0e7851b0a5205cc190817091930834144486d808e01145608e871529181612882491576415c53e457f8a5a148c2e185c708fd09a62bf860484cf292c533835706d20a3c8ac826912d6099c018846314a51f9652b840514c5099e4ae8031005e00b413389a9048626fc3f2867113991f964d189a9136e0d5c28d83650a52272419884cd119109a64d3915904d2093c2318afd007a1d4e1208a8a84d309a4035915503a60754758823508c62a72134c2690b86089a134c35706d20a3c296852306be146c294875304d20af43f28241049e092c43683650a5226a44df89b30b42172474f915a90db146c29691590a4614a43a9836906be09a415e87e50482093c125886d06ae0a3c4e1846315f9270e4e1846315b1270e2e483650a523a7c4e185a122b716148a6863090db0d94294803d1516456c53f47e586d20d7c13482bd0a36148c29685290ea645641b287e510da0f3c1358243047e26344bd915b8b92167c74f85850cea18c2436c7e512ba118c4bf47e586d20d7c13482c101ca4564017826700620d5c1b4828f06be09a415e81cf0a4614a48ad826b136e090c57e8fa51f722c245148af909d2136443680a70fc9456e1b49159005e099c0168357051e456c23189a8a2b70d5c28d83650a52090c11f8463137e268c4d986751392132419888c989720c24464426b84d600f4018896e84d725fc0178a8084d309a4135915b12de455412782290b922a2a8adc26b04d245541208243045217244c651518a7a44c2135c26b134d2a360ea81d122a109ae8ac8269006209ac4e1c463150109ae01882430456118c57e8ebd153909a60ea81d31d624564017826912ba08d44d582290b92093c4df426988c625fc11a8a9d045217241278afc84cf099c13489c284cf099c1358a8ca2b3074c0ea8012a2af0e5c1da5155a2aa08ac1208972a2ab29ec11a896ea2a7454c121823714f5454e545822b1555454608b80f0a29f090c4df426984d226a235bc4d50d6e3d528a6c31f042502b605681dca29716942d184c4a293399434551478d0e17b4297502d8a6a027404a852f06b207a20b7c16f205945160c881930025450e16b806d021d45062a8818d03f544fe2a8818d03f944f68948e850abd44ee89491399d0a158289bc56302161b6636c8764a26b0b5c038810ea267149428f84e8a26307cc897ce970abd44b63d18e4d073e44040f98609019212227cfc54d1f3e1222895c4a30a9a0fc479c84e71e7719340be8f3aa2530dfc05281dca24f0284892c0c90251448e31d868d1dea448624f84f50975445e1ba82cb222d447e5be8d6b047a35022c1c5830c9508662d58218a23b0ea4161c65f0a9e1a7215fc2c306ba0afa88dc54d031213a27bcc1611ef143ee1c690faa233197c76150a1a1423b6a88bc25704dd44560b084c6a22714cc72d511184ae0b343aa510f89560502886c3a105d1442e0168088a20f0d148835109868a43b2883c6a7078d44161c2833f078d440e02f8220a1c73a1c241479ba1c61e6a880c39f0a861a5287fc453013d43f61d082e1078543ee0af81e2a1f3169c10a50f78d4e42b2859c143216543ae1d090ea9e9b16047a650f58a660cca751c0c91d4543ce1a083c6a1e314c484550ef8d4a06b2876c389078d43ae1708e6aa1d31524351856aa1cf1c74872c7971db5438e3a384baa1a3114c86850e18d7215da86fc6331f7943761cc8692a1b70cdc7784f99868a3e6286cc37d0c761a2286ac0b721a9))) (q (q (ReplayFast.packedGroup 6 0x2d0407a903d1ea91b262e48a9d000e089a329c5230c12277c08c852d0ca61aee21984848ca7046432940c3839e075413f80c3023e110c01b80c48ca714b429186090911030e0e780c289832a3c5a082450cde2ba2135c26b0b92046429685231d0e088c156848884d700fc4c4851b0a5225cc26089670ca6258c0d286bb12f629ec0e2822d153a15fc13584c7096a210a35dc96712c626240d285230a5219bc274899909b207044224653807e13044b389890a4614a435d8a7b0cde13a44cc84d91265130601f84c10ca629ec35dc0391539194e33781b90a4614a40e88e9b0332019427244c1807e13042bf8a7b0bc719dc4ce457f807a2a72260c03f12c626244bf84c10afe19d453d8a9d000e199c4bd897303a607444cc819f0b7e1344394457f898200fc4c48963004e25cc2cd89950b2a13b4393872b0f0215fc33789990b7e187c3c387670612178c525896e8aff00fc1ab836514f60cb413d9078898300fc4c483ff080613344c1401594ce00fc0e981d10afe080c2d38a9d04f600e4003801504260bec260865304d626344c489630b1a106c7a284b50e561b6c7408f8512ce06540cf81a11d55194e531823d148d1306533857f0b4e09ec10982fb0d92453454e803d007200540038035040600fc4d181191d3e1dac32984c113ca278c4e789ef13b62c8c35d8f5a8ca728bc51489f1145a28ec51b858d20d612d430f8f80898301042608b2515f226f45078b2b164603d40d1865322dd130626084d9166a2c2450d858d20d61aee7458f8489831aec50d84c113951aee35d8a11142e281c59185b31ff91aee26089bf139226dc5918f5b0c3e1aea260c1a9008203d4049900f15fa2c14591878b098201d23b5c01504d626244b1895d12ce25847c28131012601243b5457f8afe29fa08cd15300be04622bfc03f143e26cc4eb800700be27544ec80f301ea15fc4df49d9807e287c4d18a2113662c944eb80671626135c2088a8b003606a4021875093af00fc50f89a3144226cc545801b164a06a402185230a523a7c59a84e913ae2764360807507fe10443b18b1293b33bac7b28e871625275e01f8a1f1366073c07989d713aa03d44df80c384fe030a4d1c1d30a4614a40e880631f76268a08cc11913ad26ce1248a428d9300fc36489b313ea295a4d9c97b13f62632364c03f14162a7413d8039006a001c00a803d0f12293c828896b007e282c4ec8a87008226cc5928ae3137e2bf420e81b3012603d403a903f0d822c4c3648f9d1d1926ce0208b2304a2280c4d98ad915be06bc39280f50ca5293e50580070f12293a505ca0b131a25cc11d897a950f2ba41288b3093b3279412889d894f729ec4b78973045a25ea542c27b0c0515fe0e781d50afd2a060728124949f148c29691530909287e5278a1f13191aee35d878693ab279412489d4944328bc1248a2094ff00fc4b54a4b84f617fa505ca0b149529ee53f8245047229ea53fca99045e29fa52bcae3049229fa4fac25113e9293e5278aab045e2a2a527c23d049229ea525cae3047a2a6250fc973046225ba505c25104722aaa4fdc24704a225ba4fac98d048a2a2a4efc5c9134d275e0ea81d1055603c22bfc27f01790c862d38285042900fe2bf9035148e00fc5278233045a0c824c3c441011115fe01f8a4f14c6091c126832194861abc525403f8a4614a401f81a1037a06ec4ef83211d3e456c2748f59130e1d8c2bf8a1f14ae297c4fa8a5314e601448bb498781024562190c03f0376148c29489d70642261c7e649f98cd213a24ebc32113be275c4fd89f9007d27ee0888115003927e633781bb037a06848038a1f148e295c52f89f514a629cc027840322ed277e02a805900b6275e4eb8321951a0c843578a4293af148c2968993091126e608a8480807f00fc0e981d1143e215602b81948d5f00bc54e44cd8b36414a01fc03f005a00c44fa8a530a3614a42638a5f096a069442b4321948e08c4531403f807e456429685231dcd00fe190811d0242007403c8059099a169c10b831d007d13367838a8d0b3609a42f0403f86420474090801d00b6045c133851b0a52169c7678217099a007401f817d0a4614a42738a5f05f61abc4ef8af3141626e4049900e8d5f27d442a8a528643099c0be85230a3614a4046808507fe10fc21a803f00aa01642738321098e27ec4fc85a7153a085414286af15fa2844589885516491abe2db823713ae26bc5628ac10d5e27fa4fcc5290a36131c291817d09ce27e45408a8510aa2a1c1188b24950b2c4c1188a8495032a041188afc93f3284411889f8953b09ec87c49fb8a52146c263852302fa139c5538aa1153a27ec42ac4d7096a069442a517b8e8212228bcc36906ae073c0ea80bf018600d4145516b880e0fb28b4c11d1aa1454e155805f0f12454a1e5c3cb042e459e18e84c8a2c3150c0f951538a5a148c746847ea29f0e0c3454ab795aa08d455b51239c9e0ed27becac908262b02591c41f084e2be2382c7050e3d2a365258a63046e291a537ca6f152a093c5554a6f846a08f456449d384962a624c9c5c3132526a63b5814e934f166c2f047e5803a292c4d380f70202274c02a896a84cf1694018843b07c1007600e9159005e099c4d48a4a8aff1f94529426794c615fc00e82670a5a0da4291835f0b3610fc2f085c30b92171c15e8a8d0911) (ReplayFast.packedGroup 6 0x400e8018b92a127015483c8084a10701540449079801203c2817cf3d205d39064e38e4102111ca625b88448d3f154c39486c90d3d41ce5248a5104762992838d071048a08e464e507196c208b45af506ba0d608ec11c8b6ea0d732f41288b60a0ab050c0e24d879b0e2e4c1228d449f2315540fe8f911ca541461238c9ca08b00ac14446978c9a1a5a820c0630f11392e12c82bb1cea03243048e4b22c11d4e1078752a07b01641134e4b9c964402816c4b31ba928ee29a8a3aa01f431c807502988c21a2a80ecfb109cd406e7cd8e8d0442018c275500f9d1a440c2415003970208c45eb4ffd83363f8e179813706513f86179832a9fbf0de43444fb38a9a1d8a7cec64902ce0cba508c38b14220ca27c8c1871d1509861308ab69f0b123c89a45f188a2184c2f847058e0a445a7c0c3f108853df658286ba95c70eac2ab8ae29edf0d741484f6986ee1aea7b3c05500ba07027b1ca2f0f553d6e1f884829e8b3a1c27543f7831e0fdc2754f299c9607c2783c71d076d3a8e8808ea322c1264e0c689929dcf39cc4e34abb8c362aea770c68704ba0dba763c38b041e191c1954a7f8a8629fa755c18b1f653aa602a80889d432c1472f4e91841e191c1974e8b81d63ca273bc1c92052070a61fc4a3187d2d061cd81f2966b03b47c84b3183a60bcc7304b2587062c9472f4b2b8bbe191c33e4b29841a058c1974a29819e0e6c5144b259ce63ef2591c20d1e1d2c6678f80071e292c4e29b852e9613055c0b48012960b398c1db4afd9c9e0eda57cc32f131a132a579ce4f03e52ba68a281fc95c73a8402f8fe295bf02844e34ad980c608a256ac15300252b2617a8630958b00e410a4ac185b60eda55dc3a91486096407789931f760b1255bc4510be12aae17980128d7b1af439042bd857a2a641604aa7806e112254ac3bb152a07a2550c03520652a6602f8226952b00cc0604a9383d20eec0198f14951f0b641a64a8d9dc22f9466680f918152a2e0818be4950f0ea47484a8584f20cc253fc0cf03e529f6508833094f70dbc12e85848763393c1d84a6f87160c448224a63806e0f9252bc0a1021d293e02c822094970bac66c4a4786220dba521c55707561a8251dc16d03d528de1888290946b0b4c76e497b8a6a25ea137c5fb04dd28be39183b4945b050c31984ca945315040f94a25872e07ca3aac2ed19b10d361bc8edb0eaa1e841a68723076d288616d83b8943f00d480d49a9871a26a250dc1670995285e19e83b894230d8c1484a0f862a0a42505c28d05220964176426f815209ba503c54d0909280e1f884ea93ff0b6c1d849fb873641ca0a7c025029d18162138604853b107414e49f5839e40b24f8c379229127be20d8f6e93d716a41ee49e58b623fa24f1c2d322e1277e023916a93b70df47b449d98956446a4ebc4a3222927562a1909c93a70dec73b49cf881a41024e5c59f20a90fbe02883ee9393019c801437f804e3d12056c37f015925de2a18976938f0e0c0ee47298aa61ca2296c05b0a5926fe2e38f62937b10747ad49b7804e3f824d9c05720e126be1c79082935314d484949a387463cb24ccc5bb053e179430749958712079a4c9c5550401130e2d484c2931b00f480e4989887a3f7a3b1c0670ec525fe1cf8e4d0f4625fa4c1c3a3227d25fe2a1897703e219340be84e892f70eec0f480951d2925de1cf869292e70e0c37287971cbe42cc7de496f828e259e1c18e5e84030e9c077820092c714ec2af4961817243ea4aec5390abd21b60f986f102192116049801f1351210e2a0818103e11f9607181248f8713e42b147b18aaa1e2e0718e528f0f157c3c0cec70d251dae2ab83ab0d391d9e32490cc8ea70e2c84c832a8e53185c32e869a8d93184c2c246bb814e0772329c65d1ecd053e25b8309029d18162c68e791eb514b621a9168898700ec2614523886e3f7a260c0290b320f5a1f6c057026e06dc0cd429d835e3aa2061c0c30f62051c3e140c3829a05243d6403f885a3eda00bce830d1500565338015007e29fc53780c302320074033803f14fe030c08c801d14de017c00b40c381862b241248a7c8187093c3a9401794fe14b429184890bce00fc1b2852914de173c0618fc1053a093c1208b1313ca28bc545804701f6169c08c801d137e001c00b80931e06085c18e831f142218c40988f9b052a1aca190c3ff1d5d0a7601f8f7d144a2b04564886d049216d453e83ed0b4e046439d801d0fca26bc3638007002e01d430281a313fd030e0618251049e2aea061c29d159100fe2cd8f890186046400e803f12d61304190805f00ce45d2260c66f0981178e1a181988983130401f896b0b920c8433b8ab68983030c08c801d007e25ac260867713262adc1b4835f00be0b0411144c18b36030c08c801d000e085c01f896b06d20d7c1b285290642017c11182c10bce1614320863086430c844e98a94864308d411c8aba84d70fd42214119806a0c82061c03f018625dc4b7803f047e178c4bd40c3818629f48b686771525030e1228241157619dc56a401594ce005413580c3150a290c1178a46818714b4291811913be1d9c26086bb018513063b3865304d61934337866709822a7413d800722c5030e3298767163200fc4ef80c3165214b408c851b0a4614a44f583ff04d61b248b28729035228d23b3c5c9055a088a394c041138e)) (q (ReplayFast.packedGroup 6 0x2d8c668823d196140de2559036a48f02b4922c6eb0f423b6a921ceaf07ba1ac42d4832ea2df333c65d82371a2d2e9e29d839906f23b5253ec03d14f90c5e1c58316971b1ebc27f87d88f0f14ec3c34a8b972a2a2a5c2d16f171a08dc1268b84971b45bc5c68233174d49061bc9156a47f0e6c897523d8a7a1afc0f7523b8b4e41b281bc2f3206d09a62bc826899830c746604643981603ec07f8b6a894b190c2525185a30a3282193c98d098e0c9c26252398012001c07852378aa6290c1d5877503f929ee1c58a7aa46b00ac0944ad580662b52919ce0b1c3e104c5e251799eea11fa531c5a514c530360168ad501152d1607d80f7168900768bc801c97cf303466f80f917cd46ee8dd923317d603d45b5523381f203f45a2523180b648be0178088a45b3a5c0f851bb98222f7c0818b489817302c8dd8ccca25f14f489781f0a45700bc7544a478632291a914c16302a63a2a6b2cd65245208c41248b8aa4532dec11e8d3c9acb35945e6822f1b3529f61c58037007629f25cacb9517d604045b54b95820a041c5a24a8b999a2a2c5b14b83972a35cc6bd825117052e569148b9d04762e52914c23d047236b2913c2f302a6050272ec18d09cd201e2518f1d08d6139a164c80705913306757831f0995230e555836e914f0a7c14d8cc08fd71c642b042c98592230c16b87ea900f0b6c40347d586f239747ef47cf8f9e0b6c45347cf8f9e0b3c3ea48a785a2229a912c53d072e488e2b08e9703e5488689181f2a43f0e6c8a8521d8a2a0502898c53d072e44c290dc5250911201e16782d50fbd1f8e27f88068853140c037849308510b2616882c90fc5486629a89aea42f038c8a051bd801e001c0bc463f8c7e46f290ac0ad1cc64682909c0e30ef1484674981c8a3f70cec42e51f787061b943cb89c70d1602848fb409b813647ea3c5c55507461e2a737ce6f0d15483e2d185838b0617f283ccf3320f6078a4ebc53513ad3d7629a81e8810f015483c80868ed700448cd40c7817605740f1409b8ed60e248bf83ab0aae07f48a68779018e073c341813d06de026c13e81e305863d725a7c63b029a2d3a5f2cbe516c603d460551c19dc2470410b520d805e0212008c011001e03c2905c22d1949482623e84730881481e2d4864a8c5b08b465c413d827a18b417c41d786f6075a902c221149e018c0df50a98c9242a2901c18f00aa071a574c55115d142f61d190bc94ff0e7453f510da21a0f1a900c54d12fd47fe1bc868aa3fb196c25484e496ef3a2c5bb80128c5717443155121829244828fdc3891fe11a361be868ca37315348dc8a0691c717ec47151c7a38e397a8fcc65f1e8d47de2f9828c8c5f18bc25582f8a3a70b741d0838723a53eb62898faca3eb0e647b144ad895a18c28f9c011017d3a8e72687a31d450c3631d8149061947c624e84809efb0ddc7be51ef87e2111a8e6ce5f1f7a050c8e651eda38a39cc86c51e9870647a28f5c339231a274a8f4c7a70f5628be1598a2ea18b0e8c86251e7805602fa8f2c5790c39478e2e38584a3c31a9434e51cd8c6639428e0c62d23810ace1c191cc81370acc04d51df872e0eda8eec28923b7169c8ea51d9806a475e2d08216a3ab00bc10b51d384b239c43d386ef1d4547462d0828ca39f15347a351cd8dca1e5c72f91cb860e3ef28e4c5c91531471e1848fbca38b0dec0a68e5e9ce30e0c37287971ce13a8e1cf8ea2a38700b40b84e71938e39c434550278dca397a387c03d204d0c2e373870f0615470600582f8a37f002c0078084a37b19142c25185a30a338a8ddc0fd16c546e624483f1093946de2f48488a36b001c0b940c1801a001c06051b38a860e7c0f851b18056351a8b0c39f22c146be1f88f9ea35b467c01783289a6f34dc16251ab87e240762a6901ca353182406482bea1c7438c15f4f639ec61a528d3c4511e39467e194919f042917fe2d385fea34b185430c858485770b0403182baa12b028487f4b5f806600d419742c1a12a0b02131cb6f16c208c45af409b8136098a382c7052341468e255852ea3430dd41db41098c9214d4084519f865216ac1964743815217ec24783d10e86043a378c60319a505b632684ee821305b4728406d80da1bc4084519d87320eda8cdc05d0329466635291049cbb39741db519785d61aa466c51959cba3ef28c9c3a31ca546461238d7a9c830294720518f8a4e1464263506ba0d62d94659823d19c543362e190cca31b398c1da518b893a34526a5cf1f000e3c3a69bce8709112dde0c58fc88e232ddc6a5871117392dde5bb823d049234da8c4c377230f051c72f5185846232ca10fd0ff0c32004c10f82c4a307015402c82baa12b186411382ba862f0d8c18b828a91eb0b6c16888f4878b42541e2515387160c448a94b7796ee08c45c1518187160834822517f87460f1a8bec5cf0c3945de05381d8a2eb02cc04f517187061aea8b7c24b049e08d46c0516d8c920f928b5ce8b1f914596254865b0c822b22794c39f0a863ca48804e4b873e392a8b1c3d11be9456e0d28b50a2a709d41b7514d83fa01747294169871605a405d81e299ab32c460582a319a945260158084a26b3a2c0fc511ba22a25f4126898ea22f144c28b8488a22b25e455e8251159543e655e8a97047225e2866c5c50d413b8e7718f1f051d42ce1f8909d8a9a11fa84cc02b010d) (ReplayFast.packedGroup 6 0x216c31d87f50bf60f4424788cb1bf60f14627849c90b7177c494449389260b5e1e88928814b01cc2cf85a10bbe19bc333866b014a0b5c943808f05c60b845c985fb11b5124e9478bb885af4a1c49784cb02860b5c7ce89950a3a24dc249891511260df472f86e50eb6215c2b0853b0a721d0e4a8865f1299124e16b851d126e071c3ba8fbb09262e0424e8857171208b45d14493883a10446e682451ab10b5e16b8743250a216c27b84928e87214c4a684f90927147449b407180e2214a16bc4a3098a14c449b849d10ae24a471185030f7a01c45e540a580e6167c2cd85a10bbe15ec2be866f0cce171433580a505ae023449b8f99189e147405e42d7a5120b5c249856f12ad0296039859f0b42177c33786670cd6029416b892f0927132c016808b001e023c08d928302e20e247ae42d780ee023c1718115023602f42658e9305ae027c1ae8355078d0b5e2928517098902f62fd88dc814b166c2d085df0cde199c335808d25020b5c1d09109017a245c05282dd0789029644a880b11ba1d0c10280a517e902f62ef808d0cd60e84884855900e6167c2d0866f0cce132c0b28ba91d5202246a38387017a127442b8ca5092618b62fd87e6892718b45f342d78bbe01ac337866b10da124c16b8ba8892723fc40582d1092521b68bf82d7811e0e1c17440738b3e166c2d085df0af615f433786670b8a19ac039808f058e0b5c1c382dd169e01ac8bf8ba9189e24dc4368492989f023416e8387220e3c8c1d2927f0a2e14cc9464ba98bbe02342cf857d0cde199c2e2866b099605940db9009189e42dc2518513098921b65a7866b0cce19bc2ef85a10b36167c0398ba91c5a35bc6328e068927252c47f880b1172124c1cd80cf0a7a21b2627c3c7074a198a5d4c66b0cce19bc2d08b4f0bbe166c2cf8073011a4a0431d8c4e969f19ac33785a10b36023c16b82dd1f36350216bc2d70cce19bc2d0866b2505215e248848d10110b5e33586670cde177c2d0859b0b3e01cc16b8d5100e6023c17483a121da215c0468b4f16fb46f48854b4f83863eec5a78ce5060a2df25a7cda31add215e6a9817517520cec3de8853103a215c0388b4e9753374462e8de3053a2ea26a8c59f0cce19ac28e859b0b42177c3358d51126e12746c182051ae1360e46d87e7092201c45e44d518b3e199c265859b0b42177c337866b1aa10b5e33586670cde177c2d0859b0b3e01cc3fa891500e20b5c2658bd91aa300b46a38da485af19ac333866f0bbe16842cd859f00e61fd448a807105ad313e33586670cde177c2d0859b0b3e01cc3fa8915123e124c27e849d1c412df61838c4e8e8702f46a842d78fea232c48a891705ae1d0a039c08f05c64a0c6c18d5300e647ec94588531ace357c20e8b7c80e7245441e8073252a2f4a945d1fb040a20aa8fdd2950676378a6c1d28305c20b8c944856f1b0637a48fd928b067620ac4298205091a3292945c915107a12342818e20a3f747ec48f4d8380ee4a2a6a9c1c71f7635066a08b7d175208b45c74d419aa6091411c8d409aa7354c1178d82a52b2dc40d98ce4a527215c42e84fd10a54a4675484888f0314ec3c04b9397261074947cd63048a37525c9cbb917022eb4201822d17863a345c94de785c60f12632c4b3096a368c632802d1a8d368e6f3822d1b454a367cc854705d20e1c883835d074a0e8c148861d1a9614b4244528b9e3636966f48d71045a3692944c121011d4a1e6f28d69048a2f4a552cfbb154a351a8dac00f23690f161c383c4a50b4a140d9841d1ba94a165dc8bad080606ac5e1877516b94a0e1c29257078d4a0692b91048a3b14c428e527fa116198a28ec4c50a3a15aa574c3a315d149f62988e50946f0e2c1b18a36a2970024003808124213e2e8a585fd0d0e3e2a93dc9671df607c293cc4951dc949de29d8379073215843ac875b0eca1e8c3cb872321ba1a241da864d0c660cd433e479ba1b218ec3cd527586f6397a925c05f1d7946c692584828c2b0e743c344ad823646c21b4c38922fd0bde17b84ac84c31854130401586d200542f98357051d44b62a1912ca0030174800526986ee49a26cac24304563652939c0e302551d4e2ce87529d9314ec764855ea2f315348bc527187320e54479526f9766105c5e6526d86f23cc200bc0170abd3e761a18f9ca4d7003400380c4a4d346340ee503782a640da933cb99045e35da932c53b0a7a14e445f52638b520f92930c53b0a7a1f7292fc397108539264b989c706c63922776c3971dd92d060678b40890b14842958484a43715342734be58a3a486a5efc06507f902f6006800701792d262ea8584968b14f437186e51c9a1d6c0f980ff0ac104065f28b45169204045ef524b940e0ff23dbd24b0f6d302e7dd84e48c87302c3218b49020e30427a4c9e51e92277a53eca7d07bd497629d8ed6a4b70ddc76b52598af20ff23f5c7eb0f511e063c08560a4af0d6c1a8832aa4ab057c0e44f759eea1222929c3751dad446e2318bea827704ec0b95115845609045c44b2387160a2c591828e8e231c445238acb12f208f454b4b85970a445251dc5210a5611fa398c3850e6112961c68a3a85eb0bd425247e3883e37d23dbc7e30f6d2e1688d824b049e2b925c1cb851705494629d8560862f0e2c1068b29062e0ca2927c37703b949361bc919ca497140c27e87b8a493)))) (q (q (q (ReplayFast.packedGroup 6 0x13b45118053046e289c0908dd513e61ab439244ed805e015c0dd9015092e022a133ca2b153e405411b8121157d00064d08a610a4e14642628655000212cc25b8a2b1412099c0dd8d588003268432a852107ce298429384e50a3213140178af7025e19f451e84d5129219e40008a2b164e4052000c4d5025e14143a6874b1d123bac27680011ea9141629083e70a4e13940978505125928f651e8ab5202a08dc0908ad2925b00bc09789491bce1422282c68300ae28f4511823709aa289c28286790ab20f0435446558a420f9c530852709ca16d428c84c5025e135c7c787370e1a1954259892c934329842da85270a32131457b812f00b23e944d08f8f0e6e1c346f484b30cab2c2c30f86549bd3135c29083e70a4e1394017812f202e252433e8de79bd219e24d0c52107ce29842938519098a31747d284e500b200bc57b812f06d60d844d089d1147a28ac26a84b3129219e46f38de983420214593c121164d379e26a8ec50d6d2c9e0178683093604743548341164d274602c9015022e04841608a4e93433e9457b867c844b00bc097835906ce3dac4e881b7065a085c108857904f208944d0846313b927464e88de58556293a659cadb160209346594de38356405a6f0cc5d0b6a3d2a6edcf61136d3756017831d037a46fc0bb4dd3825e176a6b0c99712ca39e44db4b0f961e265a6aac58d0c3e176c3b78e891aaa35844c84dcd88c62702133c267153d355e556823915c90ab63438683055a45f25a1c9910bfe25e2586c68722b928765a18b0d1aae28726e2c03920ad36965738251132135062ff8a68964304840464b0f847a2aca4efc9bd0e4e3bac4ef4af793c20c862d086870d0a0c824f0c12f12511d9e1b5835913c10c862ee8584825f04bc1908a5912da1044530412f864200bc09791d70e1e1d9c64e8b1493c30474090828e8ecf0c84097870f005e475c3b3840514c91d9e64e8afe84cf08ec56d412f825e015429083210d0e14ac342876713c22c542d082670b092786097832100b22a8c11d89e08ecf04bc02c8767081e278411d8aa893c30c841ff85190a4e32746a0905d1d9e459a3b3ca65025e015419083ff0a5614842d0917a84cf170c244412f87fe00bc044836b0a5604bc3b39169022e027a097c02f07fe022c0d0808906420dac1ac836106ce149c009812f161e1d9c8b48117164e0bec6068141037646b4160828f240a099c4f08ac715c208cc55449e195ee2a8c4dd89e115ea283402584b510892bde2018a9f157e08cc56d476787fe00bc04583210a32149c57b870f0ece4172587c32107fe04847578af795ee2c3c588840116412c3e20a8403161d2bde57a8af708122bea593c36b06b2084410b85a7051d0c86593832114a9361e6b785ad16922ab411a8aca996717fc55f4b2799662c9c20b841b083e0ffc6c3898a9b4725d411b89789b0f2d249188b2102422b1c11b8aa899672c9c20d841f079e0ffc6598d8700b6262a6c7c6ff0439361e6c3802f1315361e2bc84710b4e0ff44b68d8386d614ac1ac92310a5a022c090809f051e004c81b8210964f35bc53249e785f6022c0d0836b0a56045c08e89e71382027c0258013181a04bc5098845096a2c9a6b7c5a11aa52d2634386851691358e26a83e89ac317d43964d598072417a6abc405136d35562c6841f1ebd354e343868523c5354601a827902263c526a6c23b155d17fe343827b0bfd351e5938413131532ce6598afb082e2c826a0cae1081e2b72659c41b08422bda650c66109c9327664e8405081e2bea64ecb1108362bd2632c6870d0a16b42c24c5d8b1a162c5834c4f80b248ba5fdc5a924f92fd61c481e28cab13542de865497cf0c5409c4bad863a3cca5d5c263049208f464e4ba98ec611ac78e4b9f872e14f476b4b938e3a1c840bdc6e50f2e1c640bd8fbc97130eac8cc4b4f874a47822cbc54b074607f2012c0250b2e082a552c0730b8a1782550cd87047208b45c0494d84f22632471c1a909ae1422436c27915411d0e2e08f088afb19ac3378ce88a3b3284659822f16c900a6014820a892735546a684b31a9d081e1bc8ea082df13c44ae40738bbe24a4335859f19f20f442d0820700e63e74497407380e605bc492833d108d05be249866b0cce19bc2cf85df1bca05bc4a5902d1bd5124e337866b0b3e124a0b7c59f040e05bc33785a11f3a19ac2ef8de51baa1474494457b9cc6259a28ec403083a376c7ee8bac840f081c48344938b36124a103c66b0cce19bc2ef85a10b36167c039857b12760cdc103894b0c7637aa103c3371bd612bc19b8de50afa21b422e8d57040e13b43958e810a3a19343a185050fd714ec3f590dc8a3b132c0a1851d09f214e44298161112644e471f486d866e37a228ec51d129d15ee039857b1249216e09080888afb37541828d628af719ac337859b0b3e0cdc249cde51baa1054201841d1bd2118c5d68de11bb614b45fd43c5973e12cc5d540a58286132a039c59f0b3616842ef866f0b8a19ac03980a5095e124c42d83c5215a15ec2be8501252515f66f28d69045a08fc6ce805904520b846e2457b9bce01dc04782e11e36238c27e8de51ad208b46ce43c5814a216c33586670cde177c2d0859f09260f141e8808d1ac2374c1168aa51b1d0f1633586670cde16842e2857d0af6177c2cd859f00e60294249808d2502) (ReplayFast.packedGroup 6 0x25e41b5847f0b9e12121b5c979131e2d24242431f800226342f9836b06b21414147848b063e19540008c650e1e00f4295852106ce149c240861900aa044404a80f1010a3ac491486639d56050218fc31f0cab0004315c4311d5d17fe000848b0bfe3192282c48b0002319428285ff9ade099a282c00109163abc29585210a0a17fc4dc84468bff1414000870f09164184757803d06b20d9c1b084472152403483945898b9628ea282c00120c21c3c2d686870a560db429085190c560d8475d43cb8002122c83083611d5e0f2c63285ad0a0a35bc2e1831e8a0b01ac2238b491aad0f2e4f085d700d6122c0008c6507e6111a1b0c0010b5a00f428c852707950c9e6e284c8864301ac1b5836d06c22e141278710863f122c51d4003846a2ab2000c00300020c7c6b78af5161a117458b431f8002296418f8321064d121611b89748643121458085a70bfe2d241908abe890b000c22f8a690232169c2ff8b490ca90c9e18f8003165e2bfc08c845f13810aae1558484864308dc54f431f94aa1174001c00114ba000c2f9831f06420c9c58a8aff131e14b46e643278b4235bc4c2843f20de1d043b386ad16350c8618f8001064e2c541908677163d0c8600083211d7e2b742e4823915450c9e6b78a65063f0c7c1938a5c89db015c8154327800229642378a6c863f29742eb8663063e0c9c5c28a5d0cc60c9c18f84ed04a22942276c98100061464293846312be09e450f85ab1316265c25984c501790c9e282831f0b62000c2f2812f064e1dbc3b68e890ee6293427686f50d6e26044cb8463136e257c2c489648deb3dc474646b789da3a24001812f047a2a7c5598463136e26b44fe858984f22eb2276c68509d90c9e00185891ba50c7e0018001025e1464293831f15ea2b0c58889e50ede3a2423187251376283413c90651e660c9c58e84b301791ab601786090a561484948431f863e2932331ca5d000617cc2828663005e016c21a9231022e1d9c6c192590429198e282824f046e3a1c4ba46058bae2e12282c00114b1000e0008003161a2c5a001cd6f00062bfc59785a70bfe2d245658aad046a263c017805b086a48c44f3821680073504001431f886a0484918400386d60d840018a4d046e2922001c6f51d19000600186870d0a181400085a10a09000618f845d08be00045978119138100063318605063e117c0004663863e117422f812f0bfe2cbc4e28a1f1aa216ac4f48de10539000600083e70a561484240800107ce3ffc32a80350d5a2a5c127866312e91ab601a800107ce08f411b89790cc7015408889868cab26c411b89ac863f0c7c302c3e7000228ea18fc31f15fe168434386850a0b170c2c2431f825e16d418f89dd053a1ce43b88505157e17fc7f48b008a0b04bc126824f15b626047678c5d0bb50c7e2da812f063e2afc126824f046e2b6c4c08a9f00aa3b3c74f8c5d1616176c3b68eeb07d2135457d431f8bae00041f3831f130208f454f8fff14750c7e0178055022a261a14ec04d1f25099e2e18a3a844b3c0c51d400394ba00065308af707ce04bc3428001088a000c57f898f008e08942d59065231e284c325829d035e12d418f81c50d6e2b9459b82391f762ab2112caf700062bfc000898f14c204bc59984b3137a1c9c3958eeb1d023d944718b3714623eec556823915ca19b459d40038b6a0004530812f0006260411e824f153e2afc15685ff16062c044f2876d1dd63d947c78b0b1f7628aa001c0030b6a2bdc53080010d0a089413384ed8b56419418f918f0c95099e57b8a61000216d400182250b1a04bc13385a70bfe37146b0824f0c0a2b42133ca6115ee00042da8003044a04bc13384ed132e093c56844ed896618144cf866d1aaa266a133ca610b6a00041338b3d13be2642133ca610a4e14642628af700020f9c2228267161e04bc276426794c2149c28c84c515ee0f9c222812f055a099c4cb84ed8966252a133c5b5025e099c7a48b3e84cf16d43024225970a25f42ff8da5044a181457642258b56287c23189b4800716d457b8a61000204bc19a8251047609345c2898112ea2d0c00185ab143e118c4af400393020cd44cb84b31bc625a47dd867c80032bdc01780010b564194767821514ca08940018a05049a28042ff8279142a118c4d24225825e2bdc53080011d9e29942da8adb196608ec1268a9f157e3f4c58189e50eda3bac7c78a2b1f76358c5854003825e2bdc53080011d9e29942da87250e4e3bac00182250cca2bc2112cd6315dd000e0978af714c200bc000903b05f6299439287271dd61cac36d81b11f06000c7c9400195ee299453085270a321314017812f06d60d842da8c5d00022c1c1338f8f147208944e890151566048411b8ad0844b0004530812f0b6a149c28c84c518ba2c1c1338f8f005e2bb411d824d15662b442ff81211fa62cf48068225167d099e09787330e723a243b8837f1432099c576823b049a2acc56885ff1fa62cf44f28b3e84cf371418e8dd50b4e1d9c83d40019342000413384ed0cda141456b82371571141609785b514c23e3c3998e890a4e146426281211baa2872276ca61025e16d47c787390ee2149c1f3852102fa139c34286830cc6172c276823b046e2bac55e89e50bfe2b9a276ca9b153e12cc6f142679342149c28c84c504ce292411d8a5084cf00bc530812f04ce)) (q (ReplayFast.packedGroup 6 0x1de2216c4a3039e0de41d7868f07321aa41da85450a161c6c274897f00ca22c474a8fc313ea10b438382ab1f1928ee2518f389427153c34d497d9162211c4998199030225f24fbc37323d5265e2a58f2d1caa07f24c5c1ff11e10da649b853b0ac21d643ad8e4d0f461b943cb91711db6436444288cf120e26144588369067e211c27f8d1e930b458453f90972201260624a856e92fb150c1cf81f1192e1bbc372897d125e13d48c48933110a1514356497d8a860e7c0f886f30f52393438d837912ee0ed43268335067219ec324890692eb1a9c4928379067a277a4b6c53d126e150c86989388d930e643c344bb829a12ea141c6170d9109d613a828306dd2116040807b00250f5e7d88f388047008c1eb4033812a00cc72a47079ca61b761a881e88b9b179c2e6858481fb344c60a80fd16e5061609987070dba06123ccc967108a271a285c5451f690c963cc9088850314f4916855c843300d4140832504310d9e018843107c10d6603181f71d35005e29d8016865700c41ef42ab86560aac561824714a10cae1558a7914ca19c41958ac30a162942195ca6512da26241b38a6514f225b41558671206a00041ac832b0a32149c2628917142625d44be84b315da08b4559497d95c208b4554497595b608b454f49718bf6232a4b6ca6514f20aac00083590a320d9c293896d12fa25c44c586710656265c18289750b9217842cf84c5130212cc48b4975800225c44be822d12e925b61558001148a0914528450b860a29c2156d10b03850aae51d8ac7149a2b0c1188a7907821a0c15586a90ab22b0c1568abf130a2924530824912da01641e58b21024227dc0d0901f0a1629524c2c98515522b2c6a38e8716212616207841b084e2a8c5658e8713092b2e02c8b21024206ec80f8acd19392a8e5518a9f12ea016c018885a855b19cc15642ab94760aac0008a4904622912548c1151d9928ee55f8a64855b00042c7858b15210aae56582ab055a2932155cacb149a28ec1558e8c959b14842938fa509d21d8a565cabf14ca2b1e1218ac38002291255fc67714f12af61cb837703ba1b945a28f0695730ce44ef4ab589461312558ca351c9e29fa557c3f91f3d2ab61b1835506512a9e03985e0954302d47d446df80161b7a54dca9b15422ffc22e8bfc954311842318df495373884600845f1bfd2a5e24b8448951349245448b6f046a32f2544c24f046e2d82541d12d0eb129b626e8cfc89b7136c3854a698732297616c91a094b3258c2ffc7650e4617fa51ec9631da6181251cc37306720ed2518d1311e620a7c7644a2b8a921a6a302c3770c09229e06488a6944f0e8416e8e74914f229c66a4a238a7624b250ec4ff226d2826801822f049236824bcc979195d1e4e3c9823f941208fc121822b1b012826504822d2321286e1168ce6943344340474a15954233a2509c00115122a0c2598a90941b329488a9266941335cc1188dac87630ec492f46918a761a42502c98f13a52806737910093fb117c22e8bee8adb1a8c2b649f3872a0eda4f4cced223634324f3c08302551cee6c7873a83b3050c05081d88d9f0b7436749e187120f0a4efd25f1c9e455a4eec377173d27461bc8b9e937713e44dd925e939f0b548d049c59da60ed24e0c3ab058526ee74b855c9373192450d44bba38a432425d49b5863e31124d8c3ab227d26b62038b6e8daf0df436b90d8934b154472e49a1810607224cfce631cbd266e1d190f2931f3a142b1497996ea08bc66249699a3e33e425a8c4c8a3b41c428e49658eb61e5c86c495f89223b5a496c4910ac11dfe29d90dc8ef7192c3404767864e31ca3a6c2430456366a3a5c54509cd1c461d190668deb0cfc39846cf87423bda35bc77b0d9e034a356c5330ad519561218d5a8c7b089c65f460587320ed22ffc33d076917be2308cf28b670e0c37287972052271a2c4cee7229d15fe25984b5164914160158aa6890b16cc20d8ff2823b04748a443cb80b23dfa1b5cccf16da03ec6094361871225ea097c12f1a2e34242058cfc864f0c9c63784d91a090c9e26b84d518f50c7e1338c4109663122133c4b7096a33d2112c4c721961322097c12f1a16103c67d412f8842102467f40038bce47942fe400180062974000870f025e16b401e916c825f000409785ad1b8a146429384c90bdd04be00090610002319438782fb025e12bc4f0843b087210b4112897d15ca2b845768add0b16011c1338aef0ba608f454d42258002278421c843b18ca08942e98a6504a208ec4ba42258002278421c83268007000463280030ba2122c2c4400380060c7c11285d700020c9e75d870e86430e0c732914e80070c7c00180010b5a14642938ecf064d0c7e830800084cf187c7aa877f0c790896001800113c210f45324003800600041b090608007000c00085ad044a099c4c28d6f06d5099e11280030002099c6c38ac304962b72133c605044b000c18f80010b5a15fc58b8ae71ade2d246a68b2e800714141f3848b0d0e000434285ad044a0c7c0008c650642099c0018acd159604642e189b1159e273c87c9059140206bc56340038002319419082670796170c00143cb863e08d45568aaf1562046412589ad1536273c82c89fd035e2aa2133c3e70916099c4c743218bae000438783211b450c7e245800118ca16b42958521079614142ff831f131e) (ReplayFast.packedGroup 6 0xdd416a8b9e879f233c00b892505b20dd40368937050312445cf41e7935e1ffc04bc06d126e1244478853d002e24941cb89d10ac24894163875901920a043d189390d2a18241e9406d802e249429990f50ffe11a449c81e7108e01b42a392791252025c1c78e45013202cc05d83bb11e20f3c45889751266027449783df07a2140467743cf874e265a0f3d0f50ffe005c49281e7071e0f3a0f3c1e7125e11a449c90f50ffe005c4929113120e0e6431d82db0fa911a629990e8879f2a3c46741f5a1b224ba0f6c17d03d907be80e848302fa1824794417f8a9215b2065d213116101b62b5854b0a8a25f200bc06d03de165c458817f12720e7c06587ff12da005c4ca892f068a0f3c245848d1252020c4d081c724aa05440be890721b21e5472687a303ea44040648609090604940328aa0879f005c06587ff02fe24e44ca892f0b2e22c44b683cf21f639fc483851521b21e543cf87a30e3225dc2ad81db0c9a13c44948f3912650f3e00b80cb0ffe165c458896d132a24bc05080b9119e3b6c2fd90a10f3a13c427e873f126624a42348083079e125c7c0417f8d4a01b2065c06d02fe01b406581ef8d4e24da065c5971162150c49685971162150c1cf806d0eb21d7c72687a30daa45840f8898512ee4404064817d119e193430480a903de3e1449991af1251005e423806d0b2e22c400b85150a2614cc29a8937125e14f427f855f0eb21d6c72687a30f2e3b6c86c88cf120e1a941a089391cda0e7c4c287871d924584478912f10861ffc326860902fa24cc17184ef1d1a229a00bc84700da429449b80cb0ffe26bc46786a512720e0476d85fb0f3e005c38c84ff0a1624ba0bfc6a51271032e85289370922165c4588847214a24dc29e8e7f014215843ac875f1c9a1e8c36a806d0b2e22c43528939130a450c467406d80da032c1a288468197032c86089368197165c45883890a7a1af42b087591c9a032c3ff909111e205fc1cd893303e6268c3c28939074a0b0a4d1c2a320363312065c597116214f435e85610eb239340798b4111e206b449c839f1086032c49946bd8d7a12443ff46bd8916165c458853d0712123449489a31c9a1d642af84ff125e26a490c890720f21af446749a38b2e22c41c4909111e20e6c29e81f3108607c40648933133f05f48d54715a1ca1d6a036c59711620e241e3808f074a0e8449c88f10e2a0b8c3ff806d120e29fc67486ef06761e5c3d2c84721b20da60f3892e80db165c4588389078e0e84478808f0e2a0b8c3ff80cf074a24e4163835b06d2028413c832902be211c0368a7e86d326a44979077126e12441b44715919e180c2fd8d2a8d7b081446786030bf635c22cbc7150b2e24dc3d2875b0f2e1af4423899f125e0e8c86c89070682278416385551ca6453406480e716122fd424880a11439165e1c4853320ea165c1dd499f87460e244cf47a587460e243d2892f133f15544bdce53229a25ea3d2c6bd108e13fc3c587ff0922158a35ec38903ce260c49789330d7a13c429c8eee8e2b1e2c3ff46bd8f2e0e240f3892f074643644838e5b21f6144c72981fd1db6025446781691d551ade255819109d1191627c895c8b2f165c01989a28c4b0de486783b68bef0e5449c85d3957623c2233c3f1243511961a181c2889711bc272442b8d6e183a1eac42b058e0de41cc853b057e438c113848b092e174c2b089290eb21d7c3b28e4d0f461cf43918e3d12ee0ed40be824b049a2abc1ea442b858e0de41cc853b057e019c03184830916125c2b089290eb21d7c3b28e4d0f461cf43918e3d12ee0ed4326824b049a3e7c1eac93309b2137421543d391e23b441b0c2db12490a0630d8a8683df12442a085610eb61e5c3ac87a31c9a1a9449c8985019905fe2a089bb030213e449282810aba0e6c1cf87590eb623c449c8e4d0f2e186c0f780c91da2033676d88ce819714ec3ff84910ac21d6c38a87590f4639342ac8361116207341cf81f122c244044bb80cb019a26140be817f0192182432685b9119e3e7c8dc80a907e2112c494870b08ca119c1ea83d30c4a17dc87043618a7612442b0875b0f2e1b941d1855122e22214388914d01ce0d84574892f21b23b6c4838169119d142e29d855f0ac213e42818491126624a43ff912b0f1622c2216c377133e18120b5c6e50f2e473204ec53501390266169893907320de404c89370a76257a04cc939156222c41c785331c8a0eec05080bb01663f0c24a89290916265c1d1892505a60264423816182a22dda04cc06f249a1af40874097919e03cc29991111db623c43ca87a103fe1e8c39188b122021824534892520ee0e241d08a95012e02645498d36813b0ebc251809d108e058461f89d70cca19cc3228e8f116205ac354850b0f4a416c79a416b8946153c351816b09d224dc3ca817d0213393471e409d813a04244838339094610b449c854f0d46197c0b5893709d21e543d0817d1c9a1c8c71e8a3911620e54521861b11e110b62518379075e1a3c1cc86a9076a151438d871d12fe1e5c4588fc3085a18cc7ef442d839e15142518a510a5e112c2458379076a1c743cb8715098a0f3c76d8465119e0284722416b8946153c32f84e51fbe18cc72884c50cfa05ac23d409d8212241c19c81a10946073c339866d1ca2131421689390d06153c29784e909ca019474a8e9b013a))) (q (q (ReplayFast.packedGroup 6 0x644f28cad046a335c81991d71a3a1b7420880451df21d0a157cd1d14de32b453e8d051eb2330c01e8c4b14d22dcc00c81af082229c466b903323ae3f94022c04514e608e403a8ce701e60abc5234a7d807a11ea538ca6f195a29a45b98f59046a330a534cf59198600f421e8a690116295466b83430466339a537c9e5198629bc7b68cd714e209048088b7294e33db466b843d04822dca537c0e5249527961158cd713ca29a602a8115200d27961178b72929b00c402d843101111dce1288b728edf339c1238cad0d5e34a42c6843b129a344c2308bf08b1b34742eb83ff19ee163468284410b6a04843a28cc31fa634b43b98ce7048e32b43578d2913ca1dbc3b68e891dd61c947c78c4b09da31ea3b9cfd31a5a16d43b9802d18961c943938eeb1ed6379460a4773a01a40540d081bd18f6405c25a8c4a8e8b16d4118823b195a339c01786af1d9e40546948d3118f612cc80b81a51896118c18e8bf104f2404a2c6c3ff086a344c2c68cc3046232b4357860f88ba34a22c6c05b0b1a3f4c7468d2d052a16c422f85db17e21dbc3b687451d121dcc392860f189617940de8d2919ce04641238cac8dbb0174030832683f307ec0fc85130db9066e0058007033529960178fa094c30e6419e8f62930b26144e94a5d86ee1c6c38e8e4d0dca38f40d28e5e93e3147c4f84275800209d24cdc385133527ee29e89fa8acf14c42b344ed805a13b235bc5510d6d16662988ab4853b102c14e40298b3200a2012c3090049221600b888494ab16848ea4a5186f6471a18bc163062d29364f68a7c949300048a9426f870209ba523c00114dd2916000904c8ea7166c3a94a3b8002291a50ec3432151284e251846693f30e5c52e42c3874a1a9416149f59f3a26344dc49c5938a157a2c4c0a70b110a7e8b0829f220103e61bb83970a7a27741db80f915e527c6292847509c9275e1cc925c93770dec35d43d787e20f5a4d7cee5031a450423884ea93470a8c6874997837613a24c5c3c119892616372875b0c891e76319879c92fb038c252c4990f210d2e32f8a3a861b12941a5830c92eb46541da496d86ee46348c44963a2c246a4880492d97a6325c0d18c5e8f4b14f41da92690e361c840508e4d0e3207cc2b080c90916049a2b3c5450acd1e760a1927c8f0f13fc2af42998f461c4c14c86948e9f14f45a0473f8936181a382c43b09951b667f78d3c8d7b125479145f789363c8a131cbab04c632f41178ca88b2f11b47ba456d8ae20cca2adc531094627e472844a5894a4362285c547092a159a252c7a10e4628e2234c43109c9112e2a791f887ab03d45ba43d396a606ac5b643cf80ba01947d5438d9d0e289a1bac10d06d31b642b0434d801a001c05f4307a24607c216ac9b91d5e3e720fac0a724d1032e846864a813b0e541659214812f0e5c1698afd168101b635185490cbe284c874856f0a2a112a00bc2d511e2025c00b8925059e01b4483837301960cdc4238ef10e3a3de43cb81f480db0b544788017124a0b3c04b806d126e43ec252809d108e24bc458833d09fe14f41dc8ed30abd02760368937013a1ffc04b90fb108e129449784ff002e249416a88f1072a484c07189390d523b245d380cd853e305a065c017124a0b544788395013a1ffc036893714721c8438c80cd125e13fc2af89630a7a032c49c40cd819a025c7ae40cd802e249416a88f1072a28e438e8797071e033216ac307071a241c1c788cf002e24940ff88b1072e025c1a682d5066e211c36b8f79125d0c1e00b892503fe22c4183890706e60cdc8ab871d0f2e1e941a6c06d126e02743ff81ff116214f400b8925072e0c1c483833706e6455c38d8e4d03e205f4390871901ca2ae42b0893309160d34281901d07e224a21a6c06d126e07fc458853d0abd0c1e0368937013a1ffc0ff88b10a7a005c492839701ca025c87d84a5108e24bc19e84ff0abe1d9439183b905aa233c86b893907a63b2204ec017124a0b6c00b892500da24dc18388b1069a1244467809d073217da04ec06d126e005c4928379076e3b6476b8721126614ec38c89390ac60eac04e913f108d02760368937002e249427f892f013a0b0a183c017124a01b449b8379050108660c084f9225d079e0718fc881330e9c07081f8812f025c458898b002e249404c82d305961ffc05c88ce8133005c4928395014202643ff80b9119e17ec3824099802e24941ca8097116202840368937092202643bc80c902161b5438f874e813301b449b8491002e24941ca8939013214ec92988ce812f02840368937002e249429e809703ce1ffc16980cf1dbe2d020f3c097002e249405c88cf05960e5c0efc5fb0c49025e03689370a7a005c47881df0a6a24bc04b87ff0172233c30185fb1db634ac3cf86a90e3244642af84f11265025e00b892506f201b449b8491012e2e7c16c88ce83bf079c1c68907071e233c0ef8017124a0e5c30185fb188e27c418383031a4e086465541e791e2079c1e787ff015e233c1dd836912721c5403689370a7a157c2b0848b091a24a430d80e508d2120a1b4c06d126e02bc1dd853d06ea122c246892901ca0f542af846903de24cc27c84f106d2211a234c06d126e0fc41fa89331d2a13c449743d581ca01b449b853d002e24941cb87590eca1e8c391869523420f4e30483d486eb01b449b8017124a) (ReplayFast.packedGroup 6 0x3a1c661402788ba344a011c01919ee008c656801b1a4608dc66b86af1a52009c022c46317e1009e0118cad0036348c11b8cd7003233dc013811b1a0a1d1468e40278036348c918811b046e335a011c01b0462348a00dc01b1986008c65680ff1435008e68e802716e6017c682906f008e006c661801919ee0114625905920ca01a469884d109d61654259874300ae04dc276873321aa3a240114045808a011c00c8cf701f6339c69885951cf6134407e40fb804e2dcc02f8d05008e006c661801919ee3b3c07d402380462fc207ec02716e6006c661805f1a0a011c00c8cf700d2312c02280fb9bb634c2034cce70036330c0138b7300be34142e08047003233dc8328d310966378c1f68c7a80bf16842e39154808f009c5b9801919ee34742018d05082a344c2968bf107fe171c4d384631a51009e18a8069003740d45b98027195a017c0138cad064640d45b9801b18963ee4154867518f61cac68e8d3102621b6c0a74027804e40d45b9804719ae03ec8e48c14808f009c81a8b731eda21b460a80f517e1009e07e8323206a2dcc00c8cf70036312c01385c9008e3db460a8041020e1b0c3628e891d020aa46738245195a3afc1ff84331a3a341425a88e3207e31ec8208d2c820f00640838cf680bf09146734047864640d45b9801919ee006c6258027008e3054020805f0e5e1b1c083c075083a347202fccd7206a2dcc154824b19cd011e07e8323206a2dcc00c8cf70036312c01384711a0a101c02380750d863a244db805e81fb40d45b98d1301fa059c67382af003233dc81a8b731a2603f40b38ce7048a32b4436845f17e103f66898b73020e03f47b68cd682cf40d45b98fb918f6010c00c8cf708320c8c00d8c4b004e01d43618e89136e059a191d03516e6006c62581a31f7231ea18ac0ff19cd0aa600c8cf70cea34744de8d3082cf19d4698401b803603fe33b8d3480bf34c4022c6711a69006e2e48223206a2dcc6738a7314ea09141258cad19ae00e481991d705520c54730401980362dcc00c89891a45006600d8b73008a10ec02f801901fe32b41218cd702ce1e3c661416781fe399a00cc0ff195a006c5b980450486335c00c803b00aa045404281bd0edd03fe00c80ff20ca34c207fc04507fe017c68285b51a3a03fc63d8f8f0e721dc47f540ff8b5a006c5b9804507fe017c68285b5003200ec5398a75026e015c0db8eb1012203fc6618085042a085c19180f31e1a0c541b78359149e305414a89cc81ff006411d80ff19cd017e00d8b730a4610c40228d22803700640b38d23003632b482c8ce700be31ec7dc80698472330a02fc01902ce348c68e801b195a416467381b300d605f40e3823919863d6402f8069055f092c66b401b88f6059c6918d1d00363ee463d81a90482335c7b682af0ea1059e0b38019008a347411e8cc31d0e34142da83ff0b5a0f346e2906100c6339c2578de318f50f361e6824f19ad0f3600c803b14e609441248ce7148a32b20b3c2491959011600c804519ce03fc656824904622dcc1e58cc281ff16b46e24045803200ec128824704762dcc6568cc314ca16b482e8167042d006600c8d2301fe2dcc0228d051d0e08f4661429d84922dca022c0ff16e60064691804504a2339a022c0191a4616d46258d1d01fe2dcc213804519ae29cc1248cad007a0f3469884b7203208f463d8cc300c6291207fcd1d01fe32b41f78d050032348c2da858b0b1e091c6738f4b0032348c2da8031008a335c7c78c7b1f5e405421d81151a260a7460a43ef81fe32b400c8d23008a335c018843107de176c1238ce68bb7016c0448115011608c46618fd31f661d8c7fd89968b1700c40228cd70032348c1ff840f0842341468983ef80b6216a07fc04519ae1abc69485ad143e2fc423086dc808b006469189bf195a03fc3158d050b6a01142688d1d081e0fa439c87711fd634c4767824d19cd01164df8cad20c2006469180ff008a10ec689862b1a0a347420785b5133230544df8cad0b5a00f44e58ecf1a62162c2ed876d1dd60fbc63d901503761d5c3dd4045937e01124e5cebb042d18ae07f89bf0c5632b207fc0ff16e526fe00c82431a45266600c8d231332090c65649998032348c07f8b73137e016474382271a0a173c0268d2d1d5e0ffc7c98f7b0e6a2fc43bb8119133234a24dfc0191a461eee11b8cc28dbb344c21d8eae81ff00641278d2280331b7466b80191a0a148c5b98a7d01fd006636e8cd70032344c21c89891d5e2dcc07fc241195901167578cac8033011460a804d0dba335c2cf8c4b01fe1eec3a083e707fe10f45b98d1d003208d40d78cc300ea1b0477583eb1f720c9a3ddc04509163fda36ec6dd13122dca36ecd1d008a312c00c81af0dba1d4660a859f0ea2411c21c8741137e2fc46968d050822410a3a8cc1500d6344c07e84230ea226fc6824751808201d43608eeb1e1640fc6618f531a591b766258d1d035e00640228c15008201ac36e8c7b00ca018c6828cc308221d4407e8f568ea3167c82384390e822fc48218d2c8dbb312c68e81af00320114035817d038234740348cad055e11ee1178cc2855f3054020806b0b92019c4e58d05064e03f4208875080d3001c0358d1d182a21b45f880f508f601a427583270b921eec4e58124808b312c157800700ba0154030805f18f62dcc6828cc30346)) (q (ReplayFast.packedGroup 6 0x256427e8950939b12444e649e58a7a3b2c3b7856091cf13442488a231d961dbe3ac875b0f2e1e8c4bb8fdf0ede47fa417c3990a7612441bc89e48c730d1c6744107905e18e408388e68c730e6429d84ff0f0e1b24764875b0b721e5c31c482f820e20ba4e5c37913ad18e61bc86890d1618e431a84878bea121a419c9cb06e60e642488a2313ae1d941698723147220ca4f2c2db1dad27364b28560939743647418a2283b712340ed49bf8312004a4dec4fd22c51ace337844485033a2c0c991451e1a0a02357c6af0d6526ee89f835b228206340738b7702c2443a4ccc53d0d7e1d3a007c00f000e05da4cbc60917c909fe5f9827f19b10f361bb83cc931f02ec009497ba2e23a145114119850604624a4c0310391244e33d8aa50d01031e1c780c691c70d147364663816614543318b768deb0b7437a48bf8dca3922448cc1f184e224411c843f169522ee77d91289123309c60f823b186509de138827706dd21ee1d18f9102ba02ec5fa486d85b6150c1cb83790c4a1f541db85f90bea1c6c3d190dd22021da62dc861f0ed1216e2f285b90c3e17e43b44851873224d241dc399072e22fa11ac23513d11dbe2dc85e50b22187c243468d8ede29fa137c63b0d19095e166825704dd206672189c68f7706a463e428188a645d208cc6651485041e1bc82d3023104161bc810681f30de416d828081ef2af407c80f7020a48923cec4910e2b1c542b0479b8d4a423a3c7ce710eb51dce1d286a521e51dbe377876d87061b9435d409b8d4a026a3abd1030442018c7ec469f8712427a34ec6a5215d19662a9869d0cb21a7a3a8c3431d211d36167924c8e8b1a8c0d6474385963b7239dc7a901921bcc8b0473185ba0d04398472f8dc61d643ca89c720521582395c59f0505196e330865b0b091c9e25192008a470e5429146dd8a7e47d236dd133140d1b661f780471e76486a363c60f09c912f677a84bc8d8b02540e08f670056004a361c15f206e43ec550818f00ee07022c7c6930d2a1934304858e8d6705a474546af895606440ab8fd683f307e406ac0db01a91aae1d18f908d370e241d1897a8c57016c7e2409b9336026a307c77908fa48da2f7c7970dca259c3ce8fbc8bb713644bb45d5855614ba2e0c3ab1f2116c61ef83dd000e49622d6c3f11e7219ac22345958a2a486a2c7c3f11eee42ca2c6c33d12d9162e29985688a5b197c79c452385a63df2286c083038913061f881ee895b154485b447b8e9a1b6214fce4d0f460a7a22fca231d0a26ea023c0c10a6a073c1f8804687df03042a68535039e128c2728f39008f0fec1558f1d08a2114c02343ed89fe43643cd879f0a1a1c643c3424380c23ada11ac2350485014e02984031eaa3d3c26043d58a7614f445d43cd960a07721e5c96f09fe263a12fc25f013d0d661ac8ba5045e353a1acc22d04722dea191c03923ad0c661c781e8862b096416242af8d4628aa154c0530e763c2a14ec29d055220640a68850855305140a48890853b21ec41d8147122509d62f391b6849f17140399020849b04448a4421584ea08520f2c1e303ca0d4428981fc8497447c1258d9f045e2f52125c24904622e3a121c9fd17d108d64f489fd0bdd088e33583d6842732bc108cd25046233120b6cd9d1ad208bc5e94167995e08c4692414f968e09b45ec411d9412400c6a2823d1ad9046624889d6820f14f404b40ff82fa05b2023c63f008d03f660b83d517e503ee2518e8709cd0306251854d07f23282034c1bb00b32a2433b8cd916ea08d466240478a6a3a5472840459d0e302a01ad0c71f361a6a013c20d1555008e09880490d55006e02480930d65006600c8cf70036348c011841b1a39008e0138d29006a008c5b94035808a330c00d8d2314e629d412782510492335c67380691959008e011801b1a46006401a8cad0486163466b4035804e34a40228cc300b2008c01a8d2d0036348c53986af0232169c017923b19ae2fc410b8227049a17546738d0514923dec52782b51829011600d8d23047a08c411b8b73195a1abc66b40358036348c01a8cd7008a330c11e823116e61abc6564045806a335c00d8d2314e629d406080691fa60a7465640358036348c127823716e63e9c66140278036348c00c8cf7006a335c1278237048609345b98cc3195a339c0228ecf1a620164011801919ee3e9c69680471a0a10d401340478036348c2d8801919ee011c689811d1a3a06840dd84b3202e31ea023c01908ba33da01ac0230032006c6918035198608f402340358046006400d8d23006a32b412480478b1a2dca01ac0230182006467b8a73008e291401a80448183006c6918ce70ede1dca023c01b1a46006467b8a7314ea001c02c8b7304a2339c02382790089011e8248211042a0c442bc82a50445008e00c8cf70036348c5398a7500462dcc1278251047a092466b8ce7198632b40238d1300d234a42318bf1006a09e408f80c1148901a62d3827b153a084c00383192095011e00c8cf708be2fc4307801b1a46092408c8cac804734740118cc30036348c0348cad048e339c1e58c4b0486335c7e98d2d008e34142da801919ee1c943938eeb1f1e3dac63d8a91182901a602380231986006c6918019005e01a466b824d19ce34747678faf07960c9c265831f09d62522034cc4f003233dc256812117e2117c68940478046) (ReplayFast.packedGroup 6 0x215c5268cfb194a34442b18ced003232e425980528b7b1b949278e3f0142050c32f8a430ef227048b282830b2e11cc3a88e91011a3fb454545bb85a621d22d5c4910b561cec43345ab913e1d9439187591c9a197c88c8a0302fa38f451a88608b2f0fc432f87790756446450186b7227e1f222bac8670e9e21d22b9d09b0b1d14be16989f289c324fc48891c5111d121e2c085790cc2192c33c40c382ea030c626447789222662082c10501ee148c456410590ee0414434423d847a20321f5c0311f6d013e02784a3095e005c268847704420ffc1f88467090e347c68383e90e6e3a0428481a11e7a13847978c4c87d30fac78583e9009a33142dd8c171ffe34ba270c7371d0214240d88638890f128c23383f107fe030425784d1134a06440c98d1f03fe341c1148cc51e161cdc74085090c7206c40d98c4d23862dd2110c559044111de02784a30ab211dc29686a888ef15642a6804f08ee05f423a8857093a1aa488c8487020e1f6a243c7b906ff1f3c1bf447788961aa223ac4a30d5210a632f86c685531f1c8e287f0847b1f348f687f68443215c8c5404f809e005c3fa880b23da1f2a083c53d0ac21d6408487f8819f033c08384051359041e67f841f16d1033e6758cf108262d9a034c1d323450146018803b0381013e034804f07e2041c00b826509a2033c2338a0309560ffc0d08d1f1a0e31f402883eb0e661cdc7408509044234cc33481c7038602040bc422186a612cc6268cf9007605e2067c04f0a9a01a408380170ab229dc53c80cf09c22c4c0c483f10a9a47f422884530cb628ac422873d07b61112067c107009e01a40c683f11a0e347c0c781890a9a47f41ff81a109a23ce400c85bd07d21cdc74085090922341c00c85bd02fa0ffc68a80cf04422f9459a8081047a177c21c864b12d206e433d423d8cf2481c2224221a34a18642ef82270cfe349466281bb047a2dd2067c22105da331466c87cf247a033c15440698922013c2ac8069140604be32f86a880d3156421485590d521564083804f07e215348fe8017031a04bc0c786830a5a197c28a852904420bb403484750d42165c1a8835d2472352c85d8ee288eb184c1418a2b0cfa16ac7744069831e0884034412f825e10a688c86a8825f06340c783f10a9a3cac35483f1031e15348fe852d0c26185c2928a2b04521cac6858cb9037608ec66f404f8ab2127442b8d150ab2041c00b86a90ab2127442b84d10d1e197c88c8019025e31c4275804f1d1a32e2027c04f0b7e15d43c686ff043a0b441bfc2ed199904be2ac85371362127442b8d0905560dfc27e88ff085204bc54e8cfa8853296c2a684df1d1a14bc23b8cb908ea268c608437f82fa156429b82ab0a9a0dfc7bb84810192352c91e8beb014e21921bfca5b0a9a137c746852f08ee32e423a8c111a1e0a8c4764107802e15640ba898f020e2a8a1a9ce890dee26dc0128cf920c232ba14ec82109fe22e20c1c34d00ba015c5f68c1301ea2db2083c0170ab20a741f8898f0d52341c0ba8c4d1a3e0ffc268810718fa04c40d2805107d61cdc1a981830a7a121c4738428820f005c2ac8537053a0fc44c786a914ee29e468f854d23fa03f40838f3d032a12ac272852f08a228ac1a38fbb010a41aa083c0170ab214dc14e83f1131e1aa46838a7714f205d462683ff0a9a13440ff81070ae634d47ca84e1198a14bc785845108a61ccc32d91451d12161c1ed837f19f115ce2de83e90e661cdc744870d0ae6194207ec34d00ba015c07e410789a207fc0838aa9927a13fc42645738ae6187c1bf8d33240e33e2551c0c30d5231324c7c29d07e215642a6865f2232280c79c8f7723fa04fc3e4877923720654309806300ae28ac4c787f3a0c2098a3e4c76b14863a2c239861305060f6c51584408f7348f406788f08187030c3e487b9028a1fca14ec01705392a7e6048b4d01ea2f8214ec55902ea215c24e8c43053a34242ac850325252a76760840319d92a5639e84669523111c2218a8f8b3e0f92395c3f121663e04395844694e315645384a878ab21edc538c49d10ae3422522c53d24451fee8fe8a4505f229c2140c28122691f5e16988aa8f5f1f5c28187ae8fa31e5c3e847d98ffa13f43fd47d18fb243643e84a7f873214ec1bc855923660c1c37783350f2e3f7c3198a7d8d5219ea3d5c7bf09fe20321dac7ab0e460e641bc83b5067a1ef253ac515207129ce251921a87db1efc40687f702921efc40683ed0fed283e1b18a0e94e33b845154a6fa3ae29a63878444949327ac52648eb9d8e29ea419c61d000620ca05dc399073a23aa059c0b30175291e74584ab08ee486a522ceb5147300b42224a2b8bba177c2c24a1f87f219842754a1b86722422504c14907d927f633584ea939b149485940bb817645124dfc517013d263e7bb844523e120ce12e8290820f20cc0834631895218c2485cbe5243520fe251804724351cf60c789be8e77153429d85591d9648942b087590c1203244bf852523711b66059898e8d17063c273805b038118de2a6921b1e7613922c8c4c10e76163a243c83f139a216218cc4a30db105de1c7851509560c641dd80bb02ed10a651187590f46440430489770b72193472691b302fa4584064875f0e7a1d6c3cb84d1090e243441c8f9f07e20f9c48583d10851121e1be86890d16164431b848693d3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11cc2a682bd194214a408344ad804201c42ac84a9070e0b741d084ad05820e341a2854d10ae47f428482b7153242742928ca08a130b745138a0d170616848d2438d88fa0e3225cc5810bc112b612c9183011200bc82242c1893a1b3c1d082dd04b20b04743818f203912a6010807107420b743988259070e023425483c30cda07fc2568059056e3a1c8bc44ad88e21534097852909c912a676886cf0b9e39b41bfc66d1f823d12038c0210ab20dfc0388983068a420c42b849d2036337c5b582391971112e1e183a30ed501c6225807088eb414c275444b8896023433b901b1511112e01083c100e110a6835866b0ed613aa1eac4ff129501c60468559093a215c5388b6b19be06cc038437f8ab212741ea837f00420d1480d885719be32e41198ccc87ab0dfc80d8021068a0f521ffc9b51a3612e467743e99a2e08ec65d43d58ab2127442b8cb919be08e411d822d16d6342c652898904f609e411a43b59e4a1d021bfc08d0ab2127432188570ab212740468021078246ec5b58cdf04f20914652435383a63a9a18bd08105190ae62f48a0684ff021c54542418c862a341a69098841718a43bd41eb86b22e2a09cc3f10a9a04e20bbce9b1d3a3944770863e82b3090414782750bf904e61eb827f09063ec4330828281670fc42a680b30ed6486c85b817681670fc42a681cf070e0e8c07381fd0d362ba405981910ff62fd2007c54d23260fc48fe82dd039e0b0c1c3800f094614d406081591cfe0a0c17c8138801f0fc42a681cf02ee003c90d8ca11e7209cc09e836f1dc214ac30e91b8827346e4295827c801f15341f891fd039e082c0f5800f02723a6c770921b143e18745f2420b87e2153428a91171942082c79c4283a28e1872130c67b0cfe1674130406980d223ba140c06912623ca4454427f8a2a0fc4233876b1f5509862a6867f09ca3ce41fc85e084830a3c2d38288841720cc79291c10c3905ee0bd901b0442064c251817683270fc42a684e71e723cf4337901514de04720bdc1cf00420e1c2a883a313061a6c0fe8221016606445fa828107e21fea097c1070a9a3ce404882ab06dd041e293862f06dd04161c383c306ba1c3c14540e9895218bc7708584817f00041c3827120d1024631784e509d20fec74e406987aa15843ac8e4d0e9e22e2029c42708362ec2027c3830f4e05ec3d4404d8f0e3a144b74029888200c42234021924a0414097911d009e459453c8a7704b20a5400b805307160bec268855904420ffc1f8854d03fe341c1f487330e6a1ce437b86cb0ee2008402680910052128c85b8f391f1605f43268517020e122c8598fab079e03a415c88c280530964048854d14f20e2c17d85370052083c2fe85e900d209d2014c265195e0a240148a6319f1024666c820d230232bc1208b74809b0e2c145828f1646083405f8c170122013406940219a0e0994163819304f609fc65780211de600a41058d2519f2161c5158439234a38e20c9c3ff1a5609845158d250b6a3fa2034c069166904be7f39119020b013c0c98343020a0884674828305da3e6c097428399d219fc1fb8ebd05da04be662823319b104162ac812f0209041e3f581070fb90416027819300a60a0c16a81048507013c0c9834316560fdc8b28053002e15642a683f114063ce4176817d031a1aa41a18317050617cc3508f2b0726122c08387cf0c490c5e1c583171dc63c4c5f2820f050504161a18559093a215c08241938852064c25784a31a3e134411083ff07e23ce42338d071f2a0fa466287371d020dfc28441938852347c02981930c9a197c1a9419380a610a468f87b703262e3450183b502fa29fc3d544298852197c7f344298852128c0c980530ab21aa4225817d1e72215c53887af0a7a1afc71e442980a62a1c2ac86a9076b3ce42558a0307e23ddc0c9804f22ca15643b581952372015c031861305da07de5158a888327064c0fb8d1f0cbe193402984d104420ffc1f88d0707d21cdc7408353095e12b42848f95198a0dfe1bf833d0af90dfe69282370ea90d4e3d583b50efd07de2ac812f0327005c029804f06a60dfc68f8f39094627043d5853b24e215440e8916507160fc45018f7703260de41da858f0d2a122c304880b13ae49dc2b0848909fe0b1c515875b03ee039c3d68ee1004e47da1bfc353009e45942ac85970d510d4e02982210aa2156423a8a86820b202c92189bd1011014e2ac801706a6014c88c86a9044204141bb80f70d761b94460875b14450416248889f0b564942029c353002e014c082849108520ddc07b87d713ad014e2ac801706a6014c25184910b7a03dc296849d06fd16f624885bb13a2219a1a9c1ff00a6005c1a984290b7e005c02780530ab20d4c354842906ee49c432484a30b7a3a841db822102861c7423384cb0dca06440c983d9249e3c340098e8b212910a624885bb1396227a1a9c5510946197c27283f10851014e30b8053110a03dc1bb835322322b0431cc3991165185e029888501ee0ddc30b852f1155185e442835386a61c72029c1ff110a014c2dfc75b06a71b947b4405380a649c444283770b7a0d4c1db45bd85a6288c4814353910a1c743728e3f0f2e014c13284d10ab21aa411083ff07e2341c1f4873306a63f7a029c885009e014c2de875a80a72b8c32f8a430ef2013c8b282830b2e11f4239820f0c8e) (ReplayFast.packedGroup 6 0xa2e2cd91d084eb32e49058cde84cf096c04f4261806200b4263424180ae016c85b42298c6e265c7944191a2be0a3a097c3f11f5504062a6848309023ddc22885cb0d3103f633284c881e33cf41a6810080d315340fe81911d1500f6010803d211e01a2077c81d09fe2252043c47b1a9235e41188dc280d300f40108069010e023a048cdab1b8608ec6bc4087810e00841a28341007a0e1c03480170a9a02441e4835d01de0fc407e815901e20d3485b8f3d020347cc0ca40fd9a9648e486140f18a9a008400b803d06820d14043838700d20f2407783f123fa0d7480d8159069a45240978a2b23b209d414540ef8ab21272043c021068a01a401e801705860e1c04883c906be021c09c92391e1e40145454091804200f41c38ff100d301a425180ef007a03c404882610206119c33380730cb6114480d82c7002e15f4080843f087228542658323026e26e407e819482030084161801709520fc42a6803d0902032491c8f0f02020e320f5c229048207ac133822d170e12cc5c8426796fe12cc5bc4241848a08e46a18d3d096634ea114c49304520d6411783c4845336146bf84b31af9040e3308aa6820308e46cc810317ed01a6010803d01e203bc04882290bba406c2ef854d07e247f42c2801705860e1c0348021058603c425480ef0452177c2a683f123fa17742c28451058e01ac21f848101920e32034c4a908a2097450a810104f641842458ab700d2158423987590eb6224472686e5065a15d407a8bb90afe2f4a114c0f101de024401e85591226167433385e104c20fe42e18525093a4272048c54d00420d041de83450cea19bc0488631045103a62ef85dd1e7214a40744229804200f41c38a771dc228ac1104167a30a059c11d905082cf32a41168cbc820f00c493140ef807a03bc80d8ce91a4a08ec66240ef81e2008401e8341068a406c07781070946064a083c021203603bc1f88345077a0d04078801705860e1c09791bf10aa119c294810704e23bf4133412f87e21fcc2224101a1663e0400183e520c200dc14840f180420e8c01e8387078e00840778551074607f438880f10946040427690150062132c3348f38820315440fe819109460fc47458f3907b21aca078c021203603bc2a883a303fa06448a683411306074401e838701e248341f891fd05f23b845158167131503c6010834101de15441d181fd03221c4401e83870aa207441f88e8b23fa0be47708a2b090e11141ed858481df00f411040878ab2127442b8241199a021c6a58b9480e30df443e403d804201c401e80ef07421cc412c83871cda19b41a28f390a5204ba077c03d01de114a01ec0710042005c161838702020324078803d0a9a0fc4114806b00aa3b8c2f984a900063cac245856106ea1d641688e4d0a124584455422980e2040401e83f101e20324010801705860e1c2548d4b03060d1480d8b830cd6177c1fb8f3914060c5c77184a302fa41842f98f810916158491e875b0f2e453c4334183a0360164214403d804201c44c1855101e204041c383f101d647f401e824d241a0a2412e8a2b062e15e41148ee8807b039c1f8898303a20e1c0c1844b2436280c28a85270cd6291c222803d06d1060e1f883870cda19dc79c844515d2128c830836881e30404078806b00420b1c06482c30306260c1f445099182240c44f874f0dda453a256cd0b19be08ec65c43e989520e36248837483070404078805500d600841df83c1058e0324038801705860e1c9068085247200c401681d12036060c111c6710cd6177c2ee832f01d23ce20c1c3f10882461424583e9021a1b4c36a87970ebe158429d81830cca132c197831f10b20cec48c41838cfa18cc7de889e81e300841e0810100e215341f891fd0306260c90181c9203603c428e81d517ce02fa0c1c07107e200841e081010306067680d84288307008403883f10a9a47f41df83c102020e1c0e881fd0322406c745906b0cd628ac79c825d020e083428e410f833a2d345b281b116d904060c180710042005c16183870202260c1a2901b04460e34087422389520fc42a691fd04462e0c2458a2b0ac209743ac875b02b2393437280a1065b271c2ba410180e20fc40c18021002e0b0c1c38101237e114c1338855241a486c501834d17ca19b40019024820300841c380170306406c038845300b22a2428e83c3020219c4335835b069a47645018e9b0659114e3888020871b0b4443a897b12050da601b83db062d088e1f88223088d060e038802105860b1c3888183071a043e040807b00d60fc4254810f243646ac255848b108a3c342b0875f0daa295c87f410f8a9a062439e8f0d08a643fc24080a109160da408744a98a7614f4460438d830600841df83c100e20e1c0e381c9031e406c2a683f123fa41ac28e8a2b00722f9c8ac8ee0850333845b682391975060e0c1901b00421c441e08071002e0b0c1c3854d07e2099c017920d00ae13ac90d90b72356199409d9061091601a418f8ce10cd60fa2133c281069a015c1334281a37e45240ca8267a436287c4198be48307406c0108711078201c400b82c30a9a0fc48fe906b0a3a19c43358a2b04f609c413c84eb1e720f5c55b90ff02fa3cf425584a30276122c21c860900262a7c140826703050b062bc8ff480e300841c3855900e2096439882dd074212a4160838d095a)) (q (ReplayFast.packedGroup 6 0x8461cf83f10a9a39343d181f303e203240be8f5b1f62182434b84ee80b3454476480c900b107a624885510916123449d880501c60fc41418f5b0902172c4f840d1815a2362066c0cd09a207a406889250442084445683990a760de42ff8560844320dc4f2881e842314f42b087650e46088a0fbcfbd0c3e271c8a780ab014617d42fc90e081a3249406882110a7607da108c92501a207a40668211118103460f480cd109a134406888230a7615843b287230e9907a649281e90a7a08842b087650e4620d4111c33d248108860f4892509a20344108c53d03ef15840c2c7650e4604f2068c3970a7a15843ac8e4d03e21d94391875b0f2e489406881cd13a20de43449241052e1c5c31182ff030907a606688ab124a03340f44173872a05ca0f4c821059e07a47698edc83d3158c28184ff116e0d2c45c41939db62332078c4971eb5033606680f1032505ee3ef817b0fdd03c64928395019a003c07889e303a318b431240cd91e2249490980e30ab21aa449c8ecb019a272a0e7c7151db617ec2879084833b1c54413419381e21fa20c1c0ad13a6231a0bdc53b0e2905ce16581de82b30b1c023413d859e285a09cc14712190416141866107ad00864e09213004103c6007802101e2041452540f1801e00840788a4a820b23dc16688d681f7394c1ae89bf0e0d03c64f182d9118900f679285cc8043153401e80f123fa00842ac86a90cbe14b450184ab0f921de45f2819510aa184c03181f681e300842ac849d10ae003c1648ccc807b03c423883f10042003c2ac88570d5200f43078b1904fd03c61f88559093a00841fd83f1001e215c01e864321322a32074c379138900f630191730c5a3702010c2e5001f0084007908f007a003c4718020807b00f4010800f09460304736854d07420b7412c866d06fe0af4272847d0d9d030e27f880a807b008400787310272008400783a105ba096401e83ed0a76030c074855f0ac21edc5c6848b07e2392c0f78637056e2732074c7590eb63a8c3e840c383fe003a023c797008d02fe27284711a1101663048f5a802300bc0168aad2301003e010800f0022406c1a290af198a33a411d8239045a34945ba8caf131209ec13c8cf91a56118c5f940118042003c09c80592036128c4c1803d068a03040088a131e721934335866520d606dc38282830192204c4ea87da80230304010800f068a406c2ac801105aa215c24e810514aa09d202cc54d001e04f41f891fd0042406c09c8983070e0164074866b14563ce41fb80c30bce3b8c05f836881d30fc47749061088202fe24580fa80b31534007813d07e247f401e8021068a04e44c18387077e016433586710bbe17745158f3901d20fdc7bb8b2907ca030c2f380f109160a0c78f823480b31534007813d07e247f401e81390042260c80d834502ce41ac017827104f2418403d844111fa122c05f805917ce03240e190ff0e7904f601e87d914e104e61618020820b156442b849d095903ee01e8021001e260c93087db00b2158406482f881e349843ed85610eb244b440940c387e200840078983007a14945f290b30192122c02cc7db077a0e7c1cd87ee801f00841c3800f0186406c66284a30442284c02c83c719d20e8c11c902f16e9016679c83f10a9a0d043378193042201641d1914d241a32ba061d01b001e00841c38cc501e2030c1e38ce9074608e48498b7481870084007803d068205ec06140f1801e00841618cc514ee1c440788ce9047208ec5ba8d25011a10fc09c40f181e200f401082c3001e0d041f6822100420d0401e82c30e2249840078a770a9a04e40c98d1f091614945c68a830ac103c600783f1044102ce1968ca480d300c41f2405994d20472023d0b9117d003e01083870a9a003c03484a3018202cc023805907e2284c79c866d0786112c1ae83a301e2056202cc08d00b203ea023c00f0042153403480c10166128c0e789a90a6a20fc34d83ef008e3e2c817866d0cd603ec082844480d3003c2a68021058600f41c3806907e2406c400853b027a0f0c119835f07462e3431b8525225a1d642b0848b0272424c0c1413d8cda19dc02c8a0306b23ba2034c03d001e02343db901b00b208ca007c54d00420f041df800f0946030405980fb07e2284c79c866b0cca04f43b5806907b228e4265413d80420f0407d8a130a9a464c817906a81f7023400840b395b203ea008d06b1d7e1472007c03d001e00841e0813d016648e4008909302e6043c3de40b3816604f401083bf078215341c381d101d601a40fe9103033a4834276822302cd0676835851d0cd60834074413d807a003c2a680210586464c93080b307e20404245880b0fb615843ac87a304521f341e587be816700f401083c1011a1edc80d8280801f00841df83870ab2073c05989a90a6a20fc1f78fdb03d204f4019800f055609f2059c021007a0f140598a8707e2424c1e0819c81670f14010803d0d5e02cc54343c5804200f40e7854d0586464c9308a8707e204e424587db0ac20be63ac87a3100208a6114817d05f10ef652287da871b1a1c8d3428387e23fe4141436987e20402141c3f10a9a3d6c0978fb1050508c665d8231194d0cb66ca832c86b3015c906432d9aee08c46df432398422e7407a8bf8846732ec667823319c10c5e51d828885f313ac485864d0c121a42148c1a71921) (ReplayFast.packedGroup 6 0x1f82026c071009a2082054c0c10c7d01e603c812a80e30134038830701ad01c60268071017e030c0548070817f008424680f110a502a686b802080e314f402680bf0152003c18385610eca1c8c038884f0f7e27e44164071801e134403840a9809a217c02680a9017e03743b28723073e20ac4e7884c81bb013405487591c9a458406480210f46440430482df01fe0afa05fc04d017e0c1c02680bf01af003c061c53d0ac21d6c3cb83ec817f217c054875900421d6c3cb83a105c23a8c12c83ec815314f401085610916123442980e5098101c61cf853d0ac21e143b7819c80b317ec451404d809a4464010404d809a016403884910fb501c602c804d001e01c445280a90fb901c6026800f00e1016602680bf091612444098857073e44ac0618058817f013429e8561001e0f2a038c53b0e2a228202ec0d701ba004a026c017009a0084108805d116a0cb488c83db0abe1584281848b11820c9445b839900e1017629e805d072e0f2c2af85610a0604242459119017d017629e82210abe140c88c805c844322343ad86e5015a235a108c8b1009a008488c853d0446157c2b08503091601741cb8211017f02fc44f42118a0614f411086e312720844494405d80ba24ea084c377044229748ab86e303560422111c2df0eb21d6c3b2872304460964493887f053b3a8c1a88e70844338fc1bb8a5d0362455a078c61b01e10346068888e81e3039407840ff9d0e03fa0bbc75b0dca0f1a026c021009a2212031cedb10dd013692382211146088416183db070e0b84738875b04420e84026855f0ac222e4281848b094622dc07283f10182119c367812f1ff2018c0bb4221a48e0884467426587061cba110c2c323a624e20e7c75b0dca05ee4e98908802b028400a40ef82fa49ea038c2210dc500860108071091612440778265039e215c3de862d0fda180c18b854d248e1e543e58e4d02f61f6c34d880b09fe34620e7c0ef00e21234010829d11f60fc476d878b0f2a22ac07f81ce853b03bc0388021053a1e2c246848b1db61e5472682c312a205ec460429d81de01c4246848b00420e743c5853b1db61e543cb87a3010a163c45b417b8a7a0e6c0f981f10192267a077c071092203bc00787e681df01c4246848b004203bc47d88350f1622ac0bd81cf8586240a0bdc39f00b244ac18640ef80e212342458021058603bc4a888e50f16041446080c90a7a0e6c8a881f306fe1bbc2d99219113d03be03880210f160e7429d848d091603bc45188b70b1e1e9c3d485b30e32219c2af9219053903be1ce853b091a122c04285b3017e0c642c888db07aa0b8c05c9125243d02fe4498059225603ba038c2cd00e202a605481ce80e302fc038800f00420b0c0bd42cd817e01c400788c4817f01c401080bf059a4444161800f11c90b3605f82c3102502fe007853b073a15843c0875b0c9a1e5c1f6831713320d2c2a8810b12f621bc1c483ef2326237454984ff0a2a02fa085c5610ebe1b5416680a902150c5e76d87e682673c840f1407180e20c5c099802080e30084161831700e21e2c1df856107b714ec46043bf8eb21e8c460853b073a0f6a1a5cedb11450c5e038802105860d2c18b83bf10610f6e24b858e877f13fc479912b11dd0da647489d310e90c5e18b8070869714f42b087591c9a01c41cd8a4503e203240be81f7892e46aa099c78b115501c64788021058601c4099878b07b504ce099885f0a0624aa099c53d0ac21d6439383d480e30084099834100e2158c16180170eb61b940fb82e30f160d2a0fbce47070a0d6c1d1897310cd04ce0388021058604cc3c588c082671854326878b06d101c601082c300e20d041c2813305c60fa2099c5630eb60fa4023888480e3005c038885f077e221a038c39b148a48fc02481cd0ac61d6c3cb86e50c2a3b24038860d026607dc4424369904222bc5048a0511720fbc43340718ac61d6476482a10e260e0c038434b86960da21f6cedb10550f562ac92930a060f521f4c56307971d6c37283ca87b722dc2818820879722141e4c0ad119d0f1e44383c5815a23421dfca0512110ef6246895086ff217c27f895886d32294056886881ff1e8c726854d225a46cc4bb852501fd0d663e580ad0fcd042e08580c923250d2e29d8561065b1d6c3728325914602b44334317892e3422186c4ff11fd0c1e24887bc82c305740b042158b4e085217cc5450ab50b9619c830c807b3d3401e42d98716283a165c3970c710af60078932856f0e143b9424d80aa093200ace6d04b20e8416e8015070e0c5a0b5c38302d50a0e2a6880684fb0ddc4ba4229872e0c1a10fc3831725033659a821e805314c4192402180420334246892880430334010848b045200a4140848b020a032413e88b10a7a07cc72686f30e361ea42c7813d120509f6410885f0a7a15ca114c491091609f432f822901c60f5a13ec49109160414071800f0fda1f9c13e88130e8614ec110871a85030e541cc8397115909fe1ca8397115509f61ca83990fdd08a600787ed02e61f9a110c7a30b1d07a61bb89c4810b1e9c3778977220246cc8b0864d0c1205f406486da80430334010848d12750086066848b004200a42ac86a91a3e017645a8aa92256251a014c54d07e247f432f852d14063ddc1eb84ab21661cac02e8613145600a400980d901090086066802103d1))) (q (q (ReplayFast.packedGroup 6 0x7461a08015103a00841d189e1070a15548c981fd229a039c5848bf51aa23ff20c1c18301b600543c5884c830700540c18252830f14ec2af876d0eb5060e4bd87bc81b7036c48341738f620d740f387e521a2061a06dc17303a2095c14e80db10e6060c1a187b106b60d4448089730eb605bc477429d802a20d212bc18b00410956056882882e705cc0e8822107161ec4051835b02c608341a1832884a7005442f422386ee0f3431284611dad036e72d90fb016a02bc06d418b8316058c0c5818d00fa07020b9c173119d04663bc83ab0686088c7c8922916521d44320811883a323c40e887fe82b31d6c0ac8ed484470eac111865883a30b4c0e882bd03bf0e540ef42238ea2058c2e041df89223b620e8c1df072a0ebc16481d083bf0e54169822303be232a111c22104460d0c129815f21f61de479f81c884a70b4c1ca83790a5e1c7438182571efa21ba111c2d3075e15648cb4221802a211a10cc0151079084e1cb83b084230e5c01141ed80a607b2104c00b000e067a029c20900a60302104c4150842108c5da41fb988a30d40d48b4c83f32f1c919840f177507b69378bc4839f0de419c83b2836b020c4e1418ba28240dc06a40db9d56145428981fd03f60d6c06d80d515aa05020c3c07d1d55052e22e8cc8803704c40a5801a80eb028c03e807481bb1b944b3814307160d0c3a8865f22ca25cc33e858506b6433204cc2df04b20262061c0df002502ae24b89e681471ec40f3835d030e062c75590d521a101d60f380e3030e062c86a812280470ddc0614005859e0ddc2a18399076e037438d871d0e3e493c71f8e4d0f461c0405180ab236607cc880897702620124011860d0c160a8415186b9000a1b041a786270aee1ad4104833704aa094c2ec80748337044c08f8fac832709742f8418580ee004a0c1c2d5068605ee0418e5880f3125c03c4177819207b40e0415382a6058c009416982fa41520abc25b21a104f624a83f11e2e3cd2099c1e701c60f3c085cfad1f8a3eaa084c531099103c6920871b053a1c72074c7a31c9a3a8c4b182b521c5038631d84ba81bb0e6437186e5053e3c1a061d1c5066e3e5a060cdf71c3e10745e340b9902e212c0a68838814f11242e384428137029c064881880e304c43cc4063956221b201ac63b2241005600b8015004200d4441853909f2157c3ad879700c500d600a802101c219143ad86e50791005600a8035033a14e427c855f0eb21d6c726925f01360e2c0c285d300e222aa04dc53909f2157c3ad87650e461d64726925f0dca030c55d813d06d101c637288671ed239c416f87da806b008401a8933018201c201ac0c1002a02e401a80210136155c24889330a7213e42ae875b0dca1e5c877849102ee042c8b8886e818300d407982bd09f2124429c855d0eb61b948b88884817300d405c8021033a22d427c8181033231ca05cc0b90922005401089330a7213e42ae875b0f2e0d2c27c84910a7215743ad87970eb2393451490ef02ed02e607982bd09f2030400a4035806a02e4010894100e314e427c855f0eb61e5c0c9403581d2037429c84f90abe1d6c3cb80b900e200d40c940dd817201c401a8021128103063528d1e806b005487780150aa60e241d286a50cb22d3c0399079006a084a038c0b900420304407853909f2157c3ad86e50f2e3b6c03840c1802a484c05c80210182037429c84f90abe1d6c3728797030603c206ec0dd1115030605c8021002a038427c85390abe1d6c3cb86e502d2030408490ef10e904264e98971229d02e605c892501d30adc00a40b9802a00840ab80e912821fe405c90d7021102e605c838f1ea248640cd813281d3250429c84f90abe1d6c37280e882af055c3cd801482af00540108157126605ec04d87e901821f4a0bdc3a505c61a7a0abc0211266055c27c85390abe1d6c37287f513a61f120abc0211266055c3c5816989f214e42af875b0dca030a0abc0c111e1042645a80c111ed03a648789d31119030e43389d3115d005600a80c300420422061c0c30422005401080e9126a14e427c855f0eb2393492f815703fe22ca0abc53909f2157c3b2872311a21d0c47940e982ae03a204cc3a70131055e0bd8801071e02e449a853909f208642af875d0dc222cc0b481e30286055c0fc817d067a06d2074c17b143603a20bdc39324e20b2c400825905be0262074c17b0a7213e4074417b901e247490c82e512a9030e00a802101860426248893304421f0a061c021002a084408480c30a7213e42af875b0f2e05ec76d887082f7084400a80210212030c29c84f90abe1d6c37282110789030e061889a821305ec4ad853909f2221c1bb855f0eb60e2c0e79271021220020bdc2230a7213e42af875b0dca05ec443422390a2088a0c2c1850abd088e48e89f7113508863b28723067a2882108c01506f20054010893309f20e6452c41cf867a271200ac939002a1ffc4bd8884833b00844994015802e00520bbcedb1189042616f8e70802b005407fc78b1249005601080ff12b6251c93288c109f2157c3ad86e5043203044438177039e0d24479801503b903fe010893301ae22c2070c899248e237a04cc0e10576026203cc0df00f103c676d886a81bb491c46a40d7873e0862061d24711c103061cd8218817f122c042404d89c619e2010c02103fe0132038c7c113a6) (ReplayFast.packedGroup 6 0x22141cb82bb05420cdc49042a1910a072c0d080f30009082e1bb83bd11e2082c161804709e20a82105c3bd091a252c0ed891482e7082c25c864a80e31d6c3728e3f0eb2393471e8797072e0ddc29e81731f7a01c425b80fe80e30e5c0b9807081330e5c44283770a7a0cd4910912724d101d645881e900ea0b1c442809924261ec405192170726122c492837b24b6275c29c893480eb07a403a88b085ff0ddc0e582eb05320bf63718795239638fa175c2fd05fe2c92174c1e90dca1e5c8fb8e3f1f7a3abc51640bb8176249a0b4c0c902d105ce1bd875b145e1d920b4c53d03e62914377848b0dca2b7c09640dd81ba05a489740a3814602dc0b94299873a0a62172c373059e436a061c15701850b862558a94859b0e5c29e81cd06e648945cf8561052e1d6c3b2834f0f2e1c8c7ef82ff22ad09de000827685931264939421f872e087a04bc0b7012d011e17d804682af02c40ab401583420052161c39514610aee1bb87a48133026406d42b7892244e48b8415982b2072215ac08302b22682150c4f71295037629e80dd0abd0a7e1a281c6853b0d1487e4257837e24ba0c3c54f07e247f40c342338a7608ca12ac7210e32288a0b7c397039a05bc24f84f10eb21c2c51891311d921b24897844d089e01242dc842a84670e644e2421f873e0e6c47c40ad8dca02b20fbd0d9110107a64429247119d079672687a303bb176c8d941db829a0cdc216400ba28206344dd800b02ba1b140f241bf92ca05ba0afc395073221da077c20924d63a94062404f844227d417d804f008e06fc27880ef01b622e2077c01705f6013c02381bf09e213dc4678221068623c44fa839b0a720884440815f129603bc40541bf85f6013c02385390796157a0afc8bb145104163ca879f1c9a1ba40f880ff9c9a03fa027c22113ea005c0e28105038a21bc0ee81c502be0a5417d82210342076c03887e711ba0e5c1d7853d0ab2013c10f84fd24820cd447288db12ee19340df41dd838a21bc0e2815f052a0bec11081a103b601c446e84f12232237a038c397070614f42af9131225e1d6c372801b00e1076e0e2815f04421f9c87588d6838b491c44241bf810629f412990de82bf233c0af853d037e44f444241bf82be06fc43780f7038a446449984f121de234a0e2c97b11c906fe0af853d0f39057e0ff88a303fe219c9229128820b07fc45140218042095440d40dda04e1d6a05fc40d1c2502d65e88b5909ba2ef2057ce0109ba322204bc2df04b20e2c4644047926623c405a853d012e008419f838501b60714057800f05c60374735835b143a057c08280470eb6157c2b080bf13d1057e00781052036095c11940af873614f4010833f02be02bc0df89f5248e2374077829d11b506fe29e886f113e1c5476d848b0f2e02120afc60308ee008419f85590c5a06fc72d899502be43ec28b8c47163246e43048f2508ca34640e4817d00d23ca467984b5101907161618096837f003c18b8e7306b102d604b8021067e0e1447880db016a0adc16181bf05c639ac1ad8a1d10ce230445c89730a761d6c0ed8105116d06fe4339247114502d604b8021067e23c406d80dd056a02be81b815f21f602bc05a8aa10e7a01dc0df418580fa06120acc033038d03764b082bc813b07a419a8158812f24cc47880db0542027400b8097057a0b3c010853d068640dc1ca8edd0e361c84726871903e638f42af8561019205f424581f7203a0b541fd825721aa081c0ab8143053d025e06d88f10542005c04e853d06f2025c06e82cf06f214f40108343206e0e5476e8f31173e1c6c38e848b1c9a1b940f98e3d019205f40fb901d05aa0fec12b820703ba050c05081c500fa004c868836306aa467a12bc89509fa224a06ec9e304ad027601082cf072a0aec433809d114615341118edd0faa189429d871d0c6617cc460819301b90a76921829c85771b0c15bc00f056b1f6c88888a2854322d429e839b00420d0c15086c3111a099472681f303e203240be81f712760b54921829d12790a86007880513f6235a12bc00f05d618b437841058a9a0d0c81b916507e2125c082808304ae111c06f8f81098628ac86a90611f46284214fc01300fa071214ec3d109fa33ba12bc3f1092e0414041844301be03648308153065d094e3ca879f1c9a1ba40f8816912cd061e29684970a4a061a0e8c2630cee25e2077c9a10106050c07781c682b30de41c581590abd006e1cb853d0eb21d6c72686e50035061e041872a803738f40f9801b1c7d046654784468037006c92740ff83e601c602480711cbd036e47880db0f16095a06dc0ff0fea04640e880ff01b6061c48783870d4a42f20c3c119001e074406d80ff121e24cc1a282530d56061c27884f7122a452c48b425383a2046406d80ff10f6243a08cc0ff0fea0744129898301fe24cc29c811910fa124489d88ca82330d14174811884a703fc06d9111118d074607f8218830f24840c3887c83071e4c8098b8282330e8c4f040ff81fe0eac3d881d101fe04640c141d181fe060c5c4818301fe036c16482eb15c607441a18779019232c4663888d04721fe472088cc83a30d0c0af90fb0b8200ac0e4418381fe0adc06d825281ff036c07f818304ae0e8c882834303a21d5c3558b29041a19c40b3425781b624920e8c3a305d239aa0c1c18301b60744129c0151081)) (q (ReplayFast.packedGroup 6 0x6c04e4005803e003410c8015001a00240f4838705ba0014862800f23a622ba00ac00d000a0054417890e802b00343fa400f801a005c43e4005801a0014490400d803e003c006801508be0034063400f812e0036007800d08be1ffa006c00f001a14e415b80dc801f003c006853903d2005c00480b90042026416e8387218a12442b0875903ca219a04cc00d004214e424885610eb6021637280aa8043005c3e5400f803e003c04280a50a7600842af875b0dca274c06b8099104a44a43d940d78a76157c3ad86e513a60acc51e88408043029429d855f0eb61b94010800f014a021400b881501ae036c43140a5801e021404bc0b9033a00144c28848810b025c006895d0eb61b9493a8797056629447de8633060202146534097801a14e400481e904b2005c05c809707420b741c3855f0eb23a8c8628862812f02e40068539002e157c3b2872310fe025c3e240998012029415e4015802a026205cc01701f5029616e83870f1e2572007c00f126603840528373017102960048017001e24cc29c855f0eb61b940f48797014a0e1c16e8e7103ed0296007893301c2005c05281bf0209038600b81bf01ed008600a8017001a0af401040978732025a06dc1ff001102e619b8232801b07a400d82bc801323c400a800901f2003405c80e101b6117c40e400981d207a41c380e101f203cc1d180b90a761554355914d1ca6002406480ff068a4314908914b058e01ac42b837481ff03840f480f901e60af412b80da81f303a4070878b018e03a4070878b01b61aac07c8165000e00242ac83452422452c0178857093a329466f8303188503e60f482bd01c2036c0df87fc81d302e407080db01f203fc12a80e881ff003407c80e101b603fc05c410588be222207fc45f111903e600680b901c2036c07c837d073a14ec00f87ad0f6a099411181cb05fe0a64216830104f903e600d87fe801b038400688468173005405c801f001e24cc29c80f9056e03ee002889e81f3007c06e40f7800a007c00789330a7208f415b8896817303dc05c800510bd03de07080db000a007c0078933037e2562070c01f01c222c2074c3730a5d03863ff847711e103760028812815722143ff8f691249027644288b10ffe03dc4924005800a088404e8683009e0ea45988259035a3b0c30d83430cba19945948b35058a3eec81e81c6800b0014483409d803e001406d809d015623c40f482bd0fb61f5c0ef40ab83d20af4478809d059e14f40e6839513a23b74312926d0e361c8c22b8e4d0a22134c0f8409d803e001406d80aa800b005400288468133005c40e4005813a037404c800503d20af429c80e1056e026400287fe81c3026400281e9057a2aec1b98539002e1f2c43a839505a6257a06ec099000a07a406e82bc813b007c04e8539002e03843ed82b710cd038607080f90ffd0386070801f0139038600f809901bb005c29c888d056e2012055c0990155031e00a87bc81733a640f4400d801a07a2055c805116a11dc47b400f801e07a2052c2a91005027615e81e88133005442390bf03d1003604e815102c2026400686d8813b031c7c8835b071e078c33183ba813315540ae815102c23a2c07d408586f60bec101870f014a021204bc373066e27fa042c30b24e901d605c813900e305140a488888093127c070401f8442006e0f4800505c60e1c1a283c307261a7414e88850092007c29e8071077a123403a8a4f00361e9c377869522c2182445388ec80eb00140f482e3070e01c4442801f09160d141e1839302d204aa038c01f0a7a00140f482e3068a22142b0875b00e2006e372838707860d6c8fb89c712e6476c00d4071803e14f4442800503d20b8c2b0875b0dca0e1c1a283c30726291406481c903b2048a024c345008f02ac15a81b4803f07a400282e3070e4314458401b81424092002c92500ea001400f81e905be039486b88850036020c24b81270142493c37187a3008e438a00dc1e921ae0a54442853d01e624bc02483bd00361582024c1e901ca0a540ab888506ee14f407981db0092006c2b0855f091607bc1fd807109fa2452038c097206e004a024c53d02de24ca00fc00500ea07a416f80e521ae055c442801f0106125c09380990142493c3718e4d0f4638f40be850d1d260fd424180478c12440449c401f83d20b7c86b8259052a14f444281a101e60b5417480710f4e1bbc38e85610abe3bb424583bd010a44040ee891b0c1203a417e400580ea012444281e9003e011c041809d09160e5c29e81cb044616cc13282c70dde02640028e3d04a6061c7de91ff08ae1c2c26984b112a502761cb83770a7a271419a80dc808f0e5c29e848d013a011c4a54049910a01d400f80ff095e0e5c1bb853d039606844788049044616cc08282650dde1d6c7de91ff1c7a07cc2af8457052e1c2c38984d3026a188438484a08093020c1cb888506ee14f40e582230b66099416386ef057601240f940ff85aa02761cb83770a7a072c246891511f6088c2d980fe808f011c278809c81ff0994377871d03e63bb4024c29705d61c4a00fc397110a0ddc29e81cb034203cc91289dd0ac21d643ad8e4d0dca1e5c71e924f1c7e0124098801f012601c414b82cd1f7a03fc38986350d720bc2002c885091602641cb80f30342082c1bb808301ba072c47882a1008e13c400289588543) (ReplayFast.packedGroup 6 0xa42029c053089224a2099cbc503562d5a08cc05b08d6003c1fe411388663afa010c1a1004101d622380751251033e067892881ff43dc00440f38d4e0022075c4990011039e3a28008813b027442340dd8a3e15aa06dc4d71a05030e2a280a5008902fe1f08bfb07bd01c6038884680eb030c06d80bf01fe2ef2011c0e5004501c60ba810e80471264094402180ea01c443c40158b3200ec93e400f8a623c72006c00d191a375c0d38bbc801b003464181a9174100360d581b316a9002e25a80f2800b4504002818d038e070c01680e716ee0b8491480eb1d26002c90b8b7c800b063490b811314ea26bc006898313260d0c0c6855102263d1c53a89af001644fc1c98005001e037401080230029044e336818d22820024845856f0a2a11c490d4101990a2e8c0d48ddc81ff036c2058bcc81b7030c05f842108122efa05fc425084602fa061c1f92466109c2088e0c814b1454818409786a23dba013c5a50231006e08a8fab0c563eb2000c0090002048408a84a502360b7c3b0856f0d46000c79283670469000600d8847001212642b786a300120ccc24c856f014a009c16f80010cee0ed45358f1702c6414a000c2df001212641998001009e006c2a38607236a025c052906b063a098a058c397040d025e74687891e2d013e3a48008800302941c590b1013a043c052838b004e006c0008cc1009e047c324833109960d6c51b87b11e7a3eda027c0271982013c1c5801b0c920cc474e8199079e3942027c38b0f62038c1ad81250c922a12000c09d021e02941c5802700360b7c1718097000209e413d827120ba083c1068311009e049407180c303a604fc1b783ad0332154c0c9865322ca42d4272404f803612640278499004e0b8c33b86a92426064c2f180db22ca42d406740978716009c00d82e3016212645248537009e19dc35482ab0ce6484c19885e301b60d9404b40b1803602c42b7804e81630e2c00d82df0ce60cc41ad82f30f62466c2f1819507f60402052c01b05c600243a485470932181c0ba8347021d009e00d82df092e009c00487490a8e15bc303884702ea043c33b8a97088e1c3c74680b0804f002493c851b092e34fc0ab82df05c6403c052812501c6037c1d68027016103860d98c728163074428e4027804e09da052c00924f2146c28c84971a7e15bc1c5815705be0b8c05b827304f2044c0cd87611e4a0fd42b890d5118611241d686771fc63f2204ec1fb013a068c0d78c72813b2db40d28b52809f31345ba8d1f035e038201cd2790a2a126c2d6856e803f19ac79c401b8012027405280090e92067405882df05c603fc483849b0ade00e433b91ef003e250449e888d116a150400d4039893615bc93c85190a2a151c0c381c9038e04dc0f08179024a00ec01c81331f02112400f8671009d03fe05280b1068603fa099ce8d2496111a052c2e3124a00243a4819d01620b7c16380a5026623fc44a8395068607240a18206826700240c58133035a067405282df01620024524818b058e09fc0bb88b7117a0f442798cee835b062c05280b1033a00243a4889911260d0c27983d11492373c5d9823904a209146c48dfd1f7e356a0c5c0a5001202c416f82c7110a062c13f88b102ef0ddc0bb40a580121d240ce80b105be0b1c0528907242e0dcc13f81ad117222540bbc3b70e361c7472686e5093205da0d6c2df058e02c40ce80090e92029490b8907035a09fc0df849900a61ac40e483350dad06fe16f82c7016206740048749014a485c0df8ec1099a12641fd80fb21aa08d20dfc0a50a8a06fc55290ab09c906fe48381ad019e417480d8262835b252c45b8211112505de1cb924f1cbe02840a18177024906760b781918a6200220b7c333001102c6004811502360484041807d00ee061c133818501623a4c29884a7044902c608a8121001202c416f816f00fa020c08d83df024208d20c3c5171fa905ee53a8ee482df000c3c840b18012048469f409f84b602c404f8455032105a62f7871c82cb1a8c2a4908882c73c947488ec70ea6066c16c4161a1aa0a2a099c4990265057624c9217026704cc19941598932181a0a9c54b0e7d054653a84351e690536353899a828b17ec47241398bf621ba09ac1811161048e0528346823300ec1f2410582b204b207fc15702f6125c4d0815302c60fd408c826a81f7040c4ec40f986f20eca07bc43d00620f8a074c1b101e1009625b80251d5a03a2079c41b1cfa1c92054c35d23ba02a2002c00511e903c600289ee81d3001428340e1800a217206ec0051139036e002894e8133026472840d796ea1eec68f40c7812a04448f340c1869a45a205cc6850d0e1612055c4951a7d02a61a890228037072c00d40a5800a24dc00fd0d3038a221400f891b0a8e126430391ed12a5007e00f809d119d007e49c8885003e241c45888cf04b20b7c19b80f0803f241c05288ab0a8e1264303801f05c9029629f839906ee072c8f48977066e1814190926904521c6c22d84da81470c9c53680188037053424f90d90f2a1e7c38586e90036075a04ec499014502661c680a8812f11b4067405383da014c04b80c1083237f204bc4250fc5013e0f5893c8043001448f401f8e3a1e5c86c88b8803718ec22c845b097a09ba00ac00512ad003e0028944801b00144084009926e001600481ff000a013c11080090dea)))) (q (q (q (ReplayFast.packedGroup 6 0x31fc152822f190103e60d08198806b002401a849b0002008400d8049030213440d0825701f2052436f85e3023e110c03a859f20660f94324832f2002049208fc4d104ae0084024801b0302002401a849b01f2047c0a440ad8092006c00082550272497c46780ad0ddd0526000860317c632442308c9481f3006c12b80f918e6047e0d085e300ca3c9c08740f98012126c2b7801b0342095c000844300ea167c01b90330ce219dc1f2832f1352056c639926b032d00d600d8049030213440d0825703c603e40758199006903e6004849901f2014c2e38bdf191232440f58b5881f3096c0044035991a32440ec8b5880430174163800101fe006c024810b033a047c010886f10f20524444402181fe006c01089670dce03e43a380351245047e19e821281f303fc48240498092006c12b8001058e062c02c80f90732073c48340f98002095c02480590036241c46089db02ca22e2024c25701fe22d402482570002002416388630a6638ec02c811f02fe0b2c31240498036095c024818b04c2051c45c816504be0cd416582c704ae000402c80f884c3006c19e82c70af60ee212fc01b04ae00040a181471172192457c404984ae067445c801b09ea0124483418b84ae03fc45a416582ca002208ac00707f901560678fb7031500e652f8a5303e6081200dc847022a006c01c80088037045400d8009108e015433b90ac80ab002407f819300aa126479b805320c62a020c5c25f0316076c0ef8bce83172f040df8e14808b151474380450e95045600d8009108e062c24c811484bf2f5471481dd1c31096e85385b0822b00242b782570166045433b8053214e0f7a0c5c01b0012211c24d80830ade03bc0c580090936020c000898d0b3e169403a8e8701fe0d0c09182550495062e12b80090936020c2b781150ada03ba08ac20900a203be33b8052818707ac0f28dfe80370024423801b018600e6041803881870174000800901fe064c0758f371e6a146408a81c7027e03bc061818b0a390456004818701fe000408a811b00fa01dc12f84a5030a1cf415882a704b6070a077c13f0d62014a00dc84704ae000400d811b038e03bc02ed0f50011006e423805d0106006a12dcc0d07220d4a00dc00900360cca02ec84701fe00240c98257038e04fc104813700ba1264092425781fe07fc0c9425581fe0004129c5fb11ad09465b681db16d108ae71581ad1c45086610c8e031c4607ac5e94219843237ec0f28bb8843306540f98bca840b2dbc1158b6c83eb33e468f81f316e9075e831832b025905de0888176839707d42b28219040905060a081cb19e2070467f41cb83d2075c675414199f633b40e58d0a822f050408b81cb03de36e2122cccf09aa332a11ec06f16e908e624a800884670b6c45a423197ae07bc5dc422188e20882115c1ef16cd08a6535820e844b2f4c5eb81db1785088e5b481c516cd0886743846f057d0846107803b1291046601883e1065615e408c420599e2084468b41498702081419d81490c760c3c01a41bd8a8a14c42b584a324fa131c2d486730cca04fc23481bc816b078c05a420d96ca33840d48c6a837b0f8472b8261027d05461c2833f143104ce70781c51bf1042e1c1838110dd03560a884ea81670d1402ac009037606f408581330166152c7e880d503fa01549158ea906a20d741d380310056064c107800508e20a241fe82690469082e53a908a83f70c7c1ff41338376002404081bd03f602ce05988b081b7346c06d8c78821700240dd86770cde151c2b58a751f9a07da059c20d026602cc7e780090376151c19585310ad624cc33680a2816702cc09981bb1f9a19bc0fb40b38266083400481bb041e016c3b183fd0af202cc03e84990666042c00d8217010d02ce1078f43003224cc10580b309b207bc636420f841e33fc68b81c519e1086610c81e903de342210cccef024233b2108c1951a1504ce1068009037606f405f8133042219b40bd84990ffd084685181f50cde29d20facd1f19f207bc6924133837600240de806d05f20d0c00b833502660e5c0fa8063113d02fe01880be841f083c0ed81ef19d5083e67e81cb19dd08364428925072e020c3ff833503e9082e68b84d918e902ae0558008825f49e424a812e840f00c41ef85310449080e1c5828e821701dc041849906660294913818501b2042a06ec51701b905066da8dbb038a370a08bcdb303b636ba057c0af1bdd03562a581fd06b63f4403e811701aa02940a041fb8a9607f41ad9279243a45aa059c763246208c2043c087016604840ca8d8b1b6a08ac6ae41f98cda00620fbc0a3126507ce20e892883e3107c49441ef883624a20f6c48f125107ae20c892883d3105c49441e5884624a20f1c4fb12510786279892883bf104c49441dd882224a20edc40f12510766206892883af102c49441d1881224a20e6c4071251072e2028928838b100c49441c1880224a20dfc427125106b6212892882431084494401b8242006a0b0c00102c1044e2e38112834742b400440bba4e202ea07bc59f01ed02e605c8a7a833701b44994195882a24a2099c93d120e47b4446406d80da0022080c1330201064e173800105d9063628089288317168456240a381461d9a0bcc5bb111901be037892882ef00cc087416385b60b4447b413f8392043c423409d83820272099c1330366) (ReplayFast.packedGroup 6 0x1c7c8b091df09c1015e0ff8be5201624cc02b80a28197170c1508231011203ec03b80f8811301ec00082ef0af2170c118815d03220f74160807b01ba122400b82a101f2000405980c12456244c505838b02e501ee2e185790b02000413980f3068a037400b891300f608c424480cb14d6030407b405780ae0824044407b868a03cc48985c30af216040008345039241940e380f301ba08c424480cb14d600cc03d40cd84b208c44dc826f14aa19c453584cb012e00b40aa80cc81ef48ac03dc151012e441203bc9891f0e057433b813e805f00840ec81eb1bdd002e0ea829280130954005800901ee0584052802f027a10dc33584e4808b19ac0b0402f8016002412a8077011200bc12a8077014a0114059818b04e9002e07b825500ae016c03d921b0a2a05744fe820e801303dc059825500ee06840f68081005600bc01681c30422002c62b8c5518b2138c00481ef18b5002e268824119b6002c67042418482138c0818dd88483338c66e800989be0022108c0b303da00b40e1802b010200bc12a80770422137c74384e30012059a109c0f30cfd002612a85c70426269c2f0801b001203cc1ab801d14160bba108c02f1946084481a822d196d08460598081042107b607b825500ee022421f813c81ef095403b80f704c2090480f40f7a0c2095403b894d194603dc12a8077129a02cc66e40f781ee095403b894d048e33fa077c103003611d2034c37723bd009e1308069004e029412a80ef00a601dc0db84e700b604f488540ef82c219ac0bd8069036e09840138f8114d501a60b081ed0ce20984077806904be04f40e541ed83da03bc05981c304c201a412a8077014a1a2c0b0832f056a00bc33e84e3130d0ad612a866b00be13920f6c0ef04aa058405281ed0cd6139421b8a6a83db098412f80ef00d2072c07780b303860984034844109c619f40f6858281df098407789ed23de0724159c67702c103be0e480ef02c102560da809502550ac600082ee855f08c403b42a999de33f40e08d0880371674039867a8013006c0044045808a00220e5c1cb001106f60de8008817f02fc004412f825e002206ac0d50011082e1058008823304640044207840e0022153c98100110a9635e80088213042400440dd81ba0022011c02300110a8678c8008802b0054004429d9e020022007c00f00110a6669f800882f705ec004414d829a002214bc58b001102960528008830f061c004415382a60022148d08b00110a3e252800885171ab40044289855e002213fcf35001109f64be800884f7159c00442798bee0022014c0290011032e065800884ef423400442739e460022138d0f1001109be844800884d743a400442699f320022133c791001109963b0800884c73f0c00442619e6e002212fcee50011096e788800884af181c00442558a8a0022118c547001108be2a58008830b1a8c00441618ade00220aec56b001103ee2b28008810714cc0044077801201dc041800101f633f407586071a12075c0e08cee81f7002403b808309320024000860703ae01f603e8cfb038a33b203ec1d1032a33aa03bc009045e126485680a5030e3f3479b808302ba171c03e8d3900ee03ec08189a70ce21784351818509d2058406c817d036e46c40fd8609024a22e47948144845f0024041800101d6181c2b481d70395088e0f28e2882b3056400441f9801234846798d190ade06c424281f919c9083600485270a3214841b6852b0419084e2358f76841b15ac93c801a83db166c2d1867c839b138c067413d827a0022006ceb7001902d649680b522b62d7205ac1af035230e2057cce118d6135c66e400d89d6003449981e3016a073405740cf888a033a0e7c50b0011069e93c8008833b0004095419b9d6e001c69c4037800200c401b4199837e36ea070c06b041a069c07040698b4a01a20cbd061051a16947c4418b83da1ffa0c0c1bf02422e620bfc1bf03e638120b5c23117a505a60f281d1032a2eba0b2cc8f09b2387201bc037025905261978107027d04f609792090279051e1648008826707740ed81c516c633444c48cc8824b03ac092805b08fa04cc01581470166022a0a3c0eb024a017c68c814902ca40d40a341659bbe06546e841499abe06546524147845a365c0ca8d8c826700040944125824a04cc0ca81d11be104967108dff0382385208fc0010259046e2368bde81ff308c1168c1a81f303e45b68cef039a33f207cc22303e6077467540b199c22d940f98cda815b02b40ee81f31be502b65e181c5177101260e68e16804300846fa8bb103ba37b2010c02103e607347054021977607145e2401b8aca1752000c0090a8e126430380210036000407f8940803700840cd80210002254c0008257004220ec02e801b058e0de41db871d0dca461c44c4035835a030c7608e28800303fc01a800111ae0174923888c806b002487a837904ae01b400482c7006a012429880ad23be05ac38e40ad918205a49264049806a000400d8257058e491c45188dd028e02c201ac00106f2095c163886f10ce439c8ef40218042002401a811b1c7602b401a80010c06346401080010c06006c024818109a2095c63b85e3136633940d88c46806b006c01a84f50042012412b80ff000203e405689a9017903e6301818109a2299c07c8b5b146606cc0d78c87186e0c7418d83130326)) (q (ReplayFast.packedGroup 6 0x23c499402b809e01740688847005609e4055803300b20514129813902a60e6419e896d017900ce0278601008a0344423802b01d6058468c867719ca06ac0d981b118ee2dc46238137086e01fc7e38033201501760758161005602ac02780d1108e19ac02e408f89aa11e4680405d84f2032c075860900ba03941eb808f06f2030419e89df12b5032e304821f00ba032c04740d1805603ac00082b3008d032e1bc80c1113e051419e8320811f094c085888d229e28043cf86e901a1013e01580eb0002013c04786570195037672687a3108644044a140cd819a0a0419e9268819b219c1bc889f0183150c53040b181623ca445a926910cd02c64ac889f12da251a047c9ab005602ac0758001086e0abc03f808f049a0992047c5c3051a030452a80b10c39013e01580eb03220334027843d098a19c40b0404f805603ac2e189ab019a037422183d90bbe00040d1866b0ce219dc0848047009e0bd40ad85850bda097404790d501d6037c14e404f82120644027817103a60bdc2c28231228d03760c8802b085e131433881ce819b03ac052408f81d60004047828d040611f43878442819703ac0008443152202dc0cb40c3999604cc66740c1851a39a48eb40b184ba080a03bc0770b6102b601081c9006239da04ecab123fe3f7c794885b21b9026609a8932811f0004093408b82ea3c141c28fe08113023c000808c80cb08c423f405f85de0c540c940418002051a007c00f1a3100d613783dc801f2dc40ee8d0116e2003c0f98d18801f017c0078b2f1602167c6a9400f80ca017c533803508d633cc03e808907f2003c0208ec100d6046c07d867881133abc045404194ce01f4757847108d6003c83186b11d8238a46028c611ad630c47198c99026206bc02083090e51021e0e3866f0cee082a01ac03500ca030c6fc403580ca017c53380870112003c7608e2503ca00d2044c19b0111021e757808701171d8c0cd824a810f145c032805f14ce021c044c2231c49021e7608f870131019602f8a67176e2f544c8859f07ba0f840c880071d6e3c74235825e80bf017c0328bb680fb27ac118846b097d01ae2358775001e019e358809c80cb2f3c0908bc91322175c5338eaf00ca06445d4824a80cb3abc2eb83df07ba001c2bc82270495017e67981bf1d5e09246b34055811a0086118802101d6000412b81d6805700ac4c480208067128c09d402d805a00cc5e181d1179500ce0f281dd1c2100b67118bd303b2385a015c02101d6047c0b7819120c50086075800100ca0584052802b004204ac08f808904aa19ac33b84e9006604fa015c087055e03ac0b0806700ca00b400080550252017c0158c191f4219dc60e822d1849019e03280670b8e01aa033c0eb02c201f4032802d0cee022c75f8ca5010e019c07f406b81d601aa045c0eb02c2022c423807d015a047c0bb8100811701940758001055e02b433b810480fb06540f2807d16cd021e07581610222004411a4065839605ba016c065011603ac016814100b60abc843406581d6019410d802d0002021a016c08b01620324016828f13561174092402d81d6030475f802d00ca356c0b08677045a373a060c0c901d6171c7e540b181d600b4684408b819202b2016c0c901d60004095807d005a02c41578847018206c4075808b19bd03060758c42808b03ac02240b180fa02c40758cec816303ac03e81ef1a1501f6058802d805a03ac03e402d805a0abc7ee40b18242065467882af108e02c40ca81b1188102c60ca808b19b50196064806500ce02c40ca8cb4816303ac65c4067815a0abc0758001246a3e82032c06501d63422032c06703d2019468b408b8cee068a032c08b019202b407585c7055e019465d40ad81d60672033c08b019203ac0008d890256019c0008db3055e02b46fe8a650ca902b615780011f423af40158022811703ac0a08021055e02b40458d88815b02b40758021055e05040e0808b1b2102b60758021055e05046c9808b8b9201967d089a700562a6a02acc29185607046164015802a01540ee819880ab2e5c0ed8b9c809305ac0bf8e2b03e2380a01ec0ad1c0601245e940159b862e6c0ef8db88023005400883eb04510046008801505820f9c7a080278012023200ac015027e41fc0138a6b00a5009e00a813f20fe0b0415580fb016203e4013811b038e211c07083d2804f294c4b581f314bd005633b801500a601dc4f640158cda0064339867705820aac07d8015004e41fc01cc205007206fc0f88cee8073345c0f98cf0802b17cc067805513da0054499802f1a2e135467f402f84a206fc0ef8cfc804f027408d8bdf007206f44f6401181d6022c0088231018205bc0e580a50cd613a40444011830a0b0404580c117be05bc0e586770b360044072802e80230b04000816f007a3eb4301823102b22f7c013884709c601940bb812d0022483c535867c81530d44054408b8182022c0a040c1806e3eda045c9ab05410046008808a805f17f47c482b8804300840b48021005e2ecc0e08bbc811300047e68243025501de0c8825e80d701f415440578b860a84118808901f601dc03d85c50002032c0c982ef0ce2005c06080cd00020a8417780170182064c0ff8289016601ac160818b058e015c06480ed1d5248ac8858b29141607ec1b888b901ba04343ff40dd8da21b4c36a8e4d0dca) (ReplayFast.packedGroup 6 0x1b7449e403398821174621402d801e00ac01080010012186403c8d2119a608dc31e400f804a0a3c088802c801303ac0108187001e01fc01281a70a3608c414b829904f2004c423800100f2000c304802b1e4a3d3409e844124120fcc09480a10062085c8368009155602e41c980cd116a037437189c7111900c60008ee8804b03ac14c80210462095c01b83e5004a10c413282a101ca3c92012c0eb04620084000812b01ca00dc12b83e50b3e069c03c8025151100b60758234804b3a343be8f16801f3a3477f8064800709f40758021053209e400785170026211c00b81ff02a608bc000802b00063c9402081e701c604bc03c84811dfe0d9c05d8eb3004a21d447f858d12490096012802d0062004c42380eb0002052c0fc403181d60004666402d8026211c075802d0536303c018845d182100c607581f8805b32fc65c845d196900960008c0918760a6c61e400f81d6096a004c0010716027a003c021000e00140464007800e00b410c8009001e009471381e517ad00960df81211795003e0168219001208ac5e94009833609ec76040078012001c024800f17a638ac0128e2b03be385c59682ab00fa19e2012cbd303be385c5968021055611c42e8806b185e1d8c1fe846f1b3a38bc2db82a30085003e003800f004a08940df81dd1c3500960128049055601ac7578763023900964ce81bf1671003e01880070092002401984d9126609547a3906113da418c00789eb0066136402486b1004900ce5ee81bf1c6d009601981bf17b62e045a8814f004900ce71a8d6d180e318c13680248063001c02482ab001202d472b803303c606a44998225133a01ac33c4007800e0f9c01e803b006a24cc0188aa51c6100d62cf8255006900ee00383e70012135c0238932800f001c0238933154a00ea025c00b108d011e08184ea800f035c0258007008e3ae2025c04b009e385a021c043002e0d3460180f50126034c36686fc809f171c827811302d900ce5e9806f0065012e69c80d7009607cc0238009126613645528bdc80970024025893309b22a94704404b80122ee40d48047810e211a004c04b192608e464b80091936012c6498a3f148207bc0ed81bf1916323c08c8b5c8013012c649804f087e26246458c97038a323c02380091f99013e0258c9304722d7451f8a41192e07cc0ee8c8b191e3b040cd81910505012e2458160808f03ac0468c9716ba07cc0df8c8b19363e1c05a88468063137426a8c96803f417472b808a803725044a98059113100668da84ce802b005400c8b62802b004c00c801b002a11c40df836b0ffd006e0c08b9b035a36f200ac0190bae006c00a4019803e004c00c8081031500660598019009e01cc018870f193e02cc009804f1cee10c400f848b00320a841328fff047d00c6059804f0032023c663805d20c2052200fc04f0062006400f80b304720142018c01f0876333200fc0b30032013c00f80471b7a36fc02881db00620f846db85791e81011e023804f0159011e00c811708de11c400f8019022e3d042d787631e8624cc02781a1000a06ec160804b0122011c0f7805a809736d46e48c211b9635ec6e3804b0546087437c86fb0eee164c2f2872d0c9e184202dcdb5047635d200fc019009e002405f83e7022d006600c893300120f9c00f8ccd087e030a00fc0130916062c0b080a5003d00664c48ccf199200642688fcd038a332a00cc43f09a23f340b0866b048a0062028cdbd1b6236fc6d480e918a5013e0db8004808f369c6d680f118a1004e005800101d60abc01081b5008e04ac0b0809501a201d4282806100260d0c336804f024606240bd404f8016249200dc23900e900160278081055e006c00290090cd603540fb400580a2193400b801b030a02cc0e18143055e00143ff805b22ee1b8c37287a30e3a028c16d807a8147002c45a8977128d01ee1bb8069233a230202dc00b111a227c02bc06310cd014602780b303860354499867d20ca028c7438166809f0abc027805b01660ab2027c01b009e19ac27581f6809f083c02883df1d5e0f840478a730b5224cc06d8c67016602bc1828906800b005c1178201149e002c0c980b303863f2406381fd000a48a405481831266006c7e6866b0145006e0b08239003500ee0b28e168037006c01d823104de0cac1078f43016619fa01dc16100363f34499824f0145006e004829107ce1652005c273047200ec134801b0166002c7e6804f00f6408201dc01b001602cc01d820f1e86084a01dc231003609dc195401b84d2002c00d805704720a9c029807507820fd40e481c7026e00ec355819e80af006c079834504261a040e481c709861dd4067401b815603cc1a2826900360a9402b85e0815702ac21982728157171c0058bdf053d002e00582a501e60d1400d9053001603cc1488515054a040c805400b854a002c05580b301e61a04083800907ce083a055c00907ce09540c884a304e23ed453981b701f9002e1a281c70392002c15282130d620732005c1c7031e02ac12a81910946002c90840ab8a32083412f408f8322069c16a405d999e017461e4073999e30f4663805d99a203a4664402f805e2dbc68b81dd19fd011e00080470041016641d896c809f167403980f30cf501161698902806703ac3ff402b809e1804075805d008a00ac041829704c609fc02c80191a32))) (q (q (ReplayFast.packedGroup 5 0x2252004c001032214540c5800705ae078400480fb1bea1ac4103813e8013064400440179a3e03ec684400f8002069c0c5826b0016005c0078925003e00940108023050100960228002804708c400180210726057c04d8e528043000c7be889e803f000c00080170016003c492801110ea05e476e801d810a1c72008c003073200447be401b8d1a006a007c26b00160a540ff800f111a006e001858922e2251c45a85f50bf21b8c3758543073e1e8c3d086950d261da47de400f83fe09ac005800f002a230400cc0031ed21b9438e83770466467200ac00300273da4372871d05b601a2007c1ff04d6219c44f80630005003600191b30de61ea437787970a860272002c84702fa0012004c0091c05002e00582a5000d002e11880f304de0a941188001009603cc145800b001e004c00c8175236a007c0a68e9b01de2a94006401381e6012c087800b0111003e000800b011a03cc0048038800b00140e34009800e3b044f58680800f0024003800f005d00460b18002800f001c0088055001200e2003c009000e004402a89330ec6211c75781e31ac9004600080070166005c0048011069a0ff42bc8f7300710046008800701660d0c004803900021c3c237800b08e21d8c00982210562017c04b803f05820452009c00b0326000c1b08015064500460048007001e01dc029400f81660152003c007001e19b40798009000203ec15583e7004e0fe41fd847108de004401c80131f82046c1af805f0039004e8e78066801f00041f380270002062c0048d0b1a1206fc5b5400780120954007800704de27aa003c04d000d003e00083e7004e00e2004c009016619dc33a8007037200a476081f48013000c02a8677047a211a001c7ff000303ac11882570012000401b87828003006c001802104f203ac14c80010026008c007805300fe01e4004860302ae2aac0d3851b004a0eb410a402581d6008400780010882004c09489c90061006e010800f01d611040298001002604a44e4800923b600c2009c009001e0b0430182850042000403c82270061003e11880eb0012180c0ab907d0042069c28d8519052e058412b800100f2004c3388677005628ac78b85eb086e04b40388285050e02dc92b88c2801300840d3851b0a3203ac1188297014a058414c82790026095c000807900060094004812b025a029c54b80d901ca19ac338867700e22d7c5558ac9018a0eb44754009804a03ac000800f0c1200ac0048619005a006c0a58ccc80370084075823104ae0a5c0008023014204f414c82790026211c03c8003044e45bc00d80331e4e0264634823718e9006e0d281b1003602c427a834912b2) (ReplayFast.packedGroup 2 0x289411940018002020c00d81910316001c00b8015000a00644998009125d001644a8867031a00140064019800608c428a8f690dc625fc00c40158106227c00a88c08037000c4468947003622d2008c925000600040ff8083002205e444f801d2499004600185230022240a00fc0030322020c49e88ff0a46)) (q (ReplayFast.packedGroup 1 0x24cc0f0801e8003000c041801100360004002889f00262302002c0030472020c02b800307323da47be86e31c9a1e8c00c89330a7e1a5430482670192) (ReplayFast.packedGroup 0 0x16003c0008299030a01b407382391a3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27216 : (runProg 6 (evenMask 217) (s27216,get4 s27216 0) p27216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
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
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h56 h62 h64 h80 h84 h91 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4497 u27 27) u56 56) u91 91) u120 120)
  have u81 := (R (R (R (R Z4498 u27 27) u56 56) u91 91) u120 120)
  have u33 := (R (R (R (R Z4499 u27 27) u56 56) u91 91) u120 120)
  have u97 := (R (R (R (R Z4500 u27 27) u56 56) u91 91) u120 120)
  have u38 := (R (R (R (R (R Z5676 u27 27) u56 56) u91 91) u102 102) u120 120)
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have good : Claims4 f s27216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4848 u27 27) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,Z6188,Z776,Z776⟩,⟨Z1819,(R Z7017 u108 108),Z1819,Z1819⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7752 u108 108),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z182,(R (R Z5131 u27 27) u91 91),Z182,Z182⟩,⟨Z1138,Z6362,Z1138,Z1138⟩,⟨(R u103 Z2025 103),Z7327,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z365,(R (R Z5573 u56 56) u120 120),Z365,Z365⟩,⟨Z1317,Z6552,Z1317,Z1317⟩,⟨Z2257,(R (R Z7456 u16 16) u80 80),Z2257,Z2257⟩,Z3512⟩,⟨⟨Z519,Z5992,Z519,Z519⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6805 u64 64),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2512 113),Z7582,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4933 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z983 u81 81) u84 84) u91 91),Z6238,(R (R (R Z983 u81 81) u84 84) u91 91),(R (R (R Z983 u81 81) u84 84) u91 91)⟩,⟨Z1835,Z7112,Z1835,Z1835⟩,⟨(R u49 Z2901 49),(R Z7798 u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z247,(R (R Z5210 u27 27) u91 91),Z247,Z247⟩,⟨Z1164,Z6414,Z1164,Z1164⟩,⟨(R Z2107 u33 33),(R (R Z7400 u16 16) u80 80),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3263⟩,⟨⟨Z398,(R (R Z5649 u56 56) u120 120),Z398,Z398⟩,⟨Z1349,(R Z6604 u108 108),Z1349,Z1349⟩,⟨(R u109 Z2320 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3618⟩,⟨⟨Z565,Z6032,Z565,Z565⟩,⟨(R u93 Z1581 93),Z6830,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),(R Z7622 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4991 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1001 20),(R Z6292 u64 64),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1865 u108 108),(R (R Z7192 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z296 u102 102),(R (R Z5309 u56 56) u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1198,Z6458,Z1198,Z1198⟩,⟨Z2179,(R (R Z7419 u16 16) u80 80),Z2179,Z2179⟩,Z3351⟩,⟨⟨Z455,(R (R Z5739 u56 56) u120 120),Z455,Z455⟩,⟨(R u124 Z1452 124),Z6694,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2395 45),Z7496,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3675⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6080,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1650,Z6851,Z1650,Z1650⟩,⟨(R u49 Z2591 49),Z7662,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4753⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5059,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u38 Z1940 38),Z7278,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u124 Z3033 124)⟩,⟨⟨Z334,Z5498,Z334,Z334⟩,⟨Z1235,(R Z6508 u108 108),Z1235,Z1235⟩,⟨Z2231,(R (R (R Z7437 u16 16) u80 80) u108 108),Z2231,Z2231⟩,Z3434⟩,⟨⟨Z498,Z5958,Z498,Z498⟩,⟨(R u93 Z1492 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z7528,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3762⟩,⟨⟨Z715,Z6136,Z715,Z715⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z6902 u16 16) u80 80),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7711 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4864 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z898 20),Z6196,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1823,(R (R Z7038 u16 16) u80 80),Z1823,Z1823⟩,⟨Z2787,(R Z7768 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z190 u84 84),Z5141,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1142,(R Z6376 u108 108),Z1142,Z1142⟩,⟨(R u103 Z2029 103),(R Z7355 u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R Z374 u16 16),(R (R Z5597 u27 27) u91 91),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1327,Z6562,Z1327,Z1327⟩,⟨(R Z2266 u60 60),(R (R (R Z7461 u16 16) u80 80) u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3559⟩,⟨⟨Z542,(R Z6002 u108 108),Z542,Z542⟩,⟨(R u93 Z1529 93),Z6810,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2523 49),(R Z7590 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4960,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z988 u81 81) u91 91),Z6254,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨Z1840,(R Z7130 u108 108),Z1840,Z1840⟩,⟨(R u113 Z2921 113),(R Z7818 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u38 Z263 38),Z5228,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1179,(R Z6424 u108 108),Z1179,Z1179⟩,⟨(R u109 Z2121 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R Z403 u80 80),(R (R (R (R Z5668 u27 27) u56 56) u91 91) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1354,(R Z6638 u108 108),Z1354,Z1354⟩,⟨(R u109 Z2324 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3633⟩,⟨⟨Z574,Z6046,Z574,Z574⟩,⟨(R u93 Z1594 93),Z6834,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2556 113),Z7635,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5001 u27 27) u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1005 20),(R (R Z6300 u16 16) u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1870 u108 108),(R (R Z7199 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u124 Z2988 124)⟩,⟨⟨Z300,Z5436,Z300,Z300⟩,⟨(R u20 Z1202 20),Z6470,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2185 u108 108),(R (R Z7424 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3382⟩,⟨⟨Z475,Z5768,Z475,Z475⟩,⟨(R u29 Z1468 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2411 109),(R Z7505 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3715⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6090,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1656 u80 80),Z6858,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2605 113),Z7674,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4761⟩⟩,⟨⟨⟨Z139,Z5072,Z139,Z139⟩,⟨Z1108,(R (R Z6332 u16 16) u80 80),Z1108,Z1108⟩,⟨(R (R u38 Z1950 38) u46 46),(R (R Z7294 u16 16) u80 80),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u103 Z342 103),(R (R Z5517 u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1250 u84 84) u120 120),Z6518,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z2238 u108 108),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3456⟩,⟨⟨Z502,Z5968,Z502,Z502⟩,⟨(R u93 Z1496 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7551 u64 64) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3767⟩,⟨⟨(R Z721 u80 80),Z6152,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6936 u16 16) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2713 113),(R Z7726 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4814 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4894 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z6210,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1827,(R (R Z7074 u16 16) u80 80),Z1827,Z1827⟩,⟨(R Z2813 u39 39),(R Z7775 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z194,Z5150,Z194,Z194⟩,⟨Z1146,Z6392,Z1146,Z1146⟩,⟨(R u38 Z2045 38),(R Z7370 u108 108),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z380,Z5607,Z380,Z380⟩,⟨Z1335,(R Z6576 u108 108),Z1335,Z1335⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z7465 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3570⟩,⟨⟨Z551,Z6012,Z551,Z551⟩,⟨(R Z1552 u126 126),Z6815,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2527 49),(R Z7598 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4967 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z993 20),Z6272,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1848,Z7158,Z1848,Z1848⟩,⟨Z2942,(R (R Z7832 u64 64) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z276,(R (R (R (R Z5254 u27 27) u56 56) u91 91) u120 120),Z276,Z276⟩,⟨Z1183,Z6436,Z1183,Z1183⟩,⟨Z2139,(R (R Z7411 u16 16) u80 80),Z2139,Z2139⟩,Z3320⟩,⟨⟨(R u1 Z408 1),(R (R Z5692 u27 27) u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,Z6658,Z1358,Z1358⟩,⟨(R u109 Z2356 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3642⟩,⟨⟨Z581,Z6056,Z581,Z581⟩,⟨(R Z1627 u16 16),Z6840,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2576 49),Z7644,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4738⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5014,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1009 20),(R (R Z6308 u16 16) u80 80),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7227,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z3020 u60 60)⟩,⟨⟨Z317,(R (R Z5453 u27 27) u91 91),Z317,Z317⟩,⟨(R u20 Z1207 20),Z6484,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2189,(R (R Z7428 u16 16) u80 80),Z2189,Z2189⟩,Z3392⟩,⟨⟨Z486,(R (R Z5785 u56 56) u120 120),Z486,Z486⟩,⟨(R u93 Z1484 93),(R Z6763 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),Z7516,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3730⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6108,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u38 Z1723 38),(R Z6867 u108 108),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2615 113),Z7692,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4771⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5101,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1122,(R (R Z6340 u16 16) u80 80),Z1122,Z1122⟩,⟨(R u103 Z2010 103),(R (R Z7299 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u124 Z3089 124)⟩,⟨⟨Z347,(R (R (R (R Z5528 u27 27) u56 56) u91 91) u120 120),Z347,Z347⟩,⟨(R (R Z1278 u17 17) u27 27),(R Z6532 u64 64),(R (R Z1278 u17 17) u27 27),(R (R Z1278 u17 17) u27 27)⟩,⟨Z2243,(R (R Z7447 u16 16) u80 80),Z2243,Z2243⟩,Z3464⟩,⟨⟨Z506,Z5976,Z506,Z506⟩,⟨Z1500,(R (R Z6788 u16 16) u80 80),Z1500,Z1500⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7560 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3799⟩,⟨⟨(R Z747 u16 16),Z6170,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1796 103),(R (R Z6944 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2731,Z7736,Z2731,Z2731⟩,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4911,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z934 u81 81),Z6224,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1831,(R Z7088 u108 108),Z1831,Z1831⟩,⟨(R u103 Z2832 103),Z7782,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5179 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1152,Z6406,Z1152,Z1152⟩,⟨(R u103 Z2065 103),Z7383,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3242⟩,⟨⟨Z389,Z5637,Z389,Z389⟩,⟨Z1344,Z6586,Z1344,Z1344⟩,⟨(R u109 Z2316 109),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3613⟩,⟨⟨(R Z561 u91 91),Z6022,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1557 29),Z6821,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2532 49),(R Z7611 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4980,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z997 20),Z6284,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1856,(R Z7187 u64 64),Z1856,Z1856⟩,(R u62 Z2963 62)⟩,⟨⟨Z287,(R (R Z5294 u56 56) u120 120),Z287,Z287⟩,⟨Z1194,(R Z6448 u64 64),Z1194,Z1194⟩,⟨Z2156,(R (R Z7415 u16 16) u80 80),Z2156,Z2156⟩,Z3325⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5704 u27 27) u56 56) u91 91) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1425,(R Z6670 u64 64),Z1425,Z1425⟩,⟨(R u45 Z2383 45),Z7490,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3649⟩,⟨⟨Z594,Z6066,Z594,Z594⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6847 u64 64),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2586 49),(R Z7653 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4744⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5041,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u38 Z1931 38),(R Z7241 u108 108),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u103 Z330 103),Z5463,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1215,Z6494,Z1215,Z1215⟩,⟨Z2199,(R (R (R Z7433 u16 16) u64 64) u80 80),Z2199,Z2199⟩,Z3399⟩,⟨⟨Z492,(R (R Z5849 u56 56) u120 120),Z492,Z492⟩,⟨(R u93 Z1488 93),(R Z6772 u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,Z7522,Z2435,Z2435⟩,Z3758⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z6126,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1753,(R Z6877 u64 64),Z1753,Z1753⟩,⟨(R u20 Z2644 20),Z7699,(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z4777⟩⟩,⟨⟨⟨Z174,Z5116,Z174,Z174⟩,⟨Z1133,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1133,Z1133⟩,⟨(R u103 Z2020 103),(R (R Z7304 u16 16) u80 80),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z357,Z5541,Z357,Z357⟩,⟨(R (R Z1304 u81 81) u91 91),(R Z6542 u108 108),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨Z2249,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2249,Z2249⟩,Z3500⟩,⟨⟨Z510,Z5984,Z510,Z510⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6796,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2506 113),(R Z7571 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3823⟩,⟨⟨(R Z771 u80 80),Z6178,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z1808 103),Z6976,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u62 (R u38 Z2751 38) 62),Z7743,(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩,(R (R Z4838 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4852,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z883,Z6190,Z883,Z883⟩,⟨Z1820,(R (R Z7021 u64 64) u108 108),Z1820,Z1820⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z7753 u64 64) u108 108),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z185,(R (R Z5132 u27 27) u91 91),Z185,Z185⟩,⟨Z1139,Z6364,Z1139,Z1139⟩,⟨(R u103 Z2026 103),Z7344,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z366,(R (R Z5583 u56 56) u120 120),Z366,Z366⟩,⟨Z1321,Z6556,Z1321,Z1321⟩,⟨Z2260,(R (R Z7458 u16 16) u80 80),Z2260,Z2260⟩,Z3528⟩,⟨⟨Z534,Z5994,Z534,Z534⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6806,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2515 113),Z7583,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4936,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z984 u81 81) u84 84) u91 91),Z6244,(R (R (R Z984 u81 81) u84 84) u91 91),(R (R (R Z984 u81 81) u84 84) u91 91)⟩,⟨Z1836,Z7120,Z1836,Z1836⟩,⟨(R u49 Z2902 49),(R (R Z7802 u64 64) u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z5218 u56 56) u120 120),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1167,Z6416,Z1167,Z1167⟩,⟨(R u109 Z2110 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z400 u80 80),(R (R Z5656 u27 27) u91 91),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1350,Z6606,Z1350,Z1350⟩,⟨(R u109 Z2321 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3619⟩,⟨⟨Z567,Z6034,Z567,Z567⟩,⟨(R u93 Z1582 93),Z6831,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),Z7624,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4995 u27 27) u91 91),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1002 20),(R (R Z6294 u16 16) u80 80),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1866 u108 108),(R (R Z7194 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2982⟩,⟨⟨(R Z297 u102 102),Z5420,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1199,Z6460,Z1199,Z1199⟩,⟨Z2182,(R (R Z7421 u16 16) u80 80),Z2182,Z2182⟩,Z3352⟩,⟨⟨Z459,Z5742,Z459,Z459⟩,⟨(R u124 Z1455 124),(R Z6708 u64 64),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2398 45),Z7498,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3679⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6082,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1653 u80 80),(R Z6855 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2602 113),(R Z7667 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4755⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5061 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1091 u81 81),(R (R Z6326 u16 16) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u38 Z1943 38),(R Z7282 u64 64),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R Z3051 u91 91)⟩,⟨⟨(R u103 Z335 103),(R (R Z5499 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1241,Z6510,Z1241,Z1241⟩,⟨Z2235,(R (R Z7438 u16 16) u80 80),Z2235,Z2235⟩,Z3451⟩,⟨⟨Z499,Z5962,Z499,Z499⟩,⟨(R u93 Z1493 93),(R (R Z6781 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z7530 u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3763⟩,⟨⟨(R Z718 u80 80),(R Z6142 u108 108),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1762 u97 97),(R Z6925 u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2681,(R Z7713 u108 108),Z2681,Z2681⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4885 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z908 u17 17),Z6198,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1824,(R (R Z7070 u16 16) u80 80),Z1824,Z1824⟩,⟨Z2802,(R Z7769 u108 108),Z2802,Z2802⟩⟩,⟨⟨(R Z191 u84 84),Z5142,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1143,Z6378,Z1143,Z1143⟩,⟨Z2030,(R Z7361 u64 64),Z2030,Z2030⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R Z377 u16 16),Z5598,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1328,Z6564,Z1328,Z1328⟩,⟨(R Z2268 u60 60),(R (R Z7462 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3560⟩,⟨⟨Z543,(R Z6004 u108 108),Z543,Z543⟩,⟨(R u93 Z1531 93),(R Z6811 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z7591,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4962 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z990 20),Z6256,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1843,(R Z7138 u108 108),Z1843,Z1843⟩,⟨(R u113 Z2933 113),(R (R Z7822 u64 64) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u38 Z265 38),(R (R Z5231 u56 56) u120 120),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1180,Z6426,Z1180,Z1180⟩,⟨(R u109 Z2122 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3317⟩,⟨⟨(R Z404 u80 80),(R (R Z5671 u27 27) u91 91),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1355,(R Z6642 u108 108),Z1355,Z1355⟩,⟨(R u109 Z2325 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3637⟩,⟨⟨Z575,Z6050,Z575,Z575⟩,⟨(R u93 Z1595 93),Z6836,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2557 113),(R Z7636 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5005,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1006 20),(R (R Z6302 u16 16) u80 80),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1871,(R (R Z7200 u16 16) u80 80),Z1871,Z1871⟩,(R Z2997 u126 126)⟩,⟨⟨Z302,(R (R Z5439 u56 56) u120 120),Z302,Z302⟩,⟨Z1203,Z6472,Z1203,Z1203⟩,⟨(R Z2186 u108 108),(R (R Z7425 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3385⟩,⟨⟨Z477,(R (R Z5770 u56 56) u120 120),Z477,Z477⟩,⟨(R u29 Z1473 29),(R Z6747 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2412 109),Z7506,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3725⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6094,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1657 u80 80),(R Z6862 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2612 113),Z7676,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4764 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z5091,Z141,Z141⟩,⟨Z1111,(R (R Z6334 u16 16) u80 80),Z1111,Z1111⟩,⟨(R u103 Z2004 103),(R (R Z7296 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u103 Z344 103),(R (R Z5521 u27 27) u91 91),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1251 u120 120),Z6520,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2239 u108 108),(R (R Z7444 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3458⟩,⟨⟨Z503,(R (R Z5970 u16 16) u80 80),Z503,Z503⟩,⟨(R u93 Z1497 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7552,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3773⟩,⟨⟨Z722,Z6154,Z722,Z722⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z6938 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2714 113),(R Z7731 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4815⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4900 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z931 u81 81) u84 84),Z6212,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1828,(R (R (R Z7075 u16 16) u80 80) u108 108),Z1828,Z1828⟩,⟨(R u103 Z2827 103),(R Z7776 u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z5153 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1147,(R Z6398 u64 64),Z1147,Z1147⟩,⟨Z2048,(R Z7376 u64 64),Z2048,Z2048⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z382,Z5610,Z382,Z382⟩,⟨Z1336,Z6578,Z1336,Z1336⟩,⟨(R u109 Z2313 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3589⟩,⟨⟨Z556,Z6014,Z556,Z556⟩,⟨Z1553,(R Z6817 u64 64),Z1553,Z1553⟩,⟨(R u49 Z2528 49),(R Z7605 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4972,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z994 20),Z6276,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1850,(R Z7162 u64 64),Z1850,Z1850⟩,⟨Z2946,Z7834,Z2946,Z2946⟩⟩,⟨⟨Z281,(R (R Z5257 u27 27) u91 91),Z281,Z281⟩,⟨Z1190,Z6440,Z1190,Z1190⟩,⟨Z2150,(R (R Z7412 u16 16) u80 80),Z2150,Z2150⟩,Z3321⟩,⟨⟨(R u1 Z420 1),(R (R (R (R Z5694 u27 27) u56 56) u91 91) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1359,Z6664,Z1359,Z1359⟩,⟨(R u109 Z2359 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3644⟩,⟨⟨Z585,Z6058,Z585,Z585⟩,⟨(R Z1628 u64 64),(R Z6841 u108 108),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2577 49),(R Z7645 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R Z4739 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5017 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1010 20),(R (R Z6310 u16 16) u80 80),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7230,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R Z3022 u27 27) u60 60)⟩,⟨⟨(R Z323 u39 39),Z5457,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1209,Z6488,Z1209,Z1209⟩,⟨Z2193,(R (R Z7429 u16 16) u80 80),Z2193,Z2193⟩,Z3393⟩,⟨⟨Z488,(R (R Z5839 u56 56) u120 120),Z488,Z488⟩,⟨(R u93 Z1485 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7517,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3733⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6110 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u38 Z1724 38),(R (R Z6868 u64 64) u108 108),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2616 113),Z7694,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4772 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5103 u27 27) u91 91),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1124,(R (R Z6342 u16 16) u80 80),Z1124,Z1124⟩,⟨(R u103 Z2013 103),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u124 Z3091 124)⟩,⟨⟨Z353,(R (R Z5531 u27 27) u91 91),Z353,Z353⟩,⟨(R u93 Z1286 93),Z6534,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2244,(R (R Z7448 u16 16) u80 80),Z2244,Z2244⟩,Z3465⟩,⟨⟨Z507,Z5978,Z507,Z507⟩,⟨(R u29 Z1501 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),Z7567,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3818⟩,⟨⟨(R Z748 u16 16),Z6172,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1797 103),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2734,(R Z7740 u64 64),Z2734,Z2734⟩,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4915,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z6226,Z936,Z936⟩,⟨Z1832,Z7099,Z1832,Z1832⟩,⟨(R u103 Z2833 103),(R Z7786 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z232 65),Z5182,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,Z6408,Z1154,Z1154⟩,⟨Z2074,(R Z7387 u64 64),Z2074,Z2074⟩,Z3258⟩,⟨⟨Z391,(R (R Z5639 u56 56) u120 120),Z391,Z391⟩,⟨Z1345,Z6588,Z1345,Z1345⟩,⟨(R u109 Z2317 109),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3614⟩,⟨⟨(R Z562 u91 91),Z6024,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1567 29),(R Z6822 u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),(R Z7612 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4981,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z998 20),Z6286,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1857,(R (R Z7189 u16 16) u80 80),Z1857,Z1857⟩,(R u62 Z2965 62)⟩,⟨⟨Z290,Z5297,Z290,Z290⟩,⟨Z1195,Z6450,Z1195,Z1195⟩,⟨(R Z2159 u46 46),(R (R (R Z7416 u16 16) u80 80) u108 108),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3326⟩,⟨⟨(R u65 Z441 65),(R (R Z5713 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1427 20),(R Z6672 u64 64),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2385 45),Z7491,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3651⟩,⟨⟨Z599,Z6068,Z599,Z599⟩,⟨(R (R Z1632 u16 16) u64 64),Z6848,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2587 49),Z7654,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5043 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z1934 38),Z7242,(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u124 Z3028 124)⟩,⟨⟨Z331,(R (R Z5469 u56 56) u120 120),Z331,Z331⟩,⟨(R u20 Z1218 20),Z6496,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2205,(R (R Z7434 u16 16) u80 80),Z2205,Z2205⟩,Z3417⟩,⟨⟨Z495,(R (R Z5859 u56 56) u120 120),Z495,Z495⟩,⟨(R u93 Z1489 93),Z6774,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z7524 u108 108),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3759⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z6130,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1754,(R Z6882 u64 64),Z1754,Z1754⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7704 u64 64),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨Z176,Z5117,Z176,Z176⟩,⟨Z1134,Z6350,Z1134,Z1134⟩,⟨(R u103 Z2021 103),(R (R Z7305 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z359,(R (R Z5547 u56 56) u120 120),Z359,Z359⟩,⟨Z1307,(R Z6544 u108 108),Z1307,Z1307⟩,⟨Z2251,(R (R Z7453 u16 16) u80 80),Z2251,Z2251⟩,Z3501⟩,⟨⟨Z511,Z5986,Z511,Z511⟩,⟨(R u29 Z1506 29),(R Z6799 u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),Z7572,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3825⟩,⟨⟨(R Z772 u80 80),Z6182,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z1809 103),(R Z6991 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 (R u38 Z2754 38) 62),(R Z7747 u64 64),(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩,(R (R Z4839 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4855 u56 56) u120 120),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z894 20),Z6192,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1821,Z7022,Z1821,Z1821⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7758 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z188 u84 84),(R (R (R (R Z5134 u27 27) u56 56) u91 91) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1140,Z6366,Z1140,Z1140⟩,⟨(R u103 Z2027 103),Z7345,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z369,(R (R Z5587 u27 27) u91 91),Z369,Z369⟩,⟨Z1322,Z6558,Z1322,Z1322⟩,⟨(R Z2263 u60 60),(R (R Z7459 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3531⟩,⟨⟨(R Z536 u27 27),Z5996,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1527 93),Z6807,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7585,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4954 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z6246,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1837,(R Z7121 u108 108),Z1837,Z1837⟩,⟨(R u49 Z2907 49),Z7803,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z261,Z5221,Z261,Z261⟩,⟨Z1175,Z6418,Z1175,Z1175⟩,⟨(R u109 Z2115 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z401 u80 80),(R (R (R (R Z5659 u27 27) u56 56) u91 91) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1351,(R Z6630 u108 108),Z1351,Z1351⟩,⟨(R u109 Z2322 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3620⟩,⟨⟨Z569,Z6036,Z569,Z569⟩,⟨(R u93 Z1583 93),(R Z6832 u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2554 113),(R Z7626 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4996 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1003 20),(R (R Z6296 u16 16) u80 80),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1868 u108 108),(R (R (R Z7195 u16 16) u80 80) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z298 u102 102),(R (R Z5427 u56 56) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1200,(R Z6466 u108 108),Z1200,Z1200⟩,⟨(R Z2183 u108 108),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3355⟩,⟨⟨Z471,(R (R Z5743 u56 56) u120 120),Z471,Z471⟩,⟨(R u124 Z1458 124),(R (R Z6716 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2409 109),(R Z7500 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3706⟩,⟨⟨(R Z615 u108 108),Z6084,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1654,(R Z6856 u108 108),Z1654,Z1654⟩,⟨(R u113 Z2603 113),(R (R Z7672 u64 64) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4756 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5063,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,(R (R Z6328 u16 16) u80 80),Z1095,Z1095⟩,⟨(R (R u38 Z1946 38) u46 46),Z7284,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u103 Z336 103),(R (R Z5505 u56 56) u120 120),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1248 u84 84),Z6512,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R Z2236 u108 108),(R (R Z7439 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3452⟩,⟨⟨Z500,Z5964,Z500,Z500⟩,⟨(R u93 Z1494 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2475,(R Z7546 u108 108),Z2475,Z2475⟩,Z3764⟩,⟨⟨(R Z719 u80 80),Z6146,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z6934 u16 16) u80 80),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2682 49),(R (R Z7717 u64 64) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4888,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,Z6200,Z926,Z926⟩,⟨Z1825,(R (R Z7071 u16 16) u80 80),Z1825,Z1825⟩,⟨Z2805,Z7770,Z2805,Z2805⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z5144 u56 56) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1144,Z6382,Z1144,Z1144⟩,⟨(R u38 Z2041 38),(R Z7363 u108 108),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨(R Z378 u16 16),Z5601,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1330,(R Z6568 u64 64),Z1330,Z1330⟩,⟨(R u45 Z2302 45),(R (R Z7463 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3561⟩,⟨⟨Z545,Z6006,Z545,Z545⟩,⟨(R u93 Z1532 93),Z6812,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),Z7592,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4965,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z991 20),(R Z6266 u108 108),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1845,(R Z7145 u108 108),Z1845,Z1845⟩,⟨(R u113 Z2934 113),(R Z7824 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u38 Z267 38),Z5234,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1181,Z6428,Z1181,Z1181⟩,⟨(R u109 Z2128 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3318⟩,⟨⟨(R Z405 u80 80),(R (R Z5687 u27 27) u91 91),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1356,(R (R Z6650 u64 64) u108 108),Z1356,Z1356⟩,⟨(R u109 Z2326 109),(R (R Z7484 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3639⟩,⟨⟨Z579,Z6052,Z579,Z579⟩,⟨(R Z1604 u91 91),(R Z6838 u64 64),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u113 Z2558 113),Z7637,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4733⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5008 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1007 20),(R (R Z6304 u16 16) u80 80),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u45 (R u38 Z1879 38) 45),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,Z2999⟩,⟨⟨Z305,(R (R Z5443 u27 27) u91 91),Z305,Z305⟩,⟨Z1204,Z6476,Z1204,Z1204⟩,⟨Z2187,(R (R Z7426 u16 16) u80 80),Z2187,Z2187⟩,Z3388⟩,⟨⟨Z478,(R (R Z5775 u56 56) u120 120),Z478,Z478⟩,⟨(R u29 Z1474 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7512,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3726⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6098 u64 64),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1658 u80 80),(R Z6863 u108 108),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2613 113),Z7688,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4767⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5096,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1114,(R (R Z6336 u16 16) u80 80),Z1114,Z1114⟩,⟨(R u103 Z2008 103),(R (R Z7297 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u103 Z345 103),(R (R Z5522 u27 27) u91 91),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1252 u84 84) u120 120),Z6524,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R Z2240 u108 108),(R (R Z7445 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3460⟩,⟨⟨Z504,(R (R Z5972 u16 16) u80 80),Z504,Z504⟩,⟨(R u93 Z1498 93),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2485 u80 80),(R Z7556 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3793⟩,⟨⟨(R Z745 u16 16),Z6156,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R (R Z6939 u16 16) u80 80) u108 108),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2719 113),Z7733,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4822 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4909 u27 27) u91 91),Z35,Z35⟩,⟨(R (R Z932 u81 81) u84 84),Z6216,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1829,(R (R Z7080 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u103 Z2829 103),(R Z7777 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5174 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,Z6402,Z1148,Z1148⟩,⟨(R u103 Z2061 103),(R Z7378 u108 108),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z385,(R (R Z5613 u56 56) u120 120),Z385,Z385⟩,⟨Z1341,Z6580,Z1341,Z1341⟩,⟨(R u109 Z2314 109),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3591⟩,⟨⟨(R Z559 u91 91),Z6018,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1555 29),Z6818,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),Z7606,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4975 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z995 20),Z6278,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1851,(R (R Z7173 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u62 Z2952 62),(R Z7841 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z284,(R (R Z5264 u56 56) u120 120),Z284,Z284⟩,⟨Z1191,Z6444,Z1191,Z1191⟩,⟨Z2151,(R (R Z7413 u16 16) u80 80),Z2151,Z2151⟩,Z3323⟩,⟨⟨(R u1 Z421 1),(R (R Z5697 u27 27) u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1413,Z6666,Z1413,Z1413⟩,⟨(R u109 Z2362 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3645⟩,⟨⟨(R Z588 u16 16),Z6060,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6842,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2578 49),Z7646,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4740⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5036,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1011 20),(R (R Z6312 u16 16) u80 80),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u109 Z1917 109),Z7238,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨Z328,Z5458,Z328,Z328⟩,⟨(R u20 Z1212 20),(R Z6490 u64 64),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2197,(R (R Z7430 u16 16) u80 80),Z2197,Z2197⟩,Z3395⟩,⟨⟨Z489,Z5842,Z489,Z489⟩,⟨(R u93 Z1486 93),Z6770,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7519,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3741⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6114,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u38 Z1725 38),Z6869,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2617 113),(R Z7696 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4773⟩⟩,⟨⟨⟨Z163,(R (R Z5111 u56 56) u120 120),Z163,Z163⟩,⟨Z1128,(R (R Z6344 u16 16) u80 80),Z1128,Z1128⟩,⟨(R u103 Z2015 103),(R (R Z7301 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u124 Z3093 124)⟩,⟨⟨Z354,Z5537,Z354,Z354⟩,⟨(R u93 Z1287 93),Z6536,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2246,(R (R Z7450 u16 16) u80 80),Z2246,Z2246⟩,Z3467⟩,⟨⟨Z508,Z5980,Z508,Z508⟩,⟨(R u29 Z1502 29),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2496 49),Z7568,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3820⟩,⟨⟨Z750,(R (R Z6174 u16 16) u80 80),Z750,Z750⟩,⟨(R u103 Z1798 103),(R Z6958 u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u62 (R u38 Z2742 38) 62),(R Z7741 u108 108),(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩,(R (R Z4834 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4917 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z962 u17 17) u27 27),(R Z6232 u64 64),(R (R Z962 u17 17) u27 27),(R (R Z962 u17 17) u27 27)⟩,⟨Z1833,(R Z7100 u108 108),Z1833,Z1833⟩,⟨(R Z2835 u120 120),(R Z7796 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5183 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1155,Z6410,Z1155,Z1155⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z7398 u16 16) u80 80),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3260⟩,⟨⟨Z392,Z5642,Z392,Z392⟩,⟨Z1347,Z6592,Z1347,Z1347⟩,⟨(R u109 Z2318 109),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3615⟩,⟨⟨(R Z563 u91 91),(R Z6026 u64 64),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1568 29),Z6823,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2550 113),(R (R Z7617 u64 64) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4987 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z999 20),Z6288,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1860,(R (R Z7190 u16 16) u80 80),Z1860,Z1860⟩,(R Z2970 u60 60)⟩,⟨⟨Z294,(R (R Z5299 u56 56) u120 120),Z294,Z294⟩,⟨Z1196,Z6452,Z1196,Z1196⟩,⟨(R Z2161 u46 46),(R (R Z7417 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3337⟩,⟨⟨(R u65 Z446 65),(R (R Z5734 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1430 20),Z6680,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2386 45),(R Z7494 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3656⟩,⟨⟨Z605,(R Z6074 u108 108),Z605,Z605⟩,⟨Z1637,(R Z6849 u108 108),Z1637,Z1637⟩,⟨(R u49 Z2589 49),(R Z7660 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R Z4747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5047 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),(R (R Z6320 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z1936 38),Z7243,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u124 Z3030 124)⟩,⟨⟨Z332,(R (R Z5490 u56 56) u120 120),Z332,Z332⟩,⟨Z1229,Z6500,Z1229,Z1229⟩,⟨Z2209,(R (R Z7435 u16 16) u80 80),Z2209,Z2209⟩,Z3424⟩,⟨⟨Z496,Z5954,Z496,Z496⟩,⟨(R u93 Z1490 93),(R Z6778 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z7525,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3760⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z6132,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z6883 u64 64),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u124 Z2662 124),(R Z7705 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z4783⟩⟩,⟨⟨⟨Z178,(R (R Z5123 u56 56) u120 120),Z178,Z178⟩,⟨Z1135,Z6354,Z1135,Z1135⟩,⟨(R u103 Z2022 103),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z360,Z5566,Z360,Z360⟩,⟨Z1310,Z6546,Z1310,Z1310⟩,⟨Z2253,(R (R (R Z7454 u16 16) u80 80) u108 108),Z2253,Z2253⟩,Z3505⟩,⟨⟨Z512,Z5988,Z512,Z512⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6801,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2508 113),Z7578,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3830⟩,⟨⟨(R Z773 u80 80),Z6184,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1815 u97 97),(R Z6994 u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7748 u108 108),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩,(R (R Z4842 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z897 20),Z6194,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1822,(R Z7026 u64 64),Z1822,Z1822⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7760,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z189,(R (R Z5137 u27 27) u91 91),Z189,Z189⟩,⟨Z1141,(R Z6374 u108 108),Z1141,Z1141⟩,⟨(R u103 Z2028 103),Z7348,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z372,(R (R (R (R Z5594 u27 27) u56 56) u91 91) u120 120),Z372,Z372⟩,⟨Z1323,Z6560,Z1323,Z1323⟩,⟨(R Z2265 u60 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3555⟩,⟨⟨Z539,Z5998,Z539,Z539⟩,⟨(R u93 Z1528 93),Z6808,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,(R Z7587 u64 64),Z2522,Z2522⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4955,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z986 u81 81) u84 84) u91 91),Z6248,(R (R (R Z986 u81 81) u84 84) u91 91),(R (R (R Z986 u81 81) u84 84) u91 91)⟩,⟨Z1838,(R Z7127 u64 64),Z1838,Z1838⟩,⟨(R u49 Z2908 49),(R Z7807 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u38 Z262 38),Z5224,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1178,(R Z6422 u108 108),Z1178,Z1178⟩,⟨(R u109 Z2116 109),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z402,(R (R Z5662 u27 27) u91 91),Z402,Z402⟩,⟨Z1353,(R Z6632 u108 108),Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R (R Z7480 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3632⟩,⟨⟨Z573,(R (R Z6042 u16 16) u80 80),Z573,Z573⟩,⟨(R u93 Z1593 93),Z6833,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),Z7633,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z4998 u27 27) u56 56) u91 91) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1004 20),(R (R Z6298 u16 16) u80 80),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1869 u108 108),(R (R Z7197 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z299 u102 102),Z5432,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1201,(R Z6468 u108 108),Z1201,Z1201⟩,⟨(R Z2184 u108 108),(R (R Z7423 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3359⟩,⟨⟨Z472,(R (R Z5749 u56 56) u120 120),Z472,Z472⟩,⟨(R (R Z1460 u84 84) u91 91),(R Z6730 u64 64),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7501,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3710⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6086,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1655 u80 80),Z6857,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2604 113),Z7673,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4757⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5069 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,(R (R Z6330 u16 16) u80 80),Z1107,Z1107⟩,⟨(R (R u38 Z1948 38) u46 46),(R (R Z7293 u16 16) u80 80),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u103 Z341 103),Z5514,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1249 u84 84) u120 120),Z6516,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z2237 u108 108),(R (R Z7442 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3454⟩,⟨⟨Z501,Z5966,Z501,Z501⟩,⟨(R u93 Z1495 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2482 u108 108),(R Z7547 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3765⟩,⟨⟨(R Z720 u80 80),Z6148,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1765,(R (R Z6935 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2708 113),Z7724,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4809 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4890 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,(R Z6206 u108 108),Z927,Z927⟩,⟨Z1826,(R (R Z7072 u16 16) u80 80),Z1826,Z1826⟩,⟨(R (R Z2810 u39 39) u56 56),Z7771,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z193 u84 84),Z5147,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1145,Z6386,Z1145,Z1145⟩,⟨(R u38 Z2043 38),(R Z7369 u64 64),(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z3211⟩,⟨⟨(R Z379 u16 16),(R (R Z5604 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1333,Z6572,Z1333,Z1333⟩,⟨(R u45 Z2303 45),(R (R Z7464 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3566⟩,⟨⟨Z547,Z6008,Z547,Z547⟩,⟨(R u93 Z1534 93),Z6813,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2526 49),Z7594,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4966,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z992 20),Z6270,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1847,(R (R Z7157 u64 64) u108 108),Z1847,Z1847⟩,⟨(R u113 Z2939 113),(R (R Z7829 u64 64) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z275,(R (R Z5243 u56 56) u120 120),Z275,Z275⟩,⟨Z1182,Z6432,Z1182,Z1182⟩,⟨Z2136,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2136,Z2136⟩,Z3319⟩,⟨⟨Z406,(R (R (R (R Z5689 u27 27) u56 56) u91 91) u120 120),Z406,Z406⟩,⟨Z1357,Z6656,Z1357,Z1357⟩,⟨(R u109 Z2328 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3641⟩,⟨⟨Z580,Z6054,Z580,Z580⟩,⟨Z1606,Z6839,Z1606,Z1606⟩,⟨Z2575,Z7643,Z2575,Z2575⟩,Z4734⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5011,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1008 20),(R (R Z6306 u16 16) u80 80),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u45 (R u38 Z1880 38) 45),Z7210,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,Z3011⟩,⟨⟨Z308,(R (R (R (R Z5450 u27 27) u56 56) u91 91) u120 120),Z308,Z308⟩,⟨(R u20 Z1206 20),Z6480,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z2188 u108 108),(R (R (R Z7427 u16 16) u80 80) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3390⟩,⟨⟨Z483,(R (R Z5779 u56 56) u120 120),Z483,Z483⟩,⟨(R (R u29 Z1483 29) u61 61),Z6761,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2420 109),(R Z7515 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3729⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6102,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1712,(R Z6864 u108 108),Z1712,Z1712⟩,⟨(R u113 Z2614 113),(R Z7690 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4770⟩⟩,⟨⟨⟨Z159,(R (R Z5098 u56 56) u120 120),Z159,Z159⟩,⟨Z1119,(R (R Z6338 u16 16) u80 80),Z1119,Z1119⟩,⟨(R u103 Z2009 103),(R (R Z7298 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u103 Z346 103),(R (R Z5525 u27 27) u91 91),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1253 u84 84) u120 120),Z6528,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2241,(R (R (R Z7446 u16 16) u80 80) u108 108),Z2241,Z2241⟩,Z3462⟩,⟨⟨Z505,Z5974,Z505,Z505⟩,⟨(R u93 Z1499 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7558,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3794⟩,⟨⟨(R Z746 u16 16),Z6158,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1789 u33 33),(R (R Z6941 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2720 113),(R Z7734 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4910,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z6222,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1830,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1830,Z1830⟩,⟨(R u103 Z2830 103),(R (R Z7781 u64 64) u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z226 65),Z5177,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1151,Z6404,Z1151,Z1151⟩,⟨(R u103 Z2063 103),(R (R Z7382 u64 64) u108 108),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R Z3237 u61 61)⟩,⟨⟨Z386,(R (R Z5634 u56 56) u120 120),Z386,Z386⟩,⟨Z1342,Z6584,Z1342,Z1342⟩,⟨(R u109 Z2315 109),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3596⟩,⟨⟨Z560,Z6020,Z560,Z560⟩,⟨(R u29 Z1556 29),Z6820,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),Z7607,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4978,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z996 20),Z6282,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1854,Z7183,Z1854,Z1854⟩,⟨(R u62 Z2953 62),(R Z7842 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z285,(R (R Z5273 u56 56) u120 120),Z285,Z285⟩,⟨Z1193,(R Z6446 u64 64),Z1193,Z1193⟩,⟨Z2152,(R (R Z7414 u16 16) u80 80),Z2152,Z2152⟩,Z3324⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5698 u27 27) u56 56) u91 91) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1424 20),Z6668,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R Z2381 u102 102) u126 126),Z7489,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3647⟩,⟨⟨Z593,Z6062,Z593,Z593⟩,⟨(R (R Z1630 u16 16) u64 64),Z6843,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),Z7652,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4741⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5038 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u38 Z1927 38),Z7239,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R (R Z3024 u27 27) u60 60)⟩,⟨⟨Z329,(R (R Z5460 u56 56) u120 120),Z329,Z329⟩,⟨(R u20 Z1213 20),(R Z6492 u64 64),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2198,(R (R Z7432 u16 16) u80 80),Z2198,Z2198⟩,Z3397⟩,⟨⟨Z491,(R (R Z5843 u56 56) u120 120),Z491,Z491⟩,⟨(R u93 Z1487 93),Z6771,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2424 109),(R Z7521 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3756⟩,⟨⟨(R Z692 u16 16),Z6122,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1736 u33 33),(R Z6873 u64 64),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2628,(R Z7698 u108 108),Z2628,Z2628⟩,Z4774⟩⟩,⟨⟨⟨Z172,Z5114,Z172,Z172⟩,⟨Z1132,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1132,Z1132⟩,⟨(R u103 Z2016 103),(R (R Z7302 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u124 Z3096 124)⟩,⟨⟨Z356,(R (R Z5538 u56 56) u120 120),Z356,Z356⟩,⟨(R u93 Z1299 93),Z6540,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2247,(R (R Z7451 u16 16) u80 80),Z2247,Z2247⟩,Z3489⟩,⟨⟨Z509,Z5982,Z509,Z509⟩,⟨(R u29 Z1503 29),Z6794,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7570,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3821⟩,⟨⟨Z767,(R (R Z6176 u16 16) u80 80),Z767,Z767⟩,⟨Z1800,(R Z6970 u64 64),Z1800,Z1800⟩,⟨(R u38 Z2744 38),Z7742,(R u38 Z2744 38),(R u38 Z2744 38)⟩,Z4837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4923,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z981,(R (R Z6234 u16 16) u80 80),Z981,Z981⟩,⟨Z1834,(R Z7106 u64 64),Z1834,Z1834⟩,⟨(R u49 Z2895 49),(R Z7797 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z244,(R (R Z5189 u56 56) u120 120),Z244,Z244⟩,⟨Z1158,Z6412,Z1158,Z1158⟩,⟨(R u45 Z2084 45),(R (R Z7399 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3261⟩,⟨⟨Z395,(R (R Z5643 u56 56) u120 120),Z395,Z395⟩,⟨Z1348,(R Z6600 u64 64),Z1348,Z1348⟩,⟨(R u109 Z2319 109),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3617⟩,⟨⟨(R Z564 u91 91),(R Z6028 u64 64),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1569 29),Z6829,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2551 113),Z7618,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3878⟩⟩,⟨⟨⟨Z88,Z4990,Z88,Z88⟩,⟨(R u20 Z1000 20),(R Z6290 u64 64),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1863,(R (R Z7191 u16 16) u80 80),Z1863,Z1863⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z295 u102 102),Z5302,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1197,Z6456,Z1197,Z1197⟩,⟨Z2170,(R (R Z7418 u16 16) u80 80),Z2170,Z2170⟩,Z3339⟩,⟨⟨(R u65 Z447 65),Z5737,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1451,Z6692,Z1451,Z1451⟩,⟨(R u45 Z2394 45),Z7495,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3672⟩,⟨⟨(R Z612 u80 80),Z6078,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1641,Z6850,Z1641,Z1641⟩,⟨(R u49 Z2590 49),Z7661,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4750⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5053 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u38 Z1937 38),(R (R Z7277 u64 64) u108 108),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u103 Z333 103),(R (R Z5495 u56 56) u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1230,(R Z6506 u108 108),Z1230,Z1230⟩,⟨Z2230,(R (R Z7436 u16 16) u80 80),Z2230,Z2230⟩,Z3427⟩,⟨⟨Z497,Z5956,Z497,Z497⟩,⟨(R u93 Z1491 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z7526,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3761⟩,⟨⟨Z714,Z6134,Z714,Z714⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z6886 u16 16) u80 80),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u124 Z2668 124),Z7707,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4799⟩⟩,⟨⟨⟨Z180,(R (R Z5127 u27 27) u91 91),Z180,Z180⟩,⟨Z1137,Z6358,Z1137,Z1137⟩,⟨(R u103 Z2024 103),Z7315,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z363,(R (R Z5568 u56 56) u120 120),Z363,Z363⟩,⟨Z1311,Z6548,Z1311,Z1311⟩,⟨Z2255,(R (R Z7455 u16 16) u80 80),Z2255,Z2255⟩,Z3506⟩,⟨⟨Z513,Z5990,Z513,Z513⟩,⟨(R u29 Z1508 29),Z6803,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),(R Z7581 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3843⟩,⟨⟨(R Z774 u80 80),Z6186,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1818,(R Z7009 u108 108),Z1818,Z1818⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7749 u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,(R (R (R (R Z4845 u27 27) u56 56) u91 91) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27216 ok27216)
