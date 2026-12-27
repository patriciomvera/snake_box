import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s37483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 129751902421006) (lf 57349)) (node (lf 999903581552459926) (lf 548918) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 70922862583857) (lf 7379481350381815316524) (lf 70922862583857) (lf 70922862583857)) (node (lf 942181) (lf 1098963530759962638) (lf 942181) (lf 942181))) (node (node (lf 13355901063) (lf 3408215) (lf 11006902308) (lf 13355901063)) (node (lf 1400875) (lf 1144052854756982908) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1144009971320061998) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 747687708499165220) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080514063) (lf 92369916657680) (lf 8707908145663846449220) (lf 2080514063)) (node (lf 8781442908838841073806) (lf 774702702415675416) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 963875879145537600) (lf 5839167571) (lf 5839167571)) (node (lf 64329148440629) (lf 1098987171132375110) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 99516071190675) (lf 107214062026798) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953395353) (lf 109961766567966) (lf 12953395353) (lf 12953395353)) (node (lf 1549285556453179416) (lf 747682759421771784) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 115457101795695841518534718) (lf 8560081958509419560968) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597575) (lf 3244337) (lf 91269397528596) (lf 1597575)) (node (lf 10773348927598900822020) (lf 954873077803057219) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630403) (lf 864785691555921964) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1130517865612050452) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325703) (lf 3539297) (lf 11812208688) (lf 92919001325703)) (node (lf 59926672416781) (lf 864783497096069136) (lf 59926672416781) (lf 59926672416781)) (node (lf 936859236700815496) (lf 864790089602433076) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 936839992360697894) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206178758790) (lf 10939924496) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524493969) (lf 864774696439644184) (lf 97318524493969) (lf 97318524493969)) (node (lf 64327135158293) (lf 139650862661696) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443416757) (lf 1062977065811017832) (lf 16443416757) (lf 16443416757))) (node (node (lf 30238650327059) (lf 138549740724348) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056381) (lf 963864889532268588) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 1130537656016338952) (lf 2056415) (lf 2056415)) (node (lf 3285391) (lf 5460875833932270125068) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 8781532965983954173972) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 139648916504652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 954873085387358340) (lf 116559775957036) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906709733) (lf 936833944711200790) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793767399558) (lf 3482023) (lf 134154378182736) (lf 7379454317793767399558)) (node (lf 130304812884133) (lf 9371729694952907980816) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827885064449117683724) (lf 9371900851529957670964) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 138554371817700) (lf 1044931880975925296) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 114908697059469) (lf 954852741401444376) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308920467) (lf 9371909843336049639448) (lf 16308920467) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 15033172044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421719) (lf 1130538762373087342) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963857191877664902) (lf 11544059948) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389140541) (lf 1144013272673927220) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 891797947766325260) (lf 8389369933) (lf 8389369933)) (node (lf 3457291) (lf 107761535320076) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 7305703369191469744150) (lf 2617319431)) (node (lf 97318121824393) (lf 1135024764781297750) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 1144009971319881774) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 13288824902) (lf 7986864231) (lf 7986864231))) (node (node (lf 5167751181) (lf 3473789) (lf 792724802472640550) (lf 5167751181)) (node (lf 25841409253391) (lf 116557896908816) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879407054862) (lf 622646) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139654017663150) (lf 1071964473856475204) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10109185075051545919507) (lf 89620801306654) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 16443154597) (lf 95668115193886) (lf 16443154597) (lf 16443154597)) (node (lf 999917328870719638) (lf 139654889193596) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 8707538817509052563464) (lf 2072701) (lf 2072701))) (node (node (lf 6241296397) (lf 13087653934) (lf 6241296397) (lf 6241296397)) (node (lf 4362592303) (lf 116559507521612) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 738675560569667598) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 8781713105571002810380) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548871) (lf 3326247) (lf 7231916388498450808846) (lf 548871)) (node (lf 303139) (lf 105558217089088) (lf 303139) (lf 303139)) (node (lf 1441222253865320508) (lf 9297942734051098345516) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 942187) (lf 698140415546802196) (lf 942187) (lf 942187))) (node (node (lf 13745036271623) (lf 3293529) (lf 114360350015526) (lf 13745036271623)) (node (lf 11611234443) (lf 6420151563962208682000) (lf 11611234443) (lf 11611234443)) (node (lf 7047028745) (lf 9371900848231422787630) (lf 7047028745) (lf 7047028745)) (node (lf 1621353597059760200) (lf 1130512369127571492) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 87420906365067) (lf 783715955024183312) (lf 8707908146763358076998) (lf 87420906365067)) (node (lf 1450033) (lf 94568200896536) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1144019866924712000) (lf 14430150867) (lf 14430150867)) (node (lf 13724904574675183108148) (lf 108860242092102) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136316053) (lf 109962437656643) (lf 117110136316053) (lf 117110136316053)) (node (lf 105565197238424) (lf 116558836432926) (lf 105565197238424) (lf 105565197238424)) (node (lf 761931) (lf 882790748243132424) (lf 761931) (lf 761931)) (node (lf 1148555359906676926) (lf 8560172030501967134728) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1335443) (lf 3424565) (lf 114359142055956) (lf 1335443)) (node (lf 99517145063557) (lf 1144024264971190339) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412161093) (lf 105564659515436) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 1130533258775068692) (lf 1597603) (lf 1597603))) (node (node (lf 92918464454789) (lf 3309923) (lf 129755526299716) (lf 92918464454789)) (node (lf 90673421238059478307651620) (lf 11275468816) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249731208) (lf 9371810779537410097204) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943819) (lf 1130533259983028262) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854089) (lf 1134986279256612880) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766673) (lf 7822320290746845429784) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327135043605) (lf 9298113886230101524552) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 1099005862830047336) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84023517546404981246148614) (lf 810742501865848876) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056383) (lf 810743601713020974) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 698139315498287116) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 5534689831825006821388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 91269531746326) (lf 11074084997)) (node (lf 127005338443943) (lf 963886881576763476) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 9371909854331165917228) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1130534358420930582) (lf 16443613413) (lf 16443613413))) (node (node (lf 9814001136676590682123) (lf 3277173) (lf 135255500439656) (lf 9814001136676590682123)) (node (lf 8707655931444491223180) (lf 98965710602256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747531) (lf 138550545711156) (lf 7449747531) (lf 7449747531)) (node (lf 1135037413930598572) (lf 1071953478740197424) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 97316510998665) (lf 10939990040) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412517) (lf 139648178307096) (lf 64324987412517) (lf 64324987412517)) (node (lf 7986667603) (lf 1144052852273938508) (lf 7986667603) (lf 7986667603)) (node (lf 2023669) (lf 5239505895649074839560) (lf 2023669) (lf 2023669))) (node (node (lf 1677910037) (lf 1135014320024813612) (lf 1677910037) (lf 1677910037)) (node (lf 499757) (lf 954868685393788992) (lf 499757) (lf 499757)) (node (lf 16980386013) (lf 1130531059214909452) (lf 16980386013) (lf 16980386013)) (node (lf 3211535) (lf 130851279847436) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764852231) (lf 3490125) (lf 8707800033984021921814) (lf 4764852231)) (node (lf 128104447402121) (lf 1144031966183538774) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 8265006131814288850990) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 16846028880) (lf 7986798631) (lf 7986798631))) (node (node (lf 774698310208405636) (lf 3383707) (lf 8560181059691454447664) (lf 774698310208405636)) (node (lf 61026049777679) (lf 139647641436176) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223437) (lf 1144030862041055286) (lf 6510223437) (lf 6510223437)) (node (lf 7852679251) (lf 1107993270875504708) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 963857187447791646) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 900806791724974110) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 107762542403652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 108860778528776) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 156136825651212) (lf 954862087988478004) (lf 156136825651212) (lf 156136825651212)) (node (lf 4228309023) (lf 14228455508) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 1130500273023090702) (lf 17114587351) (lf 17114587351)) (node (lf 3522845) (lf 6493929531958414721038) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 8781532962685419290638) (lf 1106053)) (node (lf 1368227) (lf 12886237248) (lf 1368227) (lf 1368227)) (node (lf 12953575601) (lf 7822230229749414133804) (lf 12953575601) (lf 12953575601)) (node (lf 1990885) (lf 747682760227078164) (lf 1990885) (lf 1990885))) (node (node (lf 79791760533807327459983364) (lf 3473755) (lf 135251071254566) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 83572547584016) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 123156980039726) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 1098968479434702884) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938927759) (lf 89619861782544) (lf 1044949471350030416) (lf 96217938927759)) (node (lf 35737416605713) (lf 95667712540696) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134419) (lf 9298113881832055013440) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 1062963871671484496) (lf 16443662517) (lf 16443662517))) (node (node (lf 954862087250813074) (lf 116559508168788) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1007677) (lf 123155906297886) (lf 1007677) (lf 1007677)) (node (lf 1007699) (lf 936833943771676680) (lf 1007699) (lf 1007699)) (node (lf 70927023611969) (lf 8560181037701221892104) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 872488965) (lf 3408183) (lf 134150351650836) (lf 872488965)) (node (lf 6641602578041397330052) (lf 117653516156995) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 109962706092076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 10403102742) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001391241) (lf 3228009) (lf 13154385988) (lf 92919001391241)) (node (lf 130304007577771) (lf 774698305845559312) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 9298059832039456702516) (lf 42336231399437) (lf 42336231399437)) (node (lf 59930564993069) (lf 1130537658029604902) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 44531361882121) (lf 92369916723224) (lf 44531361882121) (lf 44531361882121)) (node (lf 864788446912544912) (lf 10201169944) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 134704470319253) (lf 139651399532616) (lf 134704470319253) (lf 134704470319253)) (node (lf 69826975031351) (lf 127551939764328) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171548823) (lf 900814488306475052) (lf 118208171548823) (lf 118208171548823)) (node (lf 1400987) (lf 954858789789138990) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 10403020812) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 7674512144379207122956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 114359276273686) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 14228676692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 9372080991117006307372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 11007123492) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3277175) (lf 15838740588) (lf 1155085)) (node (lf 1433647) (lf 864770298393133072) (lf 1433647) (lf 1433647)) (node (lf 7449747471) (lf 954868679756480566) (lf 7449747471) (lf 7449747471)) (node (lf 69826438324271) (lf 891820488761327684) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 792713258540826760) (lf 1134990677303123992) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11363716796102272647188) (lf 900812295054622750) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 7986667543) (lf 138552693194836) (lf 7986667543) (lf 7986667543)) (node (lf 1024123) (lf 6493893499862860808200) (lf 1024123) (lf 1024123))) (node (node (lf 84122774184073) (lf 900815593925050414) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 1135012670488936512) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 1130534357749841932) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 7305703363693911605260) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 91270471270436) (lf 9597689991)) (node (lf 11342749833) (lf 1135030262339436640) (lf 11342749833) (lf 11342749833)) (node (lf 7047028807) (lf 900815588086579246) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 15973179502) (lf 15638257863) (lf 15638257863))) (node (node (lf 94567463469188) (lf 3506559) (lf 9003056039848619868208) (lf 94567463469188)) (node (lf 97318524477583) (lf 8264852997332330070040) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750395921) (lf 15033172022) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 936857584546742342) (lf 16577896691) (lf 16577896691))) (node (node (lf 3556941843) (lf 13087522846) (lf 3556941843) (lf 3556941843)) (node (lf 11437260579116744491030) (lf 1144001175226859550) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510272585) (lf 698134917183275016) (lf 6510272585) (lf 6510272585)) (node (lf 1139548161054703804) (lf 130851011411976) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1288081172555022350) (lf 12080144436) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8523341855) (lf 1135030262674980960) (lf 8523341855) (lf 8523341855)) (node (lf 8657838161) (lf 1130512367651176462) (lf 8657838161) (lf 8657838161)) (node (lf 3473695) (lf 9076473702282449567758) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 6493929535256949604372) (lf 1597573)) (node (lf 29140078338053) (lf 1144019866924638272) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 9371756731943835041836) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1130511268542185492) (lf 1990887) (lf 1990887))) (node (node (lf 9740205143287027277828) (lf 3375457) (lf 127555160834096) (lf 9740205143287027277828)) (node (lf 59926403964941) (lf 711647911062257680) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455598217) (lf 9372080992216517935150) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 882796796832153638) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 711647915559436422) (lf 107212048007184) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318524526761) (lf 98966247473176) (lf 97318524526761) (lf 97318524526761)) (node (lf 7852433491) (lf 9371909865326282195008) (lf 7852433491) (lf 7852433491)) (node (lf 16980549845) (lf 1098992668690514000) (lf 16980549845) (lf 16980549845))) (node (node (lf 1237015) (lf 123156577935456) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 9372080983420424912926) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 1130533257969762312) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 8707800026287440527368) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 8707655917696434176020) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 622659) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 11543347244) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 792718756635082774) (lf 7315693605) (lf 7315693605))) (node (node (lf 6198790635083801870468) (lf 3195245) (lf 135253218738246) (lf 6198790635083801870468)) (node (lf 97318390243469) (lf 783705505100316688) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 1144013269854945332) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1130511270421233712) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389090457605750796) (lf 810737553325326360) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7717953587) (lf 116558433779736) (lf 7717953587) (lf 7717953587)) (node (lf 1098999269653364932) (lf 14227767372) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880279) (lf 1130537662727225452) (lf 16577880279) (lf 16577880279))) (node (node (lf 711652314142883974) (lf 954857689941966892) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548349) (lf 900818892795478068) (lf 1548349) (lf 1548349)) (node (lf 794717) (lf 792718755963994124) (lf 794717) (lf 794717)) (node (lf 3227913) (lf 8707538819708075819020) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 10067378198) (lf 7231862348606289805445)) (node (lf 11342766245) (lf 1144030862041055299) (lf 11342766245) (lf 11342766245)) (node (lf 963880284776317062) (lf 954858784151748654) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 11812167728) (lf 7449944167) (lf 7449944167))) (node (node (lf 3020038157) (lf 3375485) (lf 16375611508) (lf 3020038157)) (node (lf 34637904994343) (lf 109960827043856) (lf 34637904994343) (lf 34637904994343)) (node (lf 7449665551) (lf 963880277192015926) (lf 7449665551) (lf 7449665551)) (node (lf 140203773452463) (lf 1044942876092203076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 936845489248239752) (lf 774708756708950046) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12148170901) (lf 94568603549726) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038389123694614) (lf 139652339056726) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072827) (lf 82472499068936) (lf 2072827) (lf 2072827))) (node (node (lf 84122707067016) (lf 954858789453594670) (lf 84122707067016) (lf 84122707067016)) (node (lf 16980091053) (lf 963880282695057480) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 698139315632504846) (lf 8523604055) (lf 8523604055)) (node (lf 3277079) (lf 9076689873965052117004) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134610055) (lf 3162451) (lf 127554355527716) (lf 10134610055)) (node (lf 15637815465) (lf 16913031292) (lf 15637815465) (lf 15637815465)) (node (lf 57729796874309) (lf 963865983540887598) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 16509788278) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973579) (lf 734170311808974864) (lf 8781541999571487998020) (lf 1140973579)) (node (lf 131403384971407) (lf 900812294651969560) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027391120) (lf 900825483691229248) (lf 14027391120) (lf 14027391120)) (node (lf 16577880243) (lf 1062958374113345606) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704458261) (lf 1144021518340046878) (lf 5704458261) (lf 5704458261)) (node (lf 1581237) (lf 105563719991326) (lf 1581237) (lf 1581237)) (node (lf 6510256153) (lf 1130484879457419272) (lf 6510256153) (lf 6510256153)) (node (lf 2089087) (lf 6494001586253917896712) (lf 2089087) (lf 2089087))) (node (node (lf 105014031999119) (lf 10939367478) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 1144052855092527228) (lf 12819226783) (lf 12819226783)) (node (lf 15101313244) (lf 1062934733740933134) (lf 15101313244) (lf 15101313244)) (node (lf 3195173) (lf 107761669537806) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3211559) (lf 130851414065166) (lf 548869)) (node (lf 999903581552459918) (lf 138549404860470) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 70922862567473) (lf 783720898263105580) (lf 70922862567473) (lf 70922862567473)) (node (lf 827459) (lf 1130537656418992142) (lf 827459) (lf 827459))) (node (node (lf 13356032135) (lf 3424599) (lf 96768163708966) (lf 13356032135)) (node (lf 3154485291) (lf 1144052852273938499) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 7896161322331974303790) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 792723704772952100) (lf 1908841) (lf 1908841))) (node (node (lf 3154255887) (lf 774708755769425936) (lf 9076843027138708570180) (lf 3154255887)) (node (lf 8781505959783715651726) (lf 774702703892070424) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7718215763) (lf 1008911876090331200) (lf 7718215763) (lf 7718215763)) (node (lf 68727329300533) (lf 1130537660177088582) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 117108257235091) (lf 98967322124340) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581225) (lf 1008893184392658974) (lf 1581225) (lf 1581225)) (node (lf 1549291054145536024) (lf 1130494775062216712) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 1148555360443678942) (lf 8707655911099364409352) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1204363) (lf 3309873) (lf 96766955749396) (lf 1204363)) (node (lf 99517413531813) (lf 963880277192015939) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 7822284272944942678060) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1044920335634071572) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 3162467) (lf 108864805060676) (lf 110511187370119)) (node (lf 59927477723173) (lf 900812294115098640) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560226109437932765320) (lf 7822284277342989189172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 1044926383417786406) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 9664225296) (lf 1187857) (lf 1187857)) (node (lf 106114751783057) (lf 8265006119719660945432) (lf 106114751783057) (lf 106114751783057)) (node (lf 7852433477) (lf 9372081002112122585152) (lf 7852433477) (lf 7852433477)) (node (lf 139104664461525) (lf 1130533264412213352) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47830836371475) (lf 139649252352126) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564851) (lf 1008900885806055468) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 1107970729612066824) (lf 1826971) (lf 1826971)) (node (lf 3293443) (lf 5534662810227242549260) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 8560181044298291658772) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 139646433067075) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026930679425286276) (lf 9371900847131911159852) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443580645) (lf 1044920335768289302) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793767399556) (lf 3539315) (lf 135253889826896) (lf 7379454317793767399556)) (node (lf 130303739076749) (lf 7084360451406527102992) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 117659824472116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598572) (lf 1130531061630828592) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 97316511015049) (lf 954846689523949592) (lf 97316511015049) (lf 97316511015049)) (node (lf 1089970077883973778) (lf 123155503644696) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1098999269653250196) (lf 1135030259721961548) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310323415) (lf 138005084897396) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963857191810515078) (lf 11543273516) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074925) (lf 1376310) (lf 4094074925) (lf 4094074925)) (node (lf 761933) (lf 1130512367516958732) (lf 761933) (lf 761933)) (node (lf 3195149) (lf 114358605185036) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 8560081966206000955414) (lf 4764803079)) (node (lf 128104984289447) (lf 1135024762163740739) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120453701) (lf 864786791067549742) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 13288562758) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 936839990548758566) (lf 81000834017446539126980612)) (node (lf 61026049810471) (lf 117657408552976) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920488879407022094) (lf 139646433067062) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 139654017630382) (lf 1130534361507938372) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10134659219) (lf 900806791725080606) (lf 10134659219) (lf 10134659219)) (node (lf 16443154581) (lf 7896017198347805163550) (lf 16443154581) (lf 16443154581)) (node (lf 1108007568553951382) (lf 85221681618958) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889558125) (lf 90169080578056) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 156134677839884) (lf 1144009973803499566) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362592287) (lf 117659019165772) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 747682759824424974) (lf 15101321431) (lf 15101321431)) (node (lf 3440925) (lf 5534689832924518449166) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155659) (lf 3326251) (lf 7305703364793423233038) (lf 155659)) (node (lf 319523) (lf 954868679756505152) (lf 319523) (lf 319523)) (node (lf 11806492703664705601584) (lf 810742494550982700) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 106994141370981130044981282) (lf 10403086356) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 40133315338247) (lf 3359067) (lf 127554489745446) (lf 40133315338247)) (node (lf 15772000427) (lf 6641512492847125954576) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 117659421818926) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353597059760200) (lf 1044925283906158628) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96216999387275) (lf 783705504496336912) (lf 9076843028238220197958) (lf 96216999387275)) (node (lf 35737416622125) (lf 9371720692151699734552) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309199059) (lf 7896161332227578953792) (lf 16309199059) (lf 16309199059)) (node (lf 13724936101521842143284) (lf 138001997889606) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 117110136283269) (lf 109964250382408) (lf 117110136283269) (lf 117110136283269)) (node (lf 516157) (lf 8265105202209998159902) (lf 516157) (lf 516157)) (node (lf 1007709) (lf 1130511267736879112) (lf 1007709) (lf 1007709)) (node (lf 9408965512754617893054) (lf 8707745983091911983112) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3473717) (lf 127553281785876) (lf 1597587)) (node (lf 99517413499013) (lf 116559171977292) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 9298023798844391161900) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 1071941933398343700) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499205) (lf 3342691) (lf 130855037943876) (lf 110510650499205)) (node (lf 90673421238059478307651596) (lf 6420241635954756255760) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 630859) (lf 900818886621462580) (lf 630859) (lf 630859)) (node (lf 16040943787) (lf 1071947981182058534) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898505) (lf 1144003925214478352) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751733905) (lf 109961363914776) (lf 106114751733905) (lf 106114751733905)) (node (lf 102762974726246480931749908) (lf 117661166649416) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 1130537662458789992) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301523) (lf 94568939175980) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466539) (lf 864786797241565230) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 666609718919331852) (lf 2056395) (lf 2056395)) (node (lf 3449251) (lf 81373255860236) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 96767089967126) (lf 13221568645)) (node (lf 127004935774343) (lf 1008922875703066708) (lf 127004935774343) (lf 127004935774343)) (node (lf 5839069255) (lf 123156845821996) (lf 5839069255) (lf 5839069255)) (node (lf 15906676933) (lf 1098963531296833558) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3309941) (lf 15570305128) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 9371756716550672252944) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376005703) (lf 139650057355316) (lf 6376005703) (lf 6376005703)) (node (lf 138554371768492) (lf 1098975076504469552) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 114908697043081) (lf 10201096216) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987297813) (lf 9372080980121890029592) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376054807) (lf 117661971955796) (lf 6376054807) (lf 6376054807)) (node (lf 2023657) (lf 76974940848136) (lf 2023657) (lf 2023657))) (node (node (lf 1677910025) (lf 1144008874291871788) (lf 1677910025) (lf 1677910025)) (node (lf 8389107757) (lf 963875884648546368) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 1062934733606715404) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 135249326424076) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617434119) (lf 3539277) (lf 936831194455736342) (lf 2617434119)) (node (lf 11879653541) (lf 15033720928) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 105564793733166) (lf 5436416071) (lf 5436416071)) (node (lf 6912794663) (lf 15570526312) (lf 6912794663) (lf 6912794663))) (node (node (lf 79174300680324) (lf 3408255) (lf 9076689893756261417008) (lf 79174300680324)) (node (lf 91277957943850287122169894) (lf 9372080975723843518480) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436448785) (lf 1008923970718318646) (lf 5436448785) (lf 5436448785)) (node (lf 7852679219) (lf 1130538759554515012) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 10603487262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 963857187447685150) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510272597) (lf 114359612170320) (lf 6510272597) (lf 6510272597)) (node (lf 114852565098911132447113276) (lf 114358336749576) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1279072875734794252) (lf 963869282075697204) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8523341879) (lf 1008923975550238806) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 882790748645785614) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 7231799294908138962958) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3506477) (lf 9076689875064563744782) (lf 1138821)) (node (lf 1400995) (lf 12885450816) (lf 1400995) (lf 1400995)) (node (lf 12953559217) (lf 7896017206044386557996) (lf 12953559217) (lf 12953559217)) (node (lf 1876163) (lf 1130494775867523092) (lf 1876163) (lf 1876163))) (node (node (lf 9740205138888510980100) (lf 3490139) (lf 107763951239216) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 756691608480759824) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 9371954891426951331886) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257833) (lf 1107975678689460260) (lf 15638257833) (lf 15638257833))) (node (node (lf 96217938911371) (lf 864770297789153296) (lf 1098992666878574672) (lf 96217938911371)) (node (lf 1369129474381430828) (lf 9297942723055982067736) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8929188018558074372242) (lf 9371900858127027437632) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 1130533262801600592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822230218758660702340) (lf 116561320149076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516139) (lf 9371954882630858309662) (lf 516139) (lf 516139)) (node (lf 12765696389844770111562) (lf 1044920334828765192) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 70926889394241) (lf 8707754990291166740488) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 135249863294996) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 117660831105100) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681079912863791333380) (lf 954857684640301100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 10067337238) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187435657) (lf 3260777) (lf 114362497499206) (lf 110511187435657)) (node (lf 95119232770189) (lf 94567664025616) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710733) (lf 954862082686812212) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792429645) (lf 1107976778201088038) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 44533509398541) (lf 774708756306296856) (lf 44533509398541) (lf 44533509398541)) (node (lf 864788446912512144) (lf 1134990677303197720) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 134705007206597) (lf 9372081006510169096264) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798732086116386390102) (lf 1071986464089030764) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118207768879239) (lf 900827139401121836) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056363) (lf 963865989043896366) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 738675560435449868) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 82472767504396) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 127553416003606) (lf 11074183301)) (node (lf 1035920284480454790) (lf 1135023665269669972) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023060679) (lf 98967723868206) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 11141341222) (lf 15369543845) (lf 15369543845))) (node (node (lf 3020005387) (lf 3449251) (lf 135255903092846) (lf 3020005387)) (node (lf 26941189349415) (lf 105562780467216) (lf 26941189349415) (lf 26941189349415)) (node (lf 7449698375) (lf 1008911876090232886) (lf 7449698375) (lf 7449698375)) (node (lf 8523735143) (lf 1130512371275055172) (lf 8523735143) (lf 8523735143))) (node (node (lf 936828446616682632) (lf 1143997876691820568) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025196665124454420) (lf 11275583518) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 47834326425623) (lf 139652204838996) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040507) (lf 81372987424776) (lf 1040507) (lf 1040507))) (node (node (lf 10268893333) (lf 900827139535339566) (lf 10268893333) (lf 10268893333)) (node (lf 16980123837) (lf 1144019869743693888) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 1098963530625744908) (lf 8523620447) (lf 8523620447)) (node (lf 3358995) (lf 8560081960708442816524) (lf 3358995) (lf 3358995)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 96768029491236) (lf 10134560903)) (node (lf 15637749925) (lf 1135030264486920288) (lf 15637749925) (lf 15637749925)) (node (lf 4899528713) (lf 109962840309806) (lf 4899528713) (lf 4899528713)) (node (lf 15638257831) (lf 16846274670) (lf 15638257831) (lf 15638257831))) (node (node (lf 94567664820356) (lf 3539327) (lf 9076843016143592292400) (lf 94567664820356)) (node (lf 131403519221927) (lf 86871619387416) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396644407632368042000) (lf 1144037459110920246) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16443662547) (lf 1130517868967493702) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704425491) (lf 1134993975838007326) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544503578646) (lf 7379562407478526738462) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510272537) (lf 1130480481410842632) (lf 6510272537) (lf 6510272537)) (node (lf 1139548161054572732) (lf 134149546344456) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1288081174635470870) (lf 1135006073083625524) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953575599) (lf 1144037461929738336) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976450695248) (lf 936833944174329870) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490079) (lf 90169483231246) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 7674521155976508391444) (lf 1138823)) (node (lf 55528894341157) (lf 109956263641123) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 954857684640120876) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 891797948303196180) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432583) (lf 3408225) (lf 129754184122416) (lf 84122371432583)) (node (lf 33538393350181) (lf 86871082516496) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595131529) (lf 864790088797044788) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638012073) (lf 1130511269750145062) (lf 15638012073) (lf 15638012073))) (node (node (lf 783705509597364358) (lf 954842291477438480) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106114751783085) (lf 1008889885857595416) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933397) (lf 123158187999296) (lf 5704933397) (lf 5704933397)) (node (lf 16980549813) (lf 1130537660848177232) (lf 16980549813) (lf 16980549813))) (node (node (lf 30238650343447) (lf 1376419) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548467) (lf 783720904437121068) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 1071941932593037320) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 936823497874341896) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 8781442893991406600212) (lf 2483134469)) (node (lf 1368103) (lf 1597516) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 1135001672419475500) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 882790749182656534) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379382255801213173892) (lf 3244397) (lf 13288603718) (lf 7379382255801213173892)) (node (lf 130304007577765) (lf 7895990169053459496976) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 7896161325630509187124) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 891809493645049904) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10035389090457605734408) (lf 89620398653464) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3691405331) (lf 9371900836136794882072) (lf 3691405331) (lf 3691405331)) (node (lf 990909030104334484) (lf 1144030862041055308) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783975) (lf 1099009161364930670) (lf 17114783975) (lf 17114783975))) (node (node (lf 7895918115861830975622) (lf 954857684640227372) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575925) (lf 98967321411636) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 1130500272888872972) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 9076473701182937939980) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3211591) (lf 8707601875600417259542) (lf 1105927)) (node (lf 92919941079177) (lf 14362632278) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035937878814244998) (lf 963865983540707374) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986815079) (lf 16845766704) (lf 7986815079) (lf 7986815079))) (node (node (lf 5167521805) (lf 3391869) (lf 16509829238) (lf 5167521805)) (node (lf 26941189316623) (lf 954842291477512208) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879407054918) (lf 13422362678) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139654017663206) (lf 1130531062973005892) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1204243) (lf 878296495940796446) (lf 1204243) (lf 1204243)) (node (lf 12685058197) (lf 7084333437505344225310) (lf 12685058197) (lf 12685058197)) (node (lf 122609976533143) (lf 9372081014206750490710) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 6493929528659879837704) (lf 2089211) (lf 2089211))) (node (node (lf 1302683) (lf 11677319203) (lf 1302683) (lf 1302683)) (node (lf 1135012671898681516) (lf 13423149128) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6376054815) (lf 698140415144149006) (lf 6376054815) (lf 6376054815)) (node (lf 3408153) (lf 8707800028486463782924) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 129753378816036) (lf 11208351879)) (node (lf 128104984289417) (lf 17046986878) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120437257) (lf 1008901980485681198) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 16846340214) (lf 16577781959) (lf 16577781959))) (node (node (lf 25839664226311) (lf 684626312694005776) (lf 9076689904751377694788) (lf 25839664226311)) (node (lf 131403384938639) (lf 92369177903128) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034097808) (lf 7896107289032050409536) (lf 15034097808) (lf 15034097808)) (node (lf 9224480056519836713138) (lf 1130533262130511942) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 94569275613228) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148088985) (lf 900806791993557022) (lf 12148088985) (lf 12148088985)) (node (lf 5704851481) (lf 10402988040) (lf 5704851481) (lf 5704851481)) (node (lf 70927023792239) (lf 7231916385199915925512) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 122606218043535) (lf 5100822582) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 6641611587432091074604) (lf 17114325167) (lf 17114325167)) (node (lf 15101313232) (lf 1130533258372415502) (lf 15101313232) (lf 15101313232)) (node (lf 3227941) (lf 108861181181966) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 135249460641806) (lf 90119)) (node (lf 8191210140077751713934) (lf 138546787147830) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702576) (lf 8264925065921484406828) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843843) (lf 1107970730014720014) (lf 843843) (lf 843843))) (node (node (lf 7305658333200028598407) (lf 3211609) (lf 107763280150566) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 756688309945827344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436416009) (lf 8265096203806836424750) (lf 5436416009) (lf 5436416009)) (node (lf 1621353597059760200) (lf 882795697320525860) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3154370575) (lf 774698305241579536) (lf 8560226107782356140102) (lf 3154370575)) (node (lf 8781505959783715618958) (lf 7822194189957278826520) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704933395) (lf 12885524544) (lf 5704933395) (lf 5704933395)) (node (lf 68727329169461) (lf 1107994370387132486) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516071190661) (lf 11274731555) (lf 99516071190661) (lf 99516071190661)) (node (lf 1581209) (lf 10603823134) (lf 1581209) (lf 1581209)) (node (lf 1549291054011318296) (lf 792718755695558664) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 1148555360443678910) (lf 9002803816279254106120) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335435) (lf 3375413) (lf 107762072190996) (lf 1335435)) (node (lf 95119098552453) (lf 13422362691) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 7896071249239915102252) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1130531059751780372) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111943) (lf 3195235) (lf 114362363281476) (lf 110512261111943)) (node (lf 59926403915789) (lf 92368641032208) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 8265006135112823734324) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 1130531060959739942) (lf 15906726091) (lf 15906726091))) (node (node (lf 9346855575561) (lf 13087408144) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751766697) (lf 105563317338136) (lf 106114751766697) (lf 106114751766697)) (node (lf 5704818709) (lf 13422395464) (lf 5704818709) (lf 5704818709)) (node (lf 139104664461493) (lf 1071984265065775208) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832446984211) (lf 783720904101576748) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564843) (lf 11544100908) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 74775381630984) (lf 1728715) (lf 1728715)) (node (lf 3318163) (lf 78074720927756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 936830094944108564) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 139651063988300) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670170696942895236) (lf 117659287601196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1130531059885998102) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3178869) (lf 13959692368) (lf 1138699)) (node (lf 6936768500368374268044) (lf 810727102864588816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 123157382692916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307833233580) (lf 1062946279485440048) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114908697059465) (lf 963853888912908312) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 9371954879332323426328) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 16912449612) (lf 1761367) (lf 1761367)) (node (lf 1144050111280365782) (lf 135250333139062) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1253401) (lf 13087637548) (lf 1253401) (lf 1253401)) (node (lf 499765) (lf 138549740404790) (lf 499765) (lf 499765)) (node (lf 1024093) (lf 936833944040112140) (lf 1024093) (lf 1024093)) (node (lf 3244301) (lf 127552744914956) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3391821) (lf 9076590800270807924758) (lf 1543626759)) (node (lf 11342766217) (lf 1135024766928781398) (lf 11342766217) (lf 11342766217)) (node (lf 4899528773) (lf 7822284274044454305838) (lf 4899528773) (lf 4899528773)) (node (lf 7449927719) (lf 16845946950) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 3539325) (lf 8560172052492199690288) (lf 95117487743115)) (node (lf 34637770711055) (lf 123154966773776) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 963886874261880886) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 1098986071620747332) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161191059) (lf 86866519416862) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 8264952079822667284510) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 90170356359204) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852675792889672658419772) (lf 96766150443016) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 156136825323532) (lf 98966985687092) (lf 156136825323532) (lf 156136825323532)) (node (lf 8523358271) (lf 123156577386572) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 1130494775464869902) (lf 17114603743) (lf 17114603743)) (node (lf 3473693) (lf 82472901722126) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548883) (lf 3375405) (lf 8560081961807954444302) (lf 548883)) (node (lf 352291) (lf 963875879145463872) (lf 352291) (lf 352291)) (node (lf 1441222253865320496) (lf 7084360466799689891884) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 1892581) (lf 9933119508) (lf 1892581) (lf 1892581))) (node (node (lf 40133852274697) (lf 3391835) (lf 129753513033766) (lf 40133852274697)) (node (lf 11745452171) (lf 7379382255796850196496) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 9298122879135705120814) (lf 128106595147973) (lf 128106595147973)) (node (lf 197919140266056) (lf 1062939682415673380) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 87420906365063) (lf 878297594512916496) (lf 9076870049835984470086) (lf 87420906365063)) (node (lf 26941189365777) (lf 7084333434206809341976) (lf 26941189365777) (lf 26941189365777)) (node (lf 14295916691) (lf 8265096213702441074752) (lf 14295916691) (lf 14295916691)) (node (lf 16980549875) (lf 1044949473161969744) (lf 16980549875) (lf 16980549875))) (node (node (lf 810731505810817156) (lf 11275624524) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 499763) (lf 117658348077086) (lf 499763) (lf 499763)) (node (lf 778315) (lf 891797947497889800) (lf 778315) (lf 778315)) (node (lf 70927023841377) (lf 9002893888271801679880) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 129752305074196) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 116553870311491) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128261) (lf 9371810775139363586092) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 1130534358286712852) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187370117) (lf 3178857) (lf 134153572876356) (lf 110511187370117)) (node (lf 90673421238057828838834188) (lf 7084324422609508073488) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 614411) (lf 7822320306140008218676) (lf 614411) (lf 614411)) (node (lf 1941613) (lf 1130534359494672422) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398543) (lf 1143993478645571600) (lf 44533509398543) (lf 44533509398543)) (node (lf 864788446912544936) (lf 9371846792941266337816) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134704470319301) (lf 123158724870216) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260727) (lf 1108013062084804712) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118207768879251) (lf 864785697394393132) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466523) (lf 900815594260594734) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 1130484879725854732) (lf 1663131) (lf 1663131)) (node (lf 3482023) (lf 6051198665889813790732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 107762206408726) (lf 10000375941)) (node (lf 783718705347707014) (lf 14228414548) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6912925767) (lf 138550008840236) (lf 6912925767) (lf 6912925767)) (node (lf 15906676901) (lf 1130537656955863062) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3211639) (lf 130857722298476) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 9664118800) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747527) (lf 9372080995515052818484) (lf 7449747527) (lf 7449747527)) (node (lf 1957999) (lf 1107982275759226928) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559501) (lf 13087473688) (lf 114910844559501) (lf 114910844559501)) (node (lf 11363464594523139899412) (lf 774711505488019486) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 7986667591) (lf 9371909876321398472788) (lf 7986667591) (lf 7986667591)) (node (lf 2007273) (lf 6493884492663606050824) (lf 2007273) (lf 2007273))) (node (node (lf 1677893641) (lf 810743601377476654) (lf 1677893641) (lf 1677893641)) (node (lf 1024061) (lf 1008911880922333248) (lf 1024061) (lf 1024061)) (node (lf 1826911) (lf 1130533258238197772) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 9396289548) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764917767) (lf 3359055) (lf 8707908120375079010326) (lf 4764917767)) (node (lf 97318121808009) (lf 15033172035) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874311) (lf 9298023799943902789678) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 16846225512) (lf 16040927463) (lf 16040927463))) (node (node (lf 774698310208405636) (lf 3441023) (lf 936845488106897456) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 7084261376612771282968) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223433) (lf 14362001462) (lf 6510223433) (lf 6510223433)) (node (lf 7986896979) (lf 107760730464324) (lf 7986896979) (lf 7986896979))) (node (node (lf 1220629) (lf 10940039198) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 1008893184392478750) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167561) (lf 129752774959212) (lf 5839167561) (lf 5839167561)) (node (lf 139104664527069) (lf 127552476479496) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1302559) (lf 1008905283517022260) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 14362673238) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 1130511268139532302) (lf 17114587295) (lf 17114587295)) (node (lf 3408159) (lf 7305586271203111387150) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 936826796409225230) (lf 1204357)) (node (lf 1466531) (lf 13087801408) (lf 1466531) (lf 1466531)) (node (lf 106115624304816) (lf 98967589650476) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876131) (lf 792718756500865044) (lf 1876131) (lf 1876131))) (node (node (lf 9740205143286557491204) (lf 3539291) (lf 108863462883376) (lf 9740205143286557491204)) (node (lf 59926672416811) (lf 6420178585559972954128) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595147913) (lf 138550143057966) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 90170356400164) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911367) (lf 900799095143686160) (lf 1107999866133332048) (lf 96217938911367)) (node (lf 1369121227842879504) (lf 9371729699350954491928) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1744981) (lf 117660629778496) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 1071971070926241872) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954862087049461892) (lf 117659019796566) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1007679) (lf 138549069316126) (lf 1007679) (lf 1007679)) (node (lf 1827037) (lf 1130531058946473992) (lf 1827037) (lf 1827037)) (node (lf 1729453183866765376) (lf 9076689871766028861448) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 9933160468) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 622627) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 963864884029259820) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 738675561106538518) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261177481) (lf 3309929) (lf 127556637229126) (lf 110512261177481)) (node (lf 130303739125901) (lf 9371720687753653223440) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 963869282075770932) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429613) (lf 1130538757541249062) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 44533509398537) (lf 783709901133471768) (lf 44533509398537) (lf 44533509398537)) (node (lf 864788446778294416) (lf 1143997876692156440) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 121510330671253) (lf 963886874261880908) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798700558169410289718) (lf 1130534364192292972) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532435) (lf 94568939356204) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056347) (lf 11678318638) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 747682759690207244) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 6493929530858903093260) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 129752439291926) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1135023667417153620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497927) (lf 864786790262161454) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003074085041038983332) (lf 16845684774) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5167489035) (lf 3187075) (lf 15972958318) (lf 5167489035)) (node (lf 26941189349391) (lf 900799095412162576) (lf 26941189349391) (lf 26941189349391)) (node (lf 7449698319) (lf 12885426230) (lf 7449698319) (lf 7449698319)) (node (lf 8523735087) (lf 936856485035114564) (lf 8523735087) (lf 8523735087))) (node (node (lf 7674638247921714299016) (lf 1144003925751349272) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11363716799950764670996) (lf 6641602572536254922782) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 65426781003799) (lf 123159664394326) (lf 65426781003799) (lf 65426781003799)) (node (lf 1007731) (lf 6493920521460625080328) (lf 1007731) (lf 1007731))) (node (node (lf 10268893321) (lf 95668450983982) (lf 10268893321) (lf 10268893321)) (node (lf 12685058221) (lf 109962437689416) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 1130537656284774412) (lf 6510338079) (lf 6510338079)) (node (lf 3195157) (lf 8707655913298387664908) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 108862657576996) (lf 11208302727)) (node (lf 128104447385737) (lf 16912769148) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 9371846805035894243374) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 16846323828) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3277185) (lf 8560181070686570725444) (lf 1171471)) (node (lf 105015240155279) (lf 9371657641756916432920) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085524113) (lf 16912449590) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662515) (lf 1044943975603830854) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677893637) (lf 1144003926154002462) (lf 1677893637) (lf 1677893637)) (node (lf 12953493673) (lf 7896071241543333707806) (lf 12953493673) (lf 12953493673)) (node (lf 5839069209) (lf 698136016694919176) (lf 5839069209) (lf 5839069209)) (node (lf 1139548160517701820) (lf 135249057988616) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1288081174635470862) (lf 1135006070465912884) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953575583) (lf 16912810108) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 1044920335231418382) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522847) (lf 91268994875406) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 8559964871516177481748) (lf 1204359)) (node (lf 10773132750418740527108) (lf 109956263641155) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 680003) (lf 963864884029079596) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1130512368053829652) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454791) (lf 3490145) (lf 130853695766576) (lf 92918464454791)) (node (lf 26941055082509) (lf 774711504548495376) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 954862082686631988) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 891803996086911014) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 783713206245908618) (lf 963859940119330832) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 97318524526737) (lf 10200989720) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327135158341) (lf 9371954901322555981888) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547861) (lf 1107999867945271376) (lf 16443547861) (lf 16443547861))) (node (node (lf 47830836387863) (lf 1376323) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 864785697729937452) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 1130534357481406472) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 8707908112678497615880) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 7305793440084505690132) (lf 4630618117)) (node (lf 30239724199943) (lf 138546787221571) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907571875973) (lf 1144008871808434220) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 1130511268676403222) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454313395251101828) (lf 3309933) (lf 129756331606096) (lf 7379454313395251101828)) (node (lf 130304007577741) (lf 95667175669776) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 8265096207105371308084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 1130512369932877872) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 79724190736521) (lf 900803493190197272) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170899) (lf 8265105198911463276568) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 14362001484) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783959) (lf 1130537662861443182) (lf 17114783959) (lf 17114783959))) (node (node (lf 963857191877664914) (lf 1008900885470511148) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4362575917) (lf 954862088324022324) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 882790748511567884) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 90169349013516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 8707610882799672016918) (lf 1006706695)) (node (lf 128104447402149) (lf 14362001475) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 1008901980485500974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 13154607172) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217707533) (lf 3416479) (lf 747687706687225892) (lf 42334217707533)) (node (lf 61026184060967) (lf 9664299024) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322848423588385046542) (lf 116553870311478) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1144045712696983726) (lf 1062957274601717828) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675923) (lf 783715955963707422) (lf 1543675923) (lf 1543675923)) (node (lf 16443220149) (lf 7822203200455068467230) (lf 16443220149) (lf 16443220149)) (node (lf 135804116066455) (lf 138553498501216) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 7674521149379438624776) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 11678277678) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 1135017068535447624) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 10403037198) (lf 1040479) (lf 1040479)) (node (lf 3424537) (lf 9002947933666353479692) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 130852890460196) (lf 13355835527)) (node (lf 15637749897) (lf 17046683715) (lf 15637749897) (lf 15637749897)) (node (lf 7047028805) (lf 11677564974) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 1048699) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973575) (lf 734173610343907344) (lf 891820486949388356) (lf 1140973575)) (node (lf 7010555477762724118670) (lf 11275534360) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123159329702032) (lf 109964048269376) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007157) (lf 1071965573368102982) (lf 2007157) (lf 2007157))) (node (node (lf 5704687637) (lf 107213927809068) (lf 5704687637) (lf 5704687637)) (node (lf 1482921) (lf 7822320294045380313118) (lf 1482921) (lf 1482921)) (node (lf 6510157849) (lf 16845438984) (lf 6510157849) (lf 6510157849)) (node (lf 115457138711704186634616894) (lf 7305703361494888349704) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 855771350710796430) (lf 116559171977270) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325151) (lf 783720896786710572) (lf 17114325151) (lf 17114325151)) (node (lf 15101296848) (lf 1071941932995690510) (lf 15101296848) (lf 15101296848)) (node (lf 3309861) (lf 114358739402766) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286727) (lf 3309863) (lf 8781388847497343172622) (lf 286727)) (node (lf 1335331) (lf 139648916504630) (lf 1335331) (lf 1335331)) (node (lf 11806492703664705601584) (lf 95669054717996) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 843811) (lf 1130538755930636302) (lf 843811) (lf 843811))) (node (node (lf 1122313) (lf 3277145) (lf 108862791794726) (lf 1122313)) (node (lf 11745468587) (lf 6346364587667236257808) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 116559910174766) (lf 57729796874249) (lf 57729796874249)) (node (lf 197919140266084) (lf 891802896575283236) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 81604190059559036492267526) (lf 878296495001272336) (lf 936857582734803014) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 8264916047727113371672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 1135012667535753280) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781667380) (lf 1130538759688732742) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 117108257235077) (lf 11275624502) (lf 117108257235077) (lf 117108257235077)) (node (lf 1384601) (lf 7896161313535881281566) (lf 1384601) (lf 1384601)) (node (lf 778333) (lf 792708309462679560) (lf 778333) (lf 778333)) (node (lf 1148555360443547838) (lf 7305793433487435923464) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1597579) (lf 3391797) (lf 108861583835156) (lf 1597579)) (node (lf 125905692598437) (lf 13423370312) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 8265006130714777223212) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1062934734143586324) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 3260771) (lf 127556503011396) (lf 84122371432581)) (node (lf 90671650296583557193433100) (lf 963862688898400272) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044949476249747592) (lf 105565196386356) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726059) (lf 1062940781927301158) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854093) (lf 1134996725959720976) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318390276241) (lf 9371810764144247308312) (lf 97318390276241) (lf 97318390276241)) (node (lf 7852433429) (lf 116561655005256) (lf 7852433429) (lf 7852433429)) (node (lf 139104664330421) (lf 1130534363923857512) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447049751) (lf 878297596391964716) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 1135001675372658732) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 698136016963354636) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 6493893502061884063756) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 90170020102166) (lf 10000343173)) (node (lf 96218610196615) (lf 963886874261880899) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026937276495052932) (lf 9298122878036193493036) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241445) (lf 1071941933532561430) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3195253) (lf 129757942218856) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 7822230214356251344912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436432455) (lf 9371954894725486215220) (lf 5436432455) (lf 5436432455)) (node (lf 138554371817644) (lf 1130533260654116912) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 114910844559503) (lf 10200834072) (lf 114910844559503) (lf 114910844559503)) (node (lf 29140480991253) (lf 138548666662936) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151175) (lf 17046683724) (lf 5839151175) (lf 5839151175)) (node (lf 16577896681) (lf 138005219115126) (lf 16577896681) (lf 16577896681))) (node (node (lf 13745439023113) (lf 1135001675037114412) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 139649252048950) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 1044920335097200652) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 129751768203276) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 792716006379618326) (lf 2617368583)) (node (lf 15637749927) (lf 1144031961552699459) (lf 15637749927) (lf 15637749927)) (node (lf 57729259987013) (lf 7896071250339426730030) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 13959913552) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 3359103) (lf 8707746005082144538672) (lf 95117487743109)) (node (lf 61027123585063) (lf 138548129792016) (lf 61027123585063) (lf 61027123585063)) (node (lf 5436448841) (lf 14227767350) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 1130537660042870852) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 954852741804097566) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 98966650126366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 96767426125872) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658288700) (lf 107761266884616) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 156136825651220) (lf 98966985867316) (lf 156136825651220) (lf 156136825651220)) (node (lf 4228309039) (lf 1376332) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 792718756098211854) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 6124994650483552600078) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 9002803819577788989454) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 12885426211) (lf 1351843) (lf 1351843)) (node (lf 1441222253865304112) (lf 810742496027377708) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 1925349) (lf 738675560972320788) (lf 1925349) (lf 1925349))) (node (node (lf 9739988966106397196292) (lf 3440987) (lf 130853024677926) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 7822104113566684741648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 9371909855430677545006) (lf 110514274869385) (lf 110514274869385)) (node (lf 197919140249672) (lf 1071946881670430756) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 96216999387271) (lf 810737552788455440) (lf 8707908152260916215888) (lf 96216999387271)) (node (lf 35737416622097) (lf 783709903146827800) (lf 35737416622097) (lf 35737416622097)) (node (lf 16309215443) (lf 116561118134336) (lf 16309215443) (lf 16309215443)) (node (lf 16443662549) (lf 1130531063778312272) (lf 16443662549) (lf 16443662549))) (node (node (lf 954846693886673028) (lf 13087604812) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 499755) (lf 9371909846634584522782) (lf 499755) (lf 499755)) (node (lf 1007711) (lf 1130512367248523272) (lf 1007711) (lf 1007711)) (node (lf 70927023841345) (lf 7674737322161552801800) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1089541) (lf 3359031) (lf 130851816718356) (lf 1089541)) (node (lf 125905692565637) (lf 116561319460940) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943860034904130) (lf 900814488574951468) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 1130537656821645332) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261111941) (lf 3211625) (lf 135253084520516) (lf 110512261111941)) (node (lf 97318390292645) (lf 7379472327789397770256) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772246155) (lf 109963242962996) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478797) (lf 1098969578946330662) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 26939175837705) (lf 711652308504789016) (lf 26939175837705) (lf 26939175837705)) (node (lf 797232803100295312) (lf 1008889885857775640) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 117112149942421) (lf 138551887888456) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975162423) (lf 1130538761970434152) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 87421443301511) (lf 900814494413422636) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056371) (lf 95668786528302) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 698140415009931276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3514795) (lf 6493920523659648335884) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 108861718052886) (lf 11074117765)) (node (lf 1035923583082487970) (lf 14227767363) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 5839052807) (lf 139649520484396) (lf 5839052807) (lf 5839052807)) (node (lf 16443547845) (lf 1107970730551590934) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 135255768875116) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 1143993478645465104) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436399631) (lf 105558217064502) (lf 5436399631) (lf 5436399631)) (node (lf 8523735147) (lf 96767426166832) (lf 8523735147) (lf 8523735147))) (node (node (lf 114910844559497) (lf 1134996726496591896) (lf 114910844559497) (lf 114910844559497)) (node (lf 11363716799950764785684) (lf 864783498035593246) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 5839052823) (lf 123159530176596) (lf 5839052823) (lf 5839052823)) (node (lf 16510779624) (lf 78074452492296) (lf 16510779624) (lf 16510779624))) (node (node (lf 1261021641035644936) (lf 95668450803758) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953559221) (lf 12886278208) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 1071941932861472780) (lf 6510338135) (lf 6510338135)) (node (lf 3457297) (lf 747674512547692556) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 8781713111068560949270) (lf 4765048839)) (node (lf 128104984289445) (lf 15033983072) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120453641) (lf 9371810776238875213870) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 15838961772) (lf 16577798375) (lf 16577798375))) (node (node (lf 94567664820362) (lf 3473791) (lf 8707908134668730171440) (lf 94567664820362)) (node (lf 97318524510351) (lf 7379409281792660979736) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510223377) (lf 1144031961552699446) (lf 6510223377) (lf 6510223377)) (node (lf 111830139851395719213236274) (lf 138001863671876) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1677893651) (lf 10603749406) (lf 1677893651) (lf 1677893651)) (node (lf 65424633159703) (lf 10603642910) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839167513) (lf 130852286586990) (lf 5839167513) (lf 5839167513)) (node (lf 1139548161054703836) (lf 129751499767816) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1288063580368977934) (lf 12080930868) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8523341871) (lf 15033761888) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 891797947900542990) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 8559964868217642598414) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 82473304375316) (lf 1335429)) (node (lf 1351717) (lf 1135012667535679552) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 9297969755648862617644) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 882790749048438804) (lf 1925351) (lf 1925351))) (node (node (lf 9740205143287027277830) (lf 3318163) (lf 114361021104176) (lf 9740205143287027277830)) (node (lf 59926403964965) (lf 7379409277394614468624) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 139649654702126) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241449) (lf 792724804284579878) (lf 15638241449) (lf 15638241449))) (node (node (lf 6420178585566483398790) (lf 79169938022416) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1369129474381414416) (lf 7379508360984463310872) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5704933445) (lf 9298122889031309770816) (lf 5704933445) (lf 5704933445)) (node (lf 16980549861) (lf 1130534362313244752) (lf 16980549861) (lf 16980549861))) (node (node (lf 954862087250813060) (lf 117660831776854) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11585104751533025017898) (lf 139648580960286) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810643) (lf 1062934733338279944) (lf 1810643) (lf 1810643)) (node (lf 3162371) (lf 8560226073697495678984) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 7305658332095684329492) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 1335372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 1008900880974053420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 747682760361295894) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261243017) (lf 3342697) (lf 129755660517446) (lf 110512261243017)) (node (lf 103915728511141) (lf 7379481334988652527632) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 12080218164) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930162339885) (lf 882802294390292528) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10035389073414974177288) (lf 783715955561054232) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3691421747) (lf 8265096191712208519192) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 1008922871206674508) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 1099008061853302892) (lf 17114783987) (lf 17114783987))) (node (node (lf 118208171532423) (lf 107213927055404) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 864790095776448564) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389402717) (lf 1130494775330652172) (lf 8389402717) (lf 8389402717)) (node (lf 3211529) (lf 7305586270103599759372) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 135249997512726) (lf 13221798021)) (node (lf 97318121824421) (lf 1144030864524427348) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575462789314) (lf 95662612332590) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 11812429872) (lf 1892455) (lf 1892455))) (node (node (lf 42332338626565) (lf 3219847) (lf 135256305746036) (lf 42332338626565)) (node (lf 61026184060971) (lf 7896107262643771342864) (lf 61026184060971) (lf 61026184060971)) (node (lf 7449862215) (lf 1144019866924613686) (lf 7449862215) (lf 7449862215)) (node (lf 140203773485231) (lf 1130517868833275972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 936845489248256136) (lf 1143997876692082712) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12148170917) (lf 774706002426953758) (lf 12148170917) (lf 12148170917)) (node (lf 65426780905495) (lf 138552827412566) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007723) (lf 7674512142180183867400) (lf 1007723) (lf 1007723))) (node (node (lf 10268876937) (lf 107214061273134) (lf 10268876937) (lf 10268876937)) (node (lf 16980091061) (lf 954873083440300104) (lf 16980091061) (lf 16980091061)) (node (lf 778327) (lf 1107970729880502284) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 792710508821479436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3244369) (lf 114360215797796) (lf 13355786375)) (node (lf 11879653513) (lf 16912449603) (lf 11879653513) (lf 11879653513)) (node (lf 5436416069) (lf 954858784151928878) (lf 5436416069) (lf 5436416069)) (node (lf 16040911047) (lf 16510050422) (lf 16040911047) (lf 16040911047))) (node (node (lf 25839664226315) (lf 10939293750) (lf 8707755023276515573828) (lf 25839664226315)) (node (lf 131403519221903) (lf 810740302104395800) (lf 131403519221903) (lf 131403519221903)) (node (lf 15034097864) (lf 17046683702) (lf 15034097864) (lf 15034097864)) (node (lf 16577880275) (lf 1130531063107223622) (lf 16577880275) (lf 16577880275))) (node (node (lf 3556974613) (lf 1144001175226966046) (lf 3556974613) (lf 3556974613)) (node (lf 12953493657) (lf 8265006123018195828766) (lf 12953493657) (lf 12953493657)) (node (lf 6510256201) (lf 698139315229851656) (lf 6510256201) (lf 6510256201)) (node (lf 9335178535360133824700) (lf 9127854088) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777367054) (lf 1144013272338382900) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114341567) (lf 17047027838) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 1130531059349127182) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178789) (lf 96766553096206) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 90169885884436) (lf 1335431)) (node (lf 10773348923200854310916) (lf 109964249628744) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 11543167020) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 936833944576983060) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499207) (lf 3514795) (lf 135251742343216) (lf 110510650499207)) (node (lf 59926672416805) (lf 783718703803252752) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044949476249747652) (lf 12080037940) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925227) (lf 1130512369261789222) (lf 1925227) (lf 1925227))) (node (node (lf 783713206245908614) (lf 963849490866397200) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751783081) (lf 1143997876691976216) (lf 106114751783081) (lf 106114751783081)) (node (lf 46734814781461) (lf 138551351017536) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547829) (lf 138002668978256) (lf 16443547829) (lf 16443547829))) (node (node (lf 47832447000599) (lf 1597608) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548443) (lf 94569274900524) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 1098963530357309448) (lf 1827019) (lf 1827019)) (node (lf 3260675) (lf 8781713103371979554824) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 8560172037099036901396) (lf 2483200005)) (node (lf 56628540203047) (lf 138551552344140) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276696404162) (lf 7896161321232462676012) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6778560549) (lf 891797948437413910) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793297612932) (lf 3285391) (lf 130855843250256) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 9297942718657935556624) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 116560312827956) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 936845489918836784) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97316511015053) (lf 83567984533528) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308936883) (lf 117657945423896) (lf 16308936883) (lf 16308936883)) (node (lf 1098995421161226388) (lf 1144031961552699468) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781975) (lf 1108016360619688046) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 11543085091) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 532541) (lf 12080971828) (lf 532541) (lf 532541)) (node (lf 761941) (lf 1130511268005314572) (lf 761941) (lf 761941)) (node (lf 3326217) (lf 96766418878476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 747680010105831446) (lf 1543577607)) (node (lf 11879653543) (lf 14362894422) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575395639430) (lf 11677384750) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 16845930564) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167489029) (lf 3441021) (lf 8707655927592038826022) (lf 5167489029)) (node (lf 61026184060943) (lf 1143993478645645328) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920481182422974478) (lf 117653516156982) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 131407344877742) (lf 1130533261996294212) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5570207763) (lf 810737553727979550) (lf 5570207763) (lf 5570207763)) (node (lf 12148056213) (lf 8264925058224903012382) (lf 12148056213) (lf 12148056213)) (node (lf 1108007568553951430) (lf 139653010145376) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 8559964864919107715080) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 11677491246) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 1144024267790205000) (lf 4362592311) (lf 4362592311)) (node (lf 778271) (lf 16845488142) (lf 778271) (lf 778271)) (node (lf 3375389) (lf 936825696897597452) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 135250937036836) (lf 11208417415)) (node (lf 8560081976655523119240) (lf 17047249022) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4899512329) (lf 1135002771931103278) (lf 4899512329) (lf 4899512329)) (node (lf 15503777959) (lf 2056320) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 711647910458277904) (lf 936856483223175236) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 6641602569237720039448) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 954868679756578880) (lf 1728595) (lf 1728595)) (node (lf 68727329415221) (lf 1130534361642156102) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 83418980840614172431630340) (lf 95668787241006) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482905) (lf 7896107270340352737310) (lf 1482905) (lf 1482905)) (node (lf 12691792315561036808216) (lf 738675560167014408) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 115457138711704186097745982) (lf 7674638242969750470664) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 999886538786652302) (lf 1335350) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581121) (lf 7084333445201925619756) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1130534357884059662) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 127552879132686) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p37483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ba101c39f0732179c101425587f2095290ec75b023d486e41f88b6a43313ac6a0421f841200ec152821e8fff1a2c10482a500761ffa90bc0cb023548560658116a427032c076514583b645142d744c587e613122fec41f0b8e111a2fdc5fd0b2a17ea908c8f3107b0e5c425883ca41f0dcc476883391a620ca906c5e70bed482e06580eaa413077c075450b8a161bea463c8d7118d481e0658118a40b084c144802ca4070dd41c0818ca403007c31551ff883201bc22848c9917e23228fec39f07620b128fdc2110cf218aa8fcc6e10f6947de04987f98ff247d646b87b6a3e722c4410c8cf104147c634491ef848647b637088ac903b235440e51eb812647a642c88d50f69479e14382fca3cb012c22246f78c561d7437b85aea3c70f8420351e1877e10223b2c3c10ec910ce20b8432a3bf235442c51dd82f240928edc209043d1d963a88764a3b30bf436f51d38eba474a8ebc4170c6211e421951d58f8a1fea8e9c6f30b5d4746318847d0d15473e3938772a39b058c0c751cb895616d425f40f38bda0ff43c440ef81de004c07951c987d2066c0f951c787da04140fa51c587ee1d6c39b8786a3671c8c389862aa2f70f2c35c8768a12b17cc205889d113e211a100c1db04011dd63ad83f70bca1e1c33a83d30b921dd435181968b13179484544c5850e0c6c18144c18982162426250938eb2172c38c8776a1171d6c1fb87888f571eac3f750898b36165410150879a36357c3c78d5c832f1d643b987750de219243154191832200540cb40c3841e0124328836104e208da060c0c3002203023cec05508811e6e007879d0f35117e040845ea10b17cc3bf907591ce22623eec8d30fb9117e210855d0cf6117a838c3fb01114126322843e9ff7191c12e869c9ff3084413382528a6718cc10f452d8a5a14cc2d74263842219cc13182509fe71964346488788421244338845c8f432354456478b8f42221c2c0408b82c606fa044c75b0f15001e097805f00c2017402d800701123f94824904b05e24602003c12f01160184031805d00b6001c0008ffb212a421c178821104aa093430686170cae19cc12b90b520ea18cc34588af0f3a1fe410f8291054a1b1485b4089825e04c4044808b0246018402e805b08423fcc8448ff521063fe408d801320e2421424591a90c1a110a838c05b2362422c210812320e2423c33b845f0aba46cc32d90909ff33fcc0308131211201747fa812f21060224045812305ee423c8388ff9091613e2838c05b2362422c32c8421024646cc22f860d0c2e19ec8489093097645ec846907105761b128d9c05b2362422c318854523653fce097813100ba016c8c08ff3212e0bc47fe4ff380b6460433f812f00c201747f98ff9091646a27f9c05b042219fc1299181011601748e282f305e2098c12b90031ffe45ec7f951c58cfe108409780890116048c02e805b1fee0bec8d8845f213a42642a286310cb246ce8d9868aa387107c10780570059470628a8580a37f12348d748cba3761a2a3eac8d70fa91e963d288caa37b37fc6fe85aea37746d445751b98ca6015c22151b7912e21528dac8d70ff146ce45987a109f6221c2f78582a36312448d7c671235146b60298365032545ee32c8631000e00048bd868b01ba1ffe45b821f0f531ea43ff40cf83be033a8d5c8bf110d11662108458a353108422d51a78cee469633f82fea31b08448c651978842465a8d1d1611bcd4686112802ca31b094c339867f09491fae8c687eaa33f1b34181519d89ba466e3d687f0a26b22642f94873a26a21ca8b3c6a30db5424e32d91669ff33fe484982f1210946663ad82550cf219f43c551978cfe116a8cac67d04a5464e1088254a323058c0dc518f850e0c64181518d91d222628c5c183030e00b28c4c2870605461e33d91858842117a8c1c4210cfe117a8c0c2110cfe09528bfc8510f8b233c3e2517d87a610528bdc65922cd21b6474886c8faf22fc3eb48bb919e22ea8bcc7590ee945de46b884ea2eb19fc12951738012000431b86bb086622ec467885090ff23a443f51718fc2226a3d6c7ad10e5203e46e880e8f671ecc43684e2a2df236c44d47ab8f56220a438c83311a621c28b6c855112e1ff28b5c84f11ae22128b4c82911a61f8a3c2c75b0f09459e00480010c6210cc8b2c68b22c7213c46b88aea2c3076c0ef8118a2bf20a446988dea2bb0a1c17f515b8c32187c36d51598c1a183c36d51578f5e238a8aac0d10d5a45421c6c38d06e5454e1098215076d454614382caa26f1d4489b514f87be44e28a6d13b0811452e42187e191ba1f828a4c22307aa0b128a3c115040545160b48200904f23744134423884610942d7514382da1bf429e5141884219dc040845aa27f0a1c1ea83b6a27b17140f3513b91b6210a89cc33706e544de2e28766914709e419948498c9e1112371c7f70dc32354400411f8dc2185c371411d823a006c08f47b18f6221223ccc7991146182a89ac8c111dd20664608818902b23a440a513382c600b2898c1db040544be284853c91b7237446d512d908244ae47487eaa25323c43f9c89f0fe5239e47488e6a24f0f5416351258c1622b446a88a2a247102c890c8e711d221023d7c7af0fcd447e06c81e9223b04e488dc7e111ba1f32207c5d10be51036207838b081944662dc83bf03cd445e2ea83e303e5) (ReplayFast.packedGroup 6 0x5a6211816891d301c48d448dd88ea48e246bc3c9223d235632f91f091a7197c7f948d18cbe1a32467c2112331230e03892ce918311c494b48bf80ba4a82455c66d250d22a60309252914f107c91f489f80de492244ec419247514ce1048532912f1d448bd48958eb2473a3bac7750b11224e27491ca8ed71d443b5421d84120872110c209044110be20b842e8863105c2184437882e10da120c20b0481114620c84508487082c121489187f2451a3c0c7530f011df63a9877c8ecf1d443b347698ea21da23bfc7530efd212e23e92c88feb212c3fa47e990961fa23e8c84b0fa120de44f883690fb227c44e4869913e21f241fc89f10d10a1641f82848f4f20fc3d347bf907e1efa3e9c8970fa51e8e44b87a29113225c444485f912e217a064c8c10191219e46088668f9f23043e7482991a620a2405c8dd10151e7e46e879e90cb2374432483991d220e20b0c8e902c120be474882e911b22fc47a488b917e234243bc8cf10ed1f0e46b87c28a0f2354283479791aa1e5a377c8c30ddd182e455860a90f722a43054879914e182a2c9c8950b2520ee44885929073222c2c948379126164a405c88d0b25141e43c85068fa721ec283439790760e5a3e0c839072d1e7e41b8396850b202c14241618fa60582064c7c10191003e3cf800e8f2f1e5c00747a38f46003a3d3c7a7001d49560379254a4c711cc931522d884248b212ac21104a9142e3ae850a843f18e410f51c78bbe471a3cec41f0f394b6e1fa9088a093107c8244ffb8ce63fea0b5c1dd02d51bee3ae86fa851f084c14747838eb61e0a3c3c75b0f0d1e263ad878884a30844128424f8422093a11cc20f047108de10782368467083c1194235841e08d2126c2110499110620f8440888f107c22347738eb21dca3b8c7590ee11dbe3ac876e88bb108422e4343842a0d0a289c4250a2508c6107823083ff076c0ff420583b608120fec1db03f91dde3ac8776a26f0f3489b4443883e110a21fc41f087d4a3633d928c9ff301fc7fc42b184260ac2131c07b04c503ce3ad80f2a303020c8c051b9883e46e296cc5150b094b5e284855ea5ab06ac016524b88fa4ad2167c16324950b26164839d059d4b4e24791a8a5a347948b58584a59f09dc0a180b8a59b01dc8c252c18b260e5c9608892a47b11f491e52cb8cf646a2964c04124794b1e03b92c58cee46a242cc6a30d811e8632e88590f424882961c64b11091f9e3f383972583227c41d52bf80ea094e108867904a54af61a28192a57701d41329194901320fc40451ef8b2e157a42cc41910b211442a281be9fe7082c7f982dd23dd47c610582dd23e14ae60df802302354ade3178684a0e317a483852b5808247448b1923ca10b174c84252b3a3da1a2a958c0b90026046a957c2110cfa093a8cac21123294ab61a2817ea47b105c318923ca557097c86c52a980c24a9e34592952545490e8a58404a3a710649214169a3a616bc0b485128d4f020c8c1453582ca16ba297c5350a5d10d620b8434848b082c12242b18d4e0ac2952c12501254a8e01981cd0129490e2a78450911f082c92148838b26220c469888ea543197c929529f80fa461294ec631253719643445299825e024a94bc62f2441486e3df921b0d114a5690d87bea52747d404a527b83ae49ea948d1f9011d1ef63de8315112e208a947c67108c246a2946c4210102157422e528b8ce2116e210807708b54a26336869ca50f09ec34e48b991ae22e2942c63b0a521c223e3c8d50f8d4a0e1508637097649ba940c801062949fe09082d1062949f60118120a4f7011c05f483591d220d41cb47d98fb222fc3dd52798a4a01040bf52538416494a93bc641013149d630f86dea4e71084338849508b5436610890d88a87074405f453f8a7e165c2a14445883e111240ec60f0dbd200640e8800a4e30e7417e4885883e0144221435986b60d641db484f909e149446b88850b0949be35086baa4db0d8c0c8426385e2098a935c61b0c3a00b2934c2d10235492620c836f24764954924885e85df10843208051091a110a158c2ef0562033414752678d461b6c932c7370c55498e0318666a4c3123434e48a591ae229430548558422094a3d2c7a510a9497e065813f0235026635186c4812f025c0008098a4bb105c01b8434a4b71a8c36f408b83a6022a92cc7e10fd947d68fa884ea4af00dc8f25255841619ac1224ff98ce63fe2929c2db0485494616881208ccf1064333854d08a1493e4568688a49b0ff42f68200916f22dc404524b86c6064a924c897100d491642f92450d09491e15e80eca48b225c45a524385ba090a8f2c4170c76148c21a45678842123c8f245658aca16742b351978106465a920c5090ac548fe378864f0c5548f629284349093107c424522f86de48ba45bc83f116e1a1a91dc6670aae114291cd22100c622d404a9237912e1ef291ac045027a484a917c20b245d48ce00a8011037148c600881baa45f197c035824488af108422b522d80fa116a915c5c722eb178c2fb50d9810645d260bc1b10bd6158a466c60b0e66229446b88cc83830f041dd83bd182d06f60e0801d03793dce86c9081069640d27b1cf531ee60d2c7b15229841e013c118522782c60632365c5c70bed1b1e365860f0d8d4896470881191822042911c4eb1661488632e868aa43f0a0c176452f8a5e)) (q (ReplayFast.packedGroup 6 0x170435c83cb286a332c2ee80e10986218c435886710721fa447084ff03d61dac29086fd197e171c260543587961ae42e084ab09ea1394a1494350ed6238443380e1098550d625586fd07961ae42e080e1098621ac3f481eb02ee0e1459c85c7282e16742605433869220d2a18c5c7282e167429c542f866e20d2a16c3831769504e2f185f8898314e429e842702da504c260542b88525094a0484c0a8430fdc2f28787282213d4272873d282e5084a15838317d150ae25585bb285232bc6648cc308521d4435c85d70a024e4425e54298b760f0ca1486b90e0a1dac47187af284950a62dd8d2f08520384a129427a81212faa12c3c30b760384a11c17d03d550866928d3d283f15b469c541d82224662a0dc17d283334e4a0bc5c70bf150561e4834f02ee2cc41c08be6a82750240f5541187062e92a07d159251150368cd81f68fb71f6c0e7540b8986502643387e4a80f19ec22d483f907e238aa02c6510465500e470886709851f6e3f087daa8030b1414586c0a7ff14f49fec53927f701548e553f98c3e1b029fbc1770daa40ba9fac053046149860828c94a4ab1eb426e51e9820a2ed247ac08108b11f0603084730cd602548f48450895b18fc9ae436d8c8e012411a4369892a23d214dc64524c1069602e8129011d032610484190f6e1ed48da86e123be476c92a845105360a4c1b68369034a1f043cd84ad019144ce03c9132a7e719ac12153f1a6ba04bc8fb53efa46e4fb645a92b6a7d701ec98b527d80f249f40e153e98c6600d43db87b5236a1b84299822124720f0c14193e0a7cf00d409791f727714f9604a8007012d4f8632f806124724f8412253e3902e0bb29f0c33707ce0bb440c87c0a7bf024c91b88b524414f762f28786a7b701f496253d98cda4f5e323869ca5274a4c8f253d580664a8c8fa923c99b314a466c53d389c21eb441d511f80f6447a9e8d237116a203632f868a85cb18cc01a865f00ba1edc3da91b50dc214cc11088bf2472091419b83c305c20b9441a880d055549d630c9274a79f00cc23f9346a74f194c9d353cd8c7a0d2c04787f904414e2e029938aa57b18fc95e53cb8bd644c29e4c25d046d4f1e37a8342a78b014c3288365046d4f0e2748b42a783014422053bf81264ef691b88b523e14eee31992208ab7156c8c253b98c664d729dbc65300ae111a9dad2ed012d4ece04992eda46e4bb29d8c65d08ea00d49d7c63327450a3e355828e8a2700dc04a416582ca144a94dc63325354eb690d92a58062017495253ab84b243629d4c26b06c208da9d3c05708894e96018865902624e8e90d8092a7430bc492f539f85d248e29cec48b11094e6e3189394a73318fc8ed829124254e5e32284971109212602a8848a72b10d421985bb0a024e4e261939190ce20ea9c7c29d06294cf612e933ca71b19149b5488f8cca223a9c5c2730c8e4e261af8236a70f020c8df53858cca22a29c1c081235d4e0631f8432a6df19c49b753758cca00c40929374a54318fc950537f892e1a729bec74d0a7d4dee292933ea6f3199412153778cca0184095937585d24dce04991f904854dc60a68334a6df1244916536d8ce21a729b5c48d08854da633f8250a6cf0abc1db48a385ea1044451536588da1a229b1c4b717a94d868b28432a6bf01c409e80cb26314d7601d829d23b54d6e3288236a3e70c548f9868ca6b316542b153578c1a46a29aac3d522a14d4e0d6816aa6a301cc0ea80bea69f01d499e534d8c8e08d29a5d25323da47429a4c67f25a517de2ce85f6a68f149421a53458e4214fa9a1c65f264d4d062a7846b08a14cfe31f91db22da10d2465c8cb0a654cf63398854a677194c11b4a9795ae2a340ce8a96a6730e9416553378ca608d299ac2b904691e2e0e491d30a9e1e2c42e533380e6075405c53318c66232a997d1b5115e1a1a996d1b504414cae03b9272a653012c24d80bca64f010c3198689115e46d48ed9325852248d2991c2f702354c86319868aa57b010c21a82210a2a4af2924c65f24914c7e03092a2a63b4c6498dc023037d4b8602092e0a63319ac03786e124d2090a98bc2fb262b19e48c9511f85f6447a8ebc8af22ee13ac8eb51d380da474a989c88b11654c4629b8446a61f185c360530d87ea1052985c7210a714c26336925aa2ff18dc063803d0542038c8bf8432a60f167429d5305896a475a970c5250861199e333854d25c14c0e2e4876ea60318b434252ff90721f7a427c84f10954bf633b9184a5f7171c29d5249a49248ea347c68f24754be68bb92f7915e1a3297ac3fd25e717b489852f1915a4882977c6a3114d4bb645a868c8d1f1b8434752eba2ee22bc8e851cf807a473a66cc63b08692da65b48b7f033633625b4c19f033a2da2974c19f08a12d4657c8bd9033a2d42973c63111a94b96025864508854b8e1fc81fca5c321748d58582a5bf098403a82f28d1f22b4346c68f0bfe1a3296ec5e703fd212629b8848a59f01dc22c48f580ee23d2964c5ed04093a267438e890b5d4a8625b8432a52f190434e5287a2c647c2924d1ed23e148fe8f88631008222bc8bb8434a477019c95052398cbe090a8f8c6310d11473e25b91d6a397192c22151998bce44c28bdc4b7007a18c48b291d6a00f133c2669006a28f167429e42f385e6447e33c8250801f1f5c0074ff38cfe117247ac67108b9) (q (ReplayFast.packedGroup 6 0x8e2a40c3fb060b1cf42f4878686030c141d28300a8ff0a0c155540b8956502aa3ec501107151ee3d88592a8f31794a3bc3fb0f1151d636a82eca8e717248bc54718e0a0d3aa37c51102d54fe61e985c927f21dcaa36c3d322f107de2f083f10e6207daa35c3f10bc21dfaa34c64d046951661e494250e0a1fa44729458a8cf0a4c1a6546580fe46420fbc1a70f0244a40fb519f81ea467a40dc81b05d9518e32682329a671d4c3a88d32a8c31e7c418837090371fcc40d545f868e07aaa2ec5c72825204e40987af03d5516e18f8414a8b31ae42e0876a912f170444b542d8e0a50b2a2bc4ab098551563d1887aa8a70f943be5451878e1c143b3544f81ce0394016544d880e44ec3b4544b87b251262e48772a88712ac25e5441831214f2a1cc5e50bf150b61e3915f0ecd50761b9941b90661fba127c679049d503603d8302a7f30fdc2f287490f0d23861e8831b11c14fde2848560a5b70d442fd52618b92504a908c4ab09c1443603d802c856b0ad41db83430c224fe287cc081232140468cd84e091bf1d4c3988337242120ae1e994148a3f0fe4a0e43558cf6115a1a9c1050bbe1d4c36a84e110de21d43d6880b0fea23bc0fb85550f010d46272835307a20ca4a15882b06a2338467b84ab0ea617742e1941525b6105462f8b6f07ba041436a84e110de21d43d6880b0fea23bc0fb87810aaa504c676435186a60f44415835111be0d5419484f50a3d237e2e185bf1a710d461a983d110560ca427a84e506a2505496d841507ba237c69c8d27190e2e2425581052882504c6a548df86a60f4427a832906aa20ac28fc4e5282a4b6c20a83dd284235146978c95172a12aca0981052882355a1a8c35307a20ca420a882b06a60f44194942b09ea13941ee83f307ea0d446a394431a61138e2ee84ab287d0d461fa83f3105613d42718351170215b4a098b8c89c7506c36a856d2826322a1a8c5e106a60ca41e8942b07e6047c1fa83a50a2a20ac1aa84f509ca0d44068814101ce1104271851f020a50b228fc4ab20221384214886f1a5e21948bc86ad09850d462f082c505961ab428f83510956138a1a8c75309c221bc1a884e3a826138a28fc0f524c20544061877286a3085c4138865101612f4214851f0a3a34bc3b98361195e0cdc1a8482b86aa0d4c1e88329285613d427285b10b8e17248869415082a35446a28d2f1ac22e5487c83a50bba12ac214926109c221bc43284bd287212fa1aac35307a20ca4a1584f509ca50342d885c7221a505420a811f074a20ac1bc8355199633dc6a9833711bd0d561e885e127ee338464f8ce718be12ac1e3870502fa1b5408284e110de1f8441381eb06aa034410b82c4a7ef0f441c2819127ee32bc65f857b16314fde19b88df190e4fdc59c48df878e1c140be834f105a20a43d788df03d61daca1cc0d10d5a0b2a415c11f172e2dbc5b086d506f22e1425583cd17022e242148b67066e1c140be834f1056219c1c2943903224102a22c6d50efd50361bc835307a20ca4a1584f509ca505496d841507ba50346a38d3119ee510e64b8b9709560414a2094131ab151062ef81a7089646740fb540d87a210541ee942b2882504c271940d16de2e045b08b8d089612ac2ee86d50e6250a6a1484daa81b138c1c285e116222c7459f84ab0daa04140d3940d09c151061e8841507ba1714a09944116ce0f1c0bb85dd288551062f094410fda1f84a2283c7288f05dc0f35445995e15d4661544383ce1f7c8959441170215d45c65441a39207cc0ce8ceca2bf457c1a7543f8efe21cc270543d8a1214e2a1dc3a5058d50e621394390d5a12f2a1cc427237212fc06882c8a8570fdc20a542990e61e02271cd4719c2349463e8d3d170a0fa42ee86d508961cc4082878110e6138a96dc3f5082a051c8cc510d87ea4b6c0a3841486a70de41a950f98daa32523bac71b0ee5130641b88f086a713d41a985c907a61dcc8bc86490d8a188431186170d461dd42609415221a336c67b8c5f0daa1c64673843f0852504c22b8ced089643e2886c4f506a617241e9877322f2192436286210c461dd48868d310e32354ca09856d1ab144361a985c907a61dcc8bc86490d8a188431187750c3e185ca1494130e8a13d422b941509821a8c35684e5070a50ac398910ca85731146958cc32856352a886d439221a349c2b78b2aa873321c6038c5318e650ae070942aa8530d4c1e985c928431c643b95211a4221e02886c6d508964432a0dc6d518e5505619188e187e61052260c6fd19c232dc61c8d47066e5054412882f11c217e21a9c4f5282250841a98ce1196e35146a3833707861d441f584c1282a20944168829105e1ebc46f88e1282e34e42de876b283620d414c81ea91c30fac2f385e3170a34f439881a706e5130637e87051a72171ca0b859d0bc614e429e80550886184430686450e8a1d3a1a9d421282212ac2608cc91ac2177467a83eb0ea60f0c27a84e50b860384a148d510b8e238426184bf084e0d4c3ef81eb02da50de29d859d0bf150d6398877c86a7171c67a83eb0ea60f0c19b8839106a13fc14b853b0a7205b437e81eb22d20d4a470c5c7078633d419b84f510c621ac8958839106a1fa427f828303d632540b6817706462d1c29e853b0c9e221422180a702a2076407a8111033207dc5ca44c189565084a0884e50ea2) (ReplayFast.packedGroup 6 0x76c6cb8e8d824604626cbc05303be07748e182d1005e076c6cb8e8d1dba3a9c1508315103e208c45c92372506023c70b81c5038e38ee9198e3a9d4f36f42348ea69dbb077c0ee91c31dba024a746c2d11b9e3b8415084bb173e0974792848123e5365e0ef81dd2386365c74680971dbb1edc3dc917710420c541508dbd1b5218dc9e74e8d80be077c0ee91c303b6071474681b90d4236bc71d82a1097645ca746c06327563bf26cbc06308c23a9c7468d971df93a9e2308d971b813a361508315103e22e49418ed11b2f19fc9164d85805e16b42d1859b0b5252bc6d98e8f025e361418a881f104622e491b92831d0a01547078df927ca023c23080631b2d37e60ee81db038a071c4ebc1b91c6910de21b89d71ca1365e9168e889b0b195c33f86731d0e3a2c031862d08ea4e8a4ebc9d7086e39c4a57821f0ff6208458181df03b604846ee49d793ae12c421b8e71295e00bc6d98d710c72476c3fb86e11b0a365c6da8dcb80c2223a6cbcdb30c7200bc8ed91b5115e365c1338dc69b2f196424486889b0b0e7c1d882cb03be076ca618b9a93af275c6d84c0383be076c79b49d78962012c1cf83b1059610dc73886a1295e077c0ed89d70c72087c3fd88bb10424a0c35d8d6d16063cdc6f54b0385be049c18a49d78096077c0ed8e850976300c5cf82df0152045c6f049b7824246f24d9c179160510de73881df03ba470c258805300920e7c1d882cb086e26dc6de8d711b5218dc4d98db504a2195c33994ab1b8d26de1508ba4886f014c02481df03ba470c0178229136e0a8421b8d89025e096474c82dd0cca018418a8801048510de15084bb0c6e4a0c6018c0f117a0b748db8433086e05f47088d7704ba120471149b780a601240ef81dd238636f46b88da90c6e26cc6da825d1b8e1964a5549b385ba199403082431006256e8bb93ce89630e7c1d882cb03ba0e9c0ef84b112b6083c10b91c3296a26dc01694bb13660a84a598dcf1b6a0bfc16e89e0936710841d883a71b963ccc76e8ef913660bfc75382dd01c2275a4d9c663007a096c12e8d971e4204bc2348063277d256e258839f07620b2c0ee83a703be3614a57895b05fe0844a5b495ba95e07740ef81db296253144ad8f331d1a0b7416f803b1d4e37e41088117005a048c4d9495ba962077c0ed812103ba077ca5c8211005a107c4ad54c5a962077c0ed8dcf29870b7c0908da6a95f530ca578dcaa9870a741508e8ca97352e416f82db1d5552e62d685a30b3616a46f182dd23793b160ef81db024136161cf83b105963b146c28db889630e7c1d882cb09623b146dc89b71b0b3a0c15281dd03be389c25c84bb1d7e3adc20f802d042218542218499092e09fc4bd49b79b723b141cf83b1059607740ef820f238652d40168eb7084212ec31b803d1d7626dc06c89192986287c21980b510ae36143df94b8a987119c2348ec104ea3612a5ece9905b637aaa5ac1dd03be52f2258c4b1073e0ec416594b503ba077ca5d829f054236cc10791c3005a530c6b68a3aa9870a842108dc103be077414f8db3238636f46da94c300de19ac4d38d71006e11a4a6054c38c42186c1d883a723b153060ef81db02424584168812326e552fe8fc8092a97b08d41078613005952ee1cf83b1059607740ef89c1296f27140164f1187c61022713c1dd03be26d44db802c9adb35b425c84b51b7935b66e284bb1da9256e0ed89b712b604146f584bb1b4d269e0a29160896307740ef8dcb096200b41078e8d053a0e7c1d882cb138112c61cf83b1059652d47538dcb0d9a077c0ed841f08423b7477c803d0cd601bc2588e8d053a18fc8ed89a70fed12c675384211df201bc335841f1dba00f430981df03b608d411c84b11e4209d46cb812f08d2024c3da89a78dc2494c12192511bf112c675384211df201bc335841f1dba00f46b683b1074e119c3188e271e2246dc42f84350866473c22885bb096214042eb880b10de138407a82db05fa03844d34f1180de19ac0ef81db100e22d491d824326ca37e41688f111e6f051408b4e27883e3b742108ef908ce3a9c037803d1b2e04bc1af83610126389c79b87b722ee3362a5ac1dd03be0844016841f0842184ca5b8dcb1dba3be401e94b51d1a08d412d825d1b2e3c84097848100c619749df54b5883e3b7401e829d136e036c4d9c9b31e42107c76e863f053a00f42108ef912fa09a46cb8469296926ce48384211df2107c76e84670a6626cc4be87fd016a48dc6cb94b980c6024aa5bd4b3053e2712a5ac06327e152ce30994b305422712a59cdb304b208d2a58c1dd03be269c4d2802ca95f0a7c6d954ad82464582a55c1df03ba470c6de804900a635c46d48481247e14a46e9865104b25292a54c1df03b6025c0d281230232369aa53c19d03e122562e583d7112952961b08232a94703840f454a189d216d407081e928121c52a4fc64b0c9214e2a4ec7930b6e45343b4484590662112a4dc75f29331aa42d754978426084417e53458b72511a0c5c18b268952560da81b70059520e2e987530b72202a892c36529051c9614683028e2b16d4a2b46b78e2a1c9431546b18d6e1ac48925493895212843389184a92316e4a42548f8bd606c40ff548d8bd606c4100548b89de1744a44c5b9290a521e8b885f2a90b0f2406c81e8a24b4494344547f877a0c2ca3f54838ca2)))) (q (q (ReplayFast.packedGroup 6 0x3b4202cc005076207741cf81df00b2023ca6591c3058a530aa65c461258a12246c684671b115326a648481090e3b52a64cd9108f23622047c0590912023a8d2c5ad0b46166c2d48e89234a3bf2047c08f1cae35c46cd8d7f234b1964114c633265e4ee2047c05903ba077c8e1808f08fa3622047c1df03ba470c10784611cae120423a8dbd1da21084016808f07620e9c0ef81db02424694916408f80a6385c09780311dc20ec41d383031bd6031c02e82df13be2ed44ed822918a605c40bb879b0f6e023aa63c4d91bd5531637088bea987192c04c54bb85a23b12a5bced127623a12a59c135025e37129d8c063276152c6094812f1b4d52a60ac9160a4db01bc46a49d78f0e1b6a02cce5703ba077c02c89d71ae236248e1926d1afd275e72b89d71b7a1a340978031115e22d48da92372772024c742806300c23b449d58e9893af395c0ee81df2386275c6d98633006a1a3445788b5236a48dc11094a9068a07140e581cd1b5e36a497bc055244d275e4eb926da77246d497b49d783be07748e192ed006207740ed93e5038a072c4eb4f3f812e4f9409a8dc480b3016472b4e4b9c9619e433a8eb29c973cfc33e8eaa9b3f018c2284059a5da367c97c80370c62109c425843523ca1454a5b812f27ca024c0e2805900c23abc9368e1080b352dc097809300c64f940e581c503ba077c10894b304b2392c70d80592961392e0ed8e4aa96f36a46e98363032207140e9809500be36baa59c1db025e4f9404981c50396018ca598e4ba8ca06441b18e4aa967436470d4d9f9ae2367c32b86590cb6197c6cd8da31b0246548c993eb04b20b446ba8d7f024e0a748f94d9f807a18c40ee868b249622bc6bb9177236a10d48f284ad0a2a367c6bf836300a60652a58c421005952be35191faa95b158c8c254ab8c2e1b129f7c6310c663adc02b8e82a75b196c345531584560b12935d3ef012529262108ebb083e3adc2d1859b0b521d343a58ecb0a723b342af85230a9a29228c1c1dd03be49aa753c4d91bcd3a362928be08fb33aec2668ebe83531f640d44d6d9d1a087a002c0051cad26ce09984b7156100160028e6e8963017c0e3808e886f30cc5cf817d13660dec607400589620e7c1d882cb0b3616a421b800523060a8498a804b008e14ec9d680ab29563a9ca568ed51ada04cc55854ad893a124c76c87ff1da152ae15084bb18662ac42928127026637644d38e1ea75b16a42cd804b008e14ec8c182a1295612ec6198525275a4b1470d54ab809639723ffc6390cba11c43ff53df818e049c07153ad88ca30ba98ac0051af548f673084671cd5460e0178d71009601240238dbd295e36cc6d491831b8e48f46b68da91b7a166c2d4853b0a4a30ca91ecda91b7a166c2d4849d2362370429d84650a4a349a8c1c53322ff1ff48db923ca2e7119c9104f1988c21a32002c0051b61365e03181df03b6048417d8db5182319aca604005886e12c4017839f07620b2c097800518223c640318d971e6e37d476282d105f63a8c33582432982200c23491b51db2087c02b8e8a9e6f018c316847527bd365e0318419025e00bc0638f371b2e3b6402b80551d16388c104821f0fee1ff43cb923702de023a6cbc12f08d2365a79bc62d08ea19749d64f19805e3c6409782a11dea3cdc401881f062a0b447628def24764c5474e4f378c5a16b40ee85a30b3616a40ef9177236a087c74491c31da212ec24084329e330a840ef81db0cee46a4230848b1e6e45fc09082fb22e63b6478c8e98a2ff0a846f59173897630e279bc12f1b2e3b64790d2ed25493046002812f0542021c258802f073e0ec41658c11097235b4786805720ee08249dc87f70ff61ff44109237062a0b4476281551be6017479081a4982304bc1508087073e0ec41658c109e33018432f94c09d2b118424393db1de93a363fe923727c930460ac8ab0800b04bc1508437096200bc1cf83b105960eb474a8217041218e49ae87f70ffa48dc3a68e8d000a106403193f1011e11a42378ed51e3201541b38e1f0696303c06a816f0f2d00163a6863926ba1ff491b87fb0f8a1fdc104812f0542021c017839f07620b2c79b8461000a023c790815527b63042790c02f1562241425c8d6d01aa01543cb816f1c3d0016002805d01c612e47904f378c724d743fe92370ff61f1409782a127e24a9400280e3097235b46f98ef1091a4f6a746ce950c724d743fe9237086e12c401781df03b646c479b93f1254a018c0308def1d1a3a7279bc74d08e630461cf82a107620b2c7808217073e166c1d685a908fe3b4402a83671c3614f41a5852718213cce23984851de13c866f993db1de13a562588f2104e60a841cf83b10596166c2d4874d0eee3a4474a84bb1d0a1a6c02a853d20913a5661d87631d293c86150839f07620b2c5d24edd83be076c746c2fb0241365e25d917e9b0b158c8c148bd917a46dc219443787620e9c21b830305a212c41cf82cb03be076c6c28e8d005e365c76e8d71009601246de94af1b6618dc18a91db1df346d440f4edd85420c5440f88b9236a4a0c10f8ea79d4e015c0258d7e9d4f36240248e849b2f373c6cd82a100963b8425d8b9f01522ac26c2c3b1074e10dc17f830305a212c40178d97295e361431c91db0ff6208418a83b1074e52b41814d9787620e9c21b82ff060612c41cf82cb03be) (ReplayFast.packedGroup 6 0x10c44db4cab93ae36324dbcba91b1a26dc4ebc4cd1b3526de1cf83b1042e0b1472b800500b224345d480d30c821a8ca6786c2886324345d48f33086110de0ef81db16060c549288dee8863395c48694b300b22ea40698431086e37024c0c4cd1b9d10de0ee81df086e36cc8e194d9099a373c251c4cf1b2e369a21bc063000a19041d8839f042e00d416280930f6e45dc9c08dbd099a373c35186c3094636d4267866b2982369a218ce5700b224345d480d3000a0ec41cf80311302085c6c882c508623b4493b8a1a886324342188e5713020e7c1d88217058a52cc5d48ab11c4e30bc0aa8055087630cc21b8e1b0062018c26693f1012617fc3db91b5043a53040be8e11262e38aa4c0ce57121a01645d480d3000a16b41d8839f0b46166c2d48981058a3a2426692771d1d260621880311cae2434a59800500b22ea4069898113ae097474e806101261edc3da87c30dc24f7c44789b693af077c0ee91c309422f524c0c90d1cae01645d480d3130200124dbc25d041e07740ef89b724ee0894016869b143d26064c085a3074e133426789b70d4619b44eb49b78b5a0ec42d183a70b3616a40ef81db05fe26da4c0c1df03ba470c4c04a1b899a3b824c0c4a11ff510c60188e57121a001402c8ba901a61904148829d08621edc3da917723be260493b827303be07748e194b500a6286c2668ed11c36529466c8f0094373b840b98cd9294a3cea4c0c5ad0b46166c2d48e8900c626041338ff9232a38d444e8e929303018c74084cf0cd653046f044a3883e0e7c2cd92e123f510c672b890d00b22ea4069843100c6018402f8e9d1ff238fa218ce5700622434a59809282e73a3c9c58e2a81a707740ef81db1b8e364c7868ef5006252cc237841900c6368c655829d1d16083c8e184a31db2286c50f80d3005a014c71181730f6e02440e281c7130105ce8bb879b02e610c2655cdc71b263c3477a94b31b46018c237803103ba077c7468e8b041e470c2518ed9185e287c01680530456388c655817702fa02448fa84309d1b368c031846f0062077c0ed84cd01264fc479287b70bfe1f0c9ef8df52982048417d8ea29b47018c237803103ba077c0ed84b71db2470c745829d01261ee441084cf24fe37d25d4c059175239aa6c8c47b1b4535de38686fa980308449c74ba99752099c86c4bb188fe121476a4ba997524a3c4868bb11b2235c45d480050c8210840ee859b0b52077c60086a32962083c8e1802d1b12014c36284b71aee089429d8e8ca96300145d48c010d4619041d8839f1b030b143624c01976236044868d711752395c1d881dd073e0e9c0ef82ff1b360b74a5891c3091a0b146bf829d180152c66c88d711b1212dc63e538f8c820eb42d486a30c561d343a586fa9763395c48694b3175219c4002864108420ec41cf8bb11b6a0184a58938f29b236f404987b70f6a45dc370888f1b9e1a8c36286c1058a083c8f2862b0e1a374a9c7d4b1176236d40308e57121a52cc5d481dd03be470c246938f2996373ca5dc09323f2223aa58cbb1121a12146e24bb197524a3c5d8538f873e0ec40ef81dd23860b145d48671121a395c1d393db0536055417e838329ad4a469c78e84a31b0184948888e9763395c48694b3175219c4002864108420ec41cf859b1762463435186c50d820b14107862b25c31c343b9518d806210840ee81df1aea083c0168053231a018404987b70f6a45dc370888f1e2a3b8471584b725c146366ba81df03ba1084107802d00a63a8474c8e11096e3a543db917725c13a560e680969aeb00c46ba8ea11d323a046d1c4ad22da4a826bac03100c2024c3db87b5236a1b844478e8f095a3b825d8d1bf1753112448680591cae0ec40ee839f03be371c6c98f0d1d4600c4097806117523c945d88ed923860b14745827f053a2a740aa8e9527e217fca604bb180c204bc01884b708f6024c3db87b522ee1b8421985ff1152090ca5d8df497530184097803103ba077c16e888f100a201c4109237062a024c14e847b1d16470c76c490d80b224347354981a466390a486d2631cae00141d8839f074e1904a6982c5121a366c4c094dd1b1a2ea412e82ff09b23b146ba4ba99b360ec41d384d91aea3b1442a82fe9303366c0ef81dd23860ec41d386730ce219bc8c18d8105fe014c16e8d771b4636346c485a30b3616a42af853b0a4a1534641490d9cae46341d89263074e0c0c4c08673297224345da4981a9be395c8c694b10762498c1d3830303be07741cf94d3058a470ca6c820f000a19042cd85a929ba243412894b9130200b411580530a76538c0308ba901262ec43da817d0dc238ac9c28dd8930352e44c054e39d563a74a70c4d91bc52436931918d1cae52c41d883a70606077c0ee839f29a60b14107822504ba00b4a5c890ca9bb083c0ee81df08421244a6e54df83be07741cf83b129a60b148e1820f000a1904230808f084219c4a6ec02d044a1a72486c1511219536e17f8ec4a9b300c401b8dbca31b0e7c1d894d3058a498c0ef81dd23860ec41d381db02420bfc7fd825d2319535e55e8ad329ab0c2c55954d3800a533c36351d5a3aa038aa68c30304ce0942a67c39f0b361d343b954cb806a00c46d9512580a64492931c059299639aa8f5c06323d6498aa66c5451b3d532e33680050d46168c1d389d78e96275a047c47f08e6)) (q (ReplayFast.packedGroup 6 0x2a47554cab8b8a0f343b44c11a38e300e896840897433b0423a8eba9607269c4be4a1b81064da24e9c843080926ce2438633274926be2688dce934f13444c6c4cf1df925f62d685a30b3616a46f991bd099a37ba483c1db152616b41d885a3074e166c2d48303153e04146f38df3237a52e426680831bdd240e9dc8ef90629200600f80210cda4e3a21bc2dd2502223a007c00f02fd034e33b925a81571cf42af40a98396153c3e04059800a395c6d88127025e37740388d7a800b001402c80ab1cae36c40938800800b001402c80ab1212034c05480b5015e395c1d881dd073e077c483802d041e0b1421b8902920f02ac02c80a9000a242406980b508c2395c1d8839f1b6209c4162897d01c2241a4bece511cba118e021863f08c612b2400c9a71bb902a60028059100202ac48480d3015213e2400c1dd03be200430986150059200600280590156242406983b103ba0e7c0ef897d005a188440082751b0120060ef81dd12fa00b4310800510021b124c0ce8f09b23782400cdb103be07744be802d0842460c0028059015624240698e5707620e7c1d38291058a096c4c088011da2263417f8ee11806531a4c0c3b1074e26042108ef507620e9c17f8f25180613646fa480188420ec41d389af05fe300ca5c89d308ce3a746f78efd2476200458149afa30626361d883a71303269c17e925a92fb00141d8839f041e188c6c049098c96012c24c844281a702ac02c8e5707620e7c069820f058a25ec484829d134e08446da83a7292e369c16d897e9213083c6d980e11319034e02c8909008e00bc0698e5712fa36c472e8e0b22fe4ee24bec0491ca124260ef81dd133e00b2411d23d1cb9034e73580ab00b2395c00283b1074e190424e869d0cda19cc17f8c0329722ed2055c05901a609940554463a2da10ca10ed331277102ae069825300b2034c1328e6700b2034c10881dd03be02ac024802d084223a2055ce5700b2034c10e897d0422242400283b1073e0b14411804708c619fc9b482d1130204cc4d789b3015646a24d7ced91d0a4a4477c93b89303371c6de84791741118e4c089af096e26cc0558c2f08c611e477a49af94363b42411c1dd03be208c016497d852230444d7897c98230124a5a4baf9b8e0a7474549af935e43642364ba9a32a52b25d0cdc71b9e36a44dbc659256926be2248981053a1334747497d9b8a0a7483b47bd8f7a36f210ec3b1074e034c339805904d20944181821d11d3399c73084a3899a39c210ec49511d1034e069821d123110de4db8db0843b034c21b8059043a3984218c48f27b5087672b80591cce10c41cf83b1058a10dc4be821d1b6239747358479135d11b62d685a30b3616a46e0829d1d11034e1cf83b108620b1473380591cae00141d382fd094611b4a5c930913ae0a7455793b90ffa46dc06991cf2979034e099864b0096242448180d3016a110a557cdf505b63a8a4ebce8105b63782236c4a3074e0ec417e839f08620b1423689a501c22752486ce8124763a2a236ce671cae128c09983a707620bf421b805903ba077c10e846d005924260ee81df083e012c01644a3874e0ec417e84371cce016472b8dc11b6a369c09682db084207740ef846d230600b48d4897f016a2422236c46d15722a7c27380af156d11b605580a9175a139c5d744379cce11b421b83a7076211b417e890d073e10c41628e6700b2395c4eb8aaf094612dc5d48ba1053a30bc05589b297532ea47134aaf874e0ec417e89d7026607740ef804b230600b43118aaf0dbe52e25d4c29d1743133c6f04aaf9212274405a897e93af07740ef84630946012c8c1802d0c461b7ca5c89a5053a401a236c90d073e0ec421882c51cce016472b8db1123225f44eb89af08da118c76c49af826626bc5d08aaf01524d8c72e4aaf95aa03845574ba1815e02ac552caa501c22a724d7c13303ba077c4d7802c93af04cc0ee81df009600b423589af935e394414e80d3016a240a4d7c9af136f0a74728497d800a0e7c1d88431058a49da48cc3b1074e536a486c39f076210c416280051047184c31086c48f7b0a7474244a3899e37aa21bc4cf1b4d10c673381df03ba083c02c8049005a087472b8db103be07741078049005a470c72e8133096e118c48c8a1f016a263a10ec4211cc1034e0ee81df12f625f4016405987620e9c0ef81db121a2ea410e8ef124c63c5402c82ff024213646f94059921a08745d48e571b8a016406983b1073e10c4162826720ee0a7477885a30b523fe48ca85691c823c742ab8ba08863395c48680591752034c339926307620e9c12e825129520c0a10ec9b713ae10c472b8059121a2ea4069800509ce087421b84b71b82128c4c044379da2018c26684cf1dc237ac351866d0dbe0bec6088e98843b10c44db89d709ce395c48694b300b22ea406980050b5a0ec40ee839f0b460e9c2cd85a903be076c20f91c3058a49dc4c087bd1d123bf414e843709a2207c4118def236a48dc090821d1e7e0bfc108802d02ee015470d47bd8b5a168c2cd85a903be076c03184cd099e3a3c8de829d0242024c16887bc930326046e049d783ba077ca6591c329b126de2188e5700b224345d480d3000a0ec40ee839f03be35c46c684b71b12470c162927713ad10c60028e5700b224345d480d3086226dc6bf8cab0cda083c51d938e936f) (q (ReplayFast.packedGroup 6 0xd474187c7858603c222ac1db0fb2050408e424b8496068c738806103be223c21b8807052248dc049802f01e1092e0d18e6f03be3a749d88e810586013c07841a39cde001402c805b08aa068c03d8079114e1f1c5d0824b1b6a3a7471b80310cba2d34049424b800a068c03d88a71cde11543e38ba100f235fc0188db91b82092c6e7926d0c5e1d246e94d7f800a01e402d805901261ed437092391afe0b7475d80a91c7135fe002807b00f235fa5d0c00500b601647608dc71d463c9401894ba914f11547378ba10f8f229c23987c71de92e860d18e6f0d46001403c807b08aa016c02c8ba11b5e370474e8e3f0062024c3da86e1247248bc1688f3f1e0936be02c800500b611540d1807b00f239bc3518ba11b6239bc351803101261ed437091df1b6638dc91c82d11e7e47ac7274ba19dea371c7518e43006219ac44f80931e5a1ed47468f3e8497371c6d78db51bae11d444f41a388aa068c1258ba11de937d60cb85a3074e1e1a5d0cdc11bde3c843e3c461090246e4768424b83461154002805b00b2092c23a865d0f8e01fc5d0803101261ed43dc91df104237d48e98dda9beb001403f8e6f0c9a004402c84d91b6638e472386a30cf21b7c1688247046a371614883149b6719748e94ba18cba11d46d38daf1d962d363da8985a3be474a3e3c65d08ea001402d8e6f07620e9c17e87c7006236e46d38db5117e13644038dcf10be1a8c2288f3f0a9a375a3e3c3a707620bf4002847500b6016473785ad0b46166c2d480930f6a1b843e38de71bc6223c8de86a323d63cfc70247c788ea001402d805901261ed437083a707620bf473784d90f8e3b243518f3f23d63b323e3c4751cde48eca7186a30dbe47ac72547bd8c6210ca125c00500b601647608dc71bea00c423980930f6a1b841258e4300fe3a8c3cbc66b1151092e6fa8dc7000a01640d18455010e06640428e6f08e61364792867900b6193400f80211cde1a8c018839f0b36024c3da91df113a3cb40cb86c083471154002805b00b239bc1d883a703b647f4a6588a701261edc3da91b523be1ef420c824b05a20bf403f82470f2e3b047458dc71bea390c10493f1053a031c3cd85ff169a068c228479788320164002805b2996024c3da87c723be19742288ba11bc236cc71a80c7020e068c0d389850f2d2e8602c93b08f7b3bd475d846d0a663a1a125c0050f7a021c13f824b00b22e846e293b11301371692d8e6e97430014043827f049601fc02c805b299639bc22a88a701261ed48ef87b7236a007c7608e8b1b8e37d472184ad27e2136444e8ed90c7a3c9479692ef1e51229e8fe8ba108e63bd46e084811da2530c8d247bd80b2021c0a88aa888ab01640028087010601f422a827f0f7a055455447bd810e0014041845504fe0e9c03e83b105fa016c0088e6f01a62ebc3de8ea31d023a5c6da88a71d312ebe24591ca8f7b001402d87bd1d923c947478dcf1dc2229e24093e68f7b532c8fe800500b601646e28807246e024c45382e9173637f43de8481175d37f676084811d6d3716332888f04860ba46f34455874e001403e83b101060bf402d8e6f08aa034c7008dc51d923adc74b8de71d8236e424093749b8b37147868dfd1bea378c9738dea9e1b3b2c3da92370dc222d471388bf270a3c92713cea31d564a7474c4e01891646e26e2c4612372122454ac47f1db1229e6fa84811bd51156043800501060e9c03e83b105fa01640aa88a708aa12242428f0c88ab01f4040808300b611546e38e431bea3a8c5578e2688ab016c041808100fa06840ed8e0129722a5455b8455157637146f18ddb1bfa369c0ce80312319371676584d10f6a531475541a19be639046e28ea11d9600c406382db0341380600f8e6f0d46193401086770c5601f4040808300b647046f18ddb1b4e197c01880930f6a48dc37088b5245e1a24702862f0de238028e0c0831d961ed4370923b1ca53b2e9528db0914f001403e80830102007c7378e971bce3b046dc8e391d7e197c018848726ee4a9476487b70f6a48dc351867722ee1b8445a91cf245e3adc76688a7256e3b2a767c6770dbd29a675082db1be529261bf81bc919b013c93f469f87620e9c957940d232909061d385a3119a1e247678ec91ff238e41048673042219041d685a91d9a09043a686610ef63aec2b48ecb0df610642ab86e70c7a1a7a466c673042229249c7469f919a29a434f862a90bb192c20f8489042216b40ee85a30b3616a40ef80551b4600b4744807f0cba38d40e5854f23a621748d591c1088d1e963d29284a52319e492d528183a202e293fc64d058608d24d3c97d134e136478a52638e92158a928c13d0286001291ec64126d947de2678ddca2ff0e7c2cd86c70d8a19243b9500783ba077c310862300593fee29e93b69e7f19d436f4f3b857651a278ed1f525453c0622484a49df319449d44ec5909a3a361688e8c853719c414d4e8d8dc2090a713c031254a031c0d0c1a10f69388e02892089c170ec41cf81df01d603bc02782c69b7b052c02280bc9b4707740ef8211010600b25d4c63f008647dc8ed42419ff219cc2d185a901062ea20d0c20b0f8e1b841218241020e18140d087969b37121c32f93ae9b2f133c7304d938bc207d26c8c07d1d89363600881209b1353249df8ed49b033afc78a888f1d4135fe77e8d719c8e) (ReplayFast.packedGroup 6 0x26da453ce99121a018475b8deb0252229c04948bf8c964e72453ceb729722e82172ce6f01a2077c008805b010601f40789209117e0b0c0918baf1d0a024c6b48e9905ca37aa347c1bb034639bc1d883a703be109c453868f0022016c03e82fd01a64824078812305220b0c0498ba91d06275c5d048bf9d7e22fc750468f914e134c0dd81a31cde1a3c22ac4551d4201846b3445587620e9c069845505f9359e32f8d66917f37cc09494bf117d359e73783b1074e034ca6082fc8d1f229c318842709a606ec21081a30d1e3a5c0308d67009a4f5470a4d6783ba077c904802d01e2048c107829117523a0a347c90d29721a3c02e8ba11acb04a40494ba18f6a48dc37088b52472389a347cde30d1e26de03088d4921b021c07a91610d1e048c0a086591d4201846c448a789a606ec21081a30106368c02688a70246395c094890d22c23762486c90d010604a44db868e921b10846d1804f009a020c76e8ba11219358e0948df29743048c0778291174201749ea4ba1a6f63782486ce1502523762453c1a3037610846d1804f009a020c3188e6f1742229c707929d1c561a8c76e8dd900ba2ea4148917e914f3a543db917710952176299864905220262347c5ad0b46166c2d491bd08aa3c52269c1bb03461a3c269801100a20134027885d114e243476e8b4d0c621a345d0c01103b622bc45a9177236a48dc21a8093012e017c0e28ba1246638225d0cba11bf12d360ed8e851c2e18cc77086590d1222d491b80970962071471d490d80220144453804f009a10847378b4d1d0a385c6f5863300ba024c3db9237236a22d411086890696196c32c8ee51dd224347704b4d8022229c027804d09ca10840438e6f1ac6055c07782911aca1edc91b91b5116a14cc94e91f11c1e196c66c8b4c9acb024c02e8ddc9ac7076c42b87bf0126025c02e805f038a48cc6ed4ba182f608825a6ce8f1d263a44486c6a30de219248fd48a783b6048c09a812b240e379a42ec4d30022217409181350256468a42ec1a309a60134347885d0126025c03081cd1c2121760d184d3009e013402880170d1e06ec91b88b510ba229c0308d9a914f48dc45a87b722ee10847378e991c4e3844351867719b247c4757865b0c923acc378862a90bb3a14740885b8c622032269c1bb0842368c34781a303be03c490482910246134c29987fd246e024c3ecc0611ca5134e90481231cde077c07882c30842368c7418e8100c2024c3da86e1117e134c91c468f837610840d18e6f03be00bc01a87d91b4604d4078829105863a0434791f309a7229c1688d9084973a1470b864d05860d7c11c41bb8346021c737824b09a606ec0178037006a00cc5d0885d09ca077c07882c310b63a1242ece6f03be36cc07882c31d0a383c32584470a6e2174748890d23da23020ddc1df03762d3409180ea969b358c0dd8e6f03be359403180930f6e46d40788b4d052214cc6d94b4d80c6024c3da86e10f6e46d48bb8e6f0d4603442cd85a903be03c414882c30a662d344868e85042219e420f864b088e1b0442e91b30a79359673781df1de248240a080f11bde0a44161805d1d0e024c3fc85329ac706ec09a8d630f6e024c0318e609ac704d40688e6f0b5a168c2cd85a903be45dc8da8d631cba03c414882c30a662d347444d6389ca021c737885b894e4b0a0ddce6f0d46358c027804d00220a4407381bb236a14cc72841bb9aca07740ed87b710b6024c04a8129038a398432e84510a8a45840dd8dd9038e376a6b2c1df03b6018c030805d1d3a37bc17d81169ac7013c026805101a2076c07781231ac61edc049809700c6017c0e292331c7d358e73791b51ac6385c742863304421b141a586491dc9358e8bb8b4d1096386a5a6c631082e018c32e80930f6a48dc8ef88b508a236e43aa87571aca08243cc44d39cde077c75d806309a61f6404987b7246e46d445a8b4d01e24fbc9104b4d9cde0a4416185331d051f660ef87d889a7018c0ef812309a600bc07544d38246077c07581230cba359c0688051009e4fbc75b8e8301de0a4429987f70ffa477c8db8451086612ac2eb84eb2735092e0d1824b02462d3475d8ec900c64824017865d1ace0344028804f1d6e3a0c26680ef052214cc3fb87fd23be46dc22884d709a64e6a5a6c1230b5a168c2cd85a9025204d45a68d63237a482400891609ac719746b1920901de00bc028804f05223a1431988ca9ac7197403180d103b600dc94e88af115a45dc8ef845109ae134c904939b0022481c6b14b4d9dfa482471180ef005e013c76882911d0e4a748dd85328497068c0ee81db049608446bf8b4d1dfa19646b7929d116a48dc049809700b6017c0e281b91c7d35be73781dd03be3b4420f8051005a2e8402d93ae969b39bc0ef80630cba024c3db87b5246e45dc8da91df116a11446da8d6f169a14cc6e3c29101e136e62eb865d0c624d946dc84329adf35bc2eb865d01a201440278ee11d1e18c49c093651b7312ac9ca4db59cde1364266929d276236cc028804f296d36ce0ef88a701d603c40a08daf858641da6bfc2111cde07740ef802f006e00d45a68ba109b2229c03d802d083e1f1ca5b4ba18b5a168c2cd85a903be1f1c7444b4d83be1f1c74748a783be1f1c6f047d9805e1f6222ac14122c1092e0d183b1074e0bfc1258ebb1d92136422a8de68fb3))))) (q (q (q (ReplayFast.packedGroup 6 0x2a8c0508a9688a338dc16d8dda886f208c484848304b9068e03b85a30b5201cc2b08ab7153e2aec05085751511016e177800500ee168c2d480730ac20e9c03a83b100e20bf402c8e6f1002016ca5c81a304ea2a7a02dc07700b5068e002807700e20e9c03a83b105fa0164a5c81a3156e2aec225846c875b0e1c05d42418c7e0902177d20905cb004402280048483010c120425d94d23afa125ce6723ee39820d1c05907620e7c5558a9f04ea0b120b9c14b2411023e021863f23b5016e75d8ec900e23a9a017ce6f005e016c0b981a3011e06ec79941a1a41201620b9c1a300b605cc00280810ce211842d185a90e96158c22b417380b6118473792c308fe397202dce57005e39bc0d183b1074e016c0b984211b4612449b782fd01a652e4639405b80b605ce0b98e6080b7068472b802f034639bc2108da305de016c125916102461f6472e81df006e024c3dc88211b220b446e280f0849710840178da30496018402e8de284970e9c210802f1b460ec417e8e5703be077402d802d041e401c0d081a31cde0bbc33886df0495016e0d081a31cde0bbc210802f1b46395c1d883a700b601f417e825d049609cc466425d8ce2496a125c69f0496077c7478ee11b8e2ea2125c1df1b8e10dc7408ba91d3106860b98e57005e39bc0d18641000a016401081a104ba368c03e936b049647f493b8d75135e369a12ec02f1cae05cc00280590342016c00f80211cde068c3208dc10062024c3da86e105ca01ec74e888f1dfa1a8c336825c85cb0eb4581424b800a068c043867100fa0554002801f004201647378273271e241a0d0c05b00423bc46d1808100fa06820b9c1a302e600c4019824b29964e2c6d4424b82e600d41258e5084bb1b6c2d686c0849739bc01781df0f8d05ce031802f034639bc0ef817309a6092c0dd9209028203c40918291058626045d488868497134c0b984491cae00bc0d1824b134e39bc12e821101a207740ef81db00f6481c0168123083e128c03180930f6a477c3db91771e2a35ac76a90770cc64e0431f84510956135c9ca425d84ba2332125c06307620e9c0ed82ff05ca047409180930f6a1b8412542e5889225f458182e51d41134e73781a30c821a8c26986c08d3f04d46b144d3834619b473786a302e6018c017864107620e9c0ef84d32412048c04987b50dc21b7c16893f30d3e0bf48fd80f1083e018c737802f02e648240918291058639745d48e508d3f0bec729460780424802269c66d0d46189431384d28b5b1a8c1cf859b1be905ce0028e6f034600bc0b983ad00f201ec00f86410cda0084351862b00c6016404987b523be1b8436f86db05a24fcc71b889d0e6e3aca1d6c66d0d460ec41d391d9000a007c320866d00421a8c31583ad0b5216b437d87110e1a4f248fe86c28b5b007c320866d0042499a0b9c06300b2024c3da86e10f6e001420c8e57034616b42d1859b0b521b7434f807f0de217fc30386631b9e46f472393f1018e1e6c0ae81728de3018c04987b523be1144378854f1c8d1bc626c854f1bb51b76031805901261ed48ef86e1000a01ec03c86dd08a21bc4447854f1c6d1bc6002807b00f235c236ec6630cd63aaa34fc44929c652e49f9424b9ce2223c7294241886645b48ed41bb892e472a017c011000a01440dd8eb708fe004400281bb009e3a0c0d18e6f048206ec36e8ebb002200140288eb7009e3a0c31f804d1c2a00bc0d18e6f04963a5c75f80610d3e3b249bb8de722c2048c049895b0f6d1a7e338869e8dbb004400281bb009e3a0c73781a30c82090436e8ec912323a9a120c267232a09020ddc01103460ec41d386f10ce621740dd94d0910f531c77041bb802200140dd885d110e076c9034887828223a242ec1a30de219cc737869f8c821a8c34f46f18de206ec73781a30c821b740088e9d1d562464a7046f1837600440028051034639bc11d8061011e1bc448c94b910ba1ed4370888f048619ac77e485d805e024c0948ddc8de3190436ec6a30cda1a7e36086a3002e0064269c39f0b3637d436d42e580c208ec09480930f6a1b84447898d1b0106ee0088005034639bc0dd824b00c219c4027804d00a200bc00b8011003239bc3208bb105ca134c7078e1f026a024c5d487b505221b8444792771c55134e0288bb100c24a8c3db87b522ee1b8444784d3279d1a3e148927689a7013c73785ff0c7e090c74782d1002e0064320839f0b361a8c36e8df50d810b965d880611cde385c7428ed5039a04d4951918d279a1ed47708ee50dc21a8c31586f11dd219a445494c11bd506ee0d182e5037511560be817915150b962d480110ce2006473785a304ce3fe4600869f1b0906ee0dd81a300220014027804d00a200bc7378e991c223a0431f824b1d4204d474a87b722ee4d1a125c671002207742d185a903b612444439297070e1d2c0dc85628377004494781a3837612240dd81a31cde11849618a94837739ac0d18e6f03be06ec26982e5005e00dc01a8033049603c445f8dae85cb134c0dd81a31cde1a3c17288a708aa0b9473784211b463b74028804d009e37ac75b8e171d0a01740948093039a1edc9e691b510ba3b92453c1a30376134c34782e50842229c6d18051009a013c75b8b4d024604a48b08dea914f068c0dd84d30d1e0b9473781dd03be229c8e188bf20ee3c5475f8ea10c66) (ReplayFast.packedGroup 6 0xf043b34f2187ae1dd278ac72b1231391e1df80db1c8e1ee2786d24303c50e3e1c784049c8f391c3f24e4b8db21b5c7254f059d0a1ee277ed2590f71108e21181969bb70efc6ed4ef587be490c3dc4ef181b64472774c3a505993b961df84049dc30efc3dc4edd8b2e158276cc5dd28893b566e988f29da343642b24ecd908244ac6f34ecb87c6379a764d12903e53b063f083111d7f210c2054ebb842a393a75bc3e522993acea35919f1b253abe8ab87c69d571ab49aa4ea78ebe0a2c1db4e238bc2388a751c1af25a93a8603880bc9d3b3a1489e4e9987fa03d49794e978b8a1da274ac3ed03e93a4e0ee833d227d3a462e283cd1d22079a72ec1151cb93a468ab91369d1f51fc40887e49d1b03d43314e8b8456482a3d2c6e70f493a2689880cb1c213a1e2ef91c89d0b452c2054dd98b821ae46ec4e838fea3a06280885c9ce30f841f18b5e9cd706fc10048cf919e01ec9794e679082398689591c6903b183440e4b3d967a069c5784e5d822600b2675c18100592db61009145037d2c6e58d8ceb033a2db272bc33f0df51e963d28a949ca729bc535862a9bdf13ec6f74e518e7a41c2727c33d0059392e1ea913f22a60cfc315481ba38e0fb440d4e4790ce375a721c7e11b69390637e83669c6f0bfc71b83029c7f0a341834e3b87c60f7c5b64c05861e0c446024e39809e4d32715c3e11c5538de03d88549c6b452c2064e2b87be3172713c3fb2311388e07f81f49c3f069c0f74d378f7234da6d9cdb306cd1fee45d87fa9c370edc8a9828b0c55385e081810116bd385660191c89c23080489880790235383e89684049c130f541ab93669c0b01442234dfd8bda0ff4443820122621cf403c92b89bf304c47bb4df589f643126f9c0710cc537be25492cd093d37ae03a824c9bb7376c6784de78202177c0fa4de38622312a6f0c8871e7e03ca462c8c50e1102262f683fd0111377636c862a9bb70f7c20288430fc21ee46a04dd981ba375e27594569ba71ec42044dcfa26e371e0b686fd0a7d371602793349b83069c2ed81f29b73062429f4db58b8a52126d9c3ab059936be16482cd050e0cca6d4c03f2799369e32f934a9b471d4c842446d88ce11b20bfc03f02fd0b9624482e49b3f197c9804d9b878252726cbc3c9294135b601d8d6c9b2311f49ea4d8980fe4c5a6c2c65d26c9360623c917a9aff11e49244d7b80ce4dd2427c47d109d229e1fa88a69aeb1964980463d8c5e4eb204fc63d013d35c618794d48e2b13a438a4d6f8bb6529a258c033096135ae1e294469ad300c49f24d6789124c7a6b1c64526fd01b6036934099b3051c9914c0180c24e7a5d9c03b25412ec6021933e974301049a34b5182ce06fa5a6c051248d1f4e03392528ddf10743e94507883a141a142c7550ddd08361068284934f0c644d34b038792263248cc5e11231241e1f5890690030f5c40047c7879a1f1a56bc07b2741097603b825c9577010c9c04ab780de4fca557c65129492a9e2de9450952f11fc92b4a95808233622adc6770ab52a4e0e9946495171724a1c4a8987ea4662448c1db112108e6326823883bf193c0ef4a8580ae4cda534c3d328e50db613a836c93af126c97249d181063fca4d7c3f12256239c4d749b787ea52324d7c5e1123207cc39581990ac5269e1fd86d9049245724c6c5c3294526062e19243294525fe2f385f892fb170c204914b2945256e8dc92c3058924661f8877c921b16f40bc83cd03cd241e2ec943491d30ef41888404917f16fca4247b98b861ee2007c0c70072003a454c5db033a07ca1c6c38d0809229e1948414913b41d43be48878bda0ff43c3485d895616ec2c948238e425102400c71b0ee11f6617f8303019644323e3c5c503d11ee606d81e88de3177c3c3878307ba1b3480881f48dbb1cec932469f861e2b62331c3fd259116b61ef84048b530f7c26bc30b0809134e024826d1e7508e602782c30471128e32494ae88db00dc31888dd0cba18c49108037115e22b48bb91df086a15bc6cf44518bbe46740f84437806a18cc46e417f8a4e0d2c0bf42ef80c248e2172c63122ca495a12ec4931b79092e8bb91b52579077e02a93108347126c94541a1808618fc21a417380e6058c0e881be814b1a8c050c6770db5027e1a58220813b4acc121405b80f20482017c63108fa2352002c02f1af6016c002807124a10016737805b013e001403a809d00e601dc0528909014102962d185a90ac20e9c1d882fd014a3bc412e8e410a9e2eca052ce6f08d6120c6f78ef51002134477e400588c20b94002918302e64b0c8d480a51de211dc76840a588ca11ac76a40a19cba1194730409f80b60b940ee81df013e00140b980a11bba399c052802d0842365a052ce571bba0e9c108949713a20b6c72940a185ca07740ef80b5014200b4210824a81430e9c108949712fe394c6ee82db1cad027e1d885a3074e16a40ed8077013e01d4039809d01360bf42b08bad16a2028202dc2e500b64824002405b80b60b942d185a900ee01d405280a300e201cc2b081a1074e0ec417e81db153e2a145498aa7033a02862288e3880b739bc1d885a3074e16a4177800500b201dc03a807100e60bf42b0805b034602847608ebb1c7210dc2a78ad681430bbc0028059074e01d41d8807105fa068c02d80770b4616a403985611cde076c557843708a2)) (q (ReplayFast.packedGroup 6 0x43b4a57812923fa3c7e12d8f9a856b0fe40ed8123241613ec90c8015044a3c7c15a91fca737059c0fe43418eba0d041db52bf8c3a188c36d526587f2076c18c82872472421c3ac8cf3076e454c9c7926522a20b146628cf11a6e1f7c47392bea4cb421c6799239198a34dc3f2886724c94e3e312802b06854afe11286bd07d60fe418c828704b2457417e86cd014a1b6c72e92530cea059c2b28d54a4cb076c1fc82870eb20edc09180d124ca1ab495f8343266f008c00a80eaa57f1c343b985b11bae3502932d1fd0ee208949e391bd804603aa759d12b11ce3aca37ac6f5278e46f400a920a9a6f0f149b28d36a4a7176495f5215819a0b2a782c3bf1e09376e6ed8c90a2db44f489b816d271d376e772830f1bb52cbe1df9243165d3b969bf8d1a9d334d948ab8aa69ce3452c9b24de3879a3b5268ed2091ad533ce2e59420998f12ac27584e095e32bc46af4b4582fa4cda578c6d5192110360cf920e868f0f4420a4115989604545f741e3853220d208ac40d03c62bc42068347070e378c1fc80d902462d147df92f50bda0c14909811522da0802578c40d198e078e68d8e3b19e24cc41c380d9079223a4420884322561f8495881e302ee2bc2663c347081a30141848387168b03641e492391ce233cc6638d1d168a0f7c0bb88e92296078a738d239198a346c7388b43108605dc3f081e29ce30f947724e2389f63f0a70bc10116ed35be0808d6e980b03cc17b92f496cb170c6eb48178d5a51b2206c40d102e0d1a0b0c17102c1205e1e98bef0b170fcca2d4347989632442c5881702460cc460281231cb20a0c91c80d91f7e48547fb80ff16ca2ddc7388347108623a22c5c58b24a632422c5d239198a162c6484b938ce218aa2c5c8171726162c1f68b908b17385c141858b1d321fb43668b91211617340fa4b939abe0a0c40b8b930b161fb47118b90902f205c6254f298e321dba74cc2830b164f8a40bd239198a205c648458b81b21f841a3858b2909205e932939b180a205c1f083e719a5205e07986cd0506036479494850b160d1c40b8e9905d93ca614183fd0fbe20547945265a47233149cd8c0519224e7c14180d907864994a4281e30b1605dc1a38b43108623a41c38bcca4cb4e7c14187df0fc2205442188e924ca34729cfc3e107de347259bc17702fa2cda9cdc40d07a60fd420a812307060cba3f3c3370fce26321a3c3c90fc2203c3cf81e3068e0a9a206cd5d081a312a9c7c6fd225d10362068db50fbe2c1e8958b91256233c2206cd5d17de4dfc998923907b60e1c58387e1108610349c79086881b378c2068d1aa72b0f7c474538f83b61d6c1fe85ed25ea03cc1828201233e4e160df816705f30edc147c2f9051d4e063ef87e3106a20a4a334293852620d29bfc38317dd483e1f58731241e241a9bdc293072d4dd61f88de6a6db191c11b450b8e1e142a9b5d2591b251f6e0bb87daa29f191c1644845908a453a9b4c17d28e14d9e38e870f1bb92c1e2e28b06908b21142025365878a16fc0be81e6a6c717140be942ca2ab0f342e287e111b64552759c3f11d652c1e6b58db5160d37061f48dc0a2ab1f1c8aa8768a697142460b534780ae4cea9a0c7e310520d3299fc1a70bb60dcca0d81f2a66f45a41a75335802a007405c5331a4723312991c71d0c554c7e027935a8e17009400b80ea8e0f2ddc591819b19a5180638586010e0d377636b8ddca3f700440c751bd85fa0c0c8de91faa62f4ae43ef53118bc20fc40f9472787ae1c9c2e587769b270fc46c94ecd9d9a1012980d14b11d14bce204912d1fe54bbe35c8d409bc7378c68d4b8b833e066c5c552e78d9a03d418052e59daa1dfa96ac21304220bfa966d41b06e1489608c9496855b489415652c98c9a1b0a95fc7310f014ae647392b90d9a51aa95cc75307d244ac4738d9306d603d441a828106054ad6129807f05f94ac61f48de686d70fac2f0891906d607ca129c30304a60bf2950c01102353a3600980b8851f03341474df383323a3219dc33b106931a66f980ba984f0ef42054c05980a309c634528f808e063a613c30f061a309a942c3e50f1e102a11ec23f047a515293fc079037149b62f58204a42b48540089212a4cf44ec89b526587de040ca3a4abb896a2aea929c30d18952e4e1f683ef172549462d385990a75491e3ef83ef2256388a91cc37d17dd48062759200a413452c2045201820604e28fec28706320b1a686cd0d164547b62df91ec965f0efc59785bf1a6d44368c68045221934360bc8d0ca3ef1774a1f4b2f877e34dc0f387b902f22cba8f8c5bf077e47b60bc81e6a3d701c403a82fca3b31d6444380f30bda19d421151c1888e4edc02882c4a37b186c31086daa36f0f343dc4e57879a44f2388c50f0e721c4472b4ec987e21784764946a9be701cc6f951a5820640128d1c19f20ad467e10080792261465646c88e7120d42768418ff705d242728c6c045017146261d582c4a307176c1f88907034e3b223edc3cd0fb644f28c0c82f0fbd45fe03892b0a2f701cc0df516d802a06fa8b0c303257e0bf28a2c07510a9443600d80eaa10b11843454e4b87f6392a83ad233266541c61fc913ea00f066c1b94ff38bc24722799c5c109721da2126d2af2302093403f85649e5b0f7c2044e4182da3902467c5ed07fa233a794c0f325e61b3407a82ec9e4b) (q (ReplayFast.packedGroup 6 0x1bc3d0531d80f24c7296ac04327311f6696a87d891bf0fac46f435387e20d4a4c0c3c913014f561f58c54867b0efc19e4c6187ca0f841ef8c6087970f2c3b353cd879207a29e4c7e126d54dfe1e4937e867b48240f4418183020cf29dfc64f088d455e8ab8896a7630f8c4544f6587c6478274ac0ff1d291fae3f585f29e9f19fc3154f4b9eca3d2c7a7812f1f494ebe38f822d0ca93afe3b488db07ca3afa9d4c5d321294e961df9094a743183422e539f8792079a9cdc3d70eed4e3e90c88f0913b22742f94fdb8d723f6a011c023002a03b29adc20f26b53a2e1ea82c71d160b2a9c0c3e51b45033606683b6a6ff0f34615497d879225f29b5c3bf03d14d6e10982c6a50b16d42d98cfe91170f04942473591161cd29a9c6ad00090cf6288833ca68316dc2d98d108d6f0f5c35b877697570fb45d5433d867a4d4a99fc3e308154c8e542853b06ca14e2946c08907fa4a3298dc06113654a3694682009c370f5470d498d87962632979c7e116054bbe325843e9c0b192c7024ceb808e33ac05f4f4b8252049c7a552e580ee012405e47eb8fd607ca970c3ab073a0d9a54fc1b10ac12a7654e8a9ea54316dc2da8d06a4cb44ac8e44e4fa2a6393c1db508f85be0b6c847521990fa17ca54fcbab153e2e7254ed2191539494e2ea83e3244b17cc3f581f49543032c02280ec953f0c345504a9d953a2a7a90cc311061e2e6a8ecc01b26352a761858a9ca31f4d948b4d2591b81457e00e801103290b861f682e08e1f1c3c991513d9606452c6134f298b963ca289dc17d27024d9288ac1db1716081274bc17d26824d9259bc3cd0fc2236c3e38e9701a22cda170d12b105e20d40f782e106e12cf619b87da96372cf458d480f87d2203a889c0950ff2476a303cd0d0c0e18aa888c6510e512e2e82283b6822f045c93f4b3d97162cf2883c3fd060a06fa7fbcb770df121161ef88449d1b01c474681189ecb3efc7b281251fed43fe9ad82370c9a1dc2876c0132541438e1fb8346a1134cd48bd41178046007408b46078c0e009c08b506b8d7e1c5c3b8504582ce1be637c8342a0430cdc1f4933e8e0f17740818706a02b0f142df9422a00f172c29c4efda276478a71dce71080938d61f592529c4f466c6634e17a80a518c3b84def866e2d126edc3d319e532961dd834e98d3014c1624a6b8dfa29aa539c3c10ed10d268af834894d71cac3a749a785a60dc237bc67b0ded203e3f788330ed51f6e14183c30f3d1dae19b90068e0f1b546634349878e1daa1a0c11f0d010aa6407879f06920aa2113cd5d25de312a052c0a517dd045671a8d6a814b376c08a80a526fe0d0411343199dfa379a113c3fb02461c1c18c89a70fb629ac3c3859514de089c6ae8a7187b24b82535ca6f0e6e089a3edc3fb0f0a1cdc3ed49a7804a007c91242279bba089c6ae83d90d7e47f23edc12307f60c64143875b2472389ca3b915d0b46091c08c802306860edc1ec8d5c8e0f1c1c1e083fb2472269c3c38785198a29ac5378b910b3a16541f18de719e21fb419b87e1049244f43ed8d4e934f0fec182872b1c7648e46628b911aaa33c46f38337034e5072383ce170e0d1f6e0b693670a791c1e2e29239194a0e1c38343419bb60454052923902461f6c3ad83fb03b629c407986d7110e17b44d38319050e0c1453992f504021b7417d82270d2e09fc1c3917b002a31a41a0864b1bdd29c68a983d914e129ce539938f1f370f641db47dba47204540528ddb01e6221c6628a6b14de1b5c2f6831907f61b74113869725ea080417d819904fe0e1c04387db16853d8e16286a31e3f19343604da78bae331a5a2c3c5168a4d92686c025003e045a669c3fd0eb6076c8a98d0d22f12dde011801d02352c8e39e92408e0f2ddc66983e90e0e2c8c0f78d37a4b235aa686c6bd23b132f606882c4966f1ab41644b2f87ce50ba583c7e50f9e480244fd1691ad51c76026818c814b02946af4249878a4d948b49368814b2fbc6ed81150706029491c8cc50492346c1f283bb08122c1c42046f587e24bca124d239070e421c1ec8cf30322048c18c8cc514de1bd467883eb0e3a04a459b8f5304e20e1c59b8f5304fa0f6418c828723fa0b1435e86bf0e1647041248b37204240ac81280671b4d092612482650c561c347b1471da47206445978d0d20451bd65c8936b1a6d1a4e1f292e48683089c90582c8856b14ec29e871d088508966f1877e814b04541c180a507b20ee4843923919e20fac1c38cc51a3635745a185c51a3902966ed83f90706045418c828724ca0ad437a9151058a1af411280a5231e405417e40a5a472076c1fc82870eb20edc9c786bf0d7a454c18c81231cba13ec90c834102ce18ac124869322ba029433a8cf3222a438c8359111220e470444f846721fd1bd691c83f9050e0c6437a918f05fa092465e86bd0db532f614383f903b61d641db8cbd21121dda65ed39b278d1bd6932923903b60fe41438759076e0c640918f9b23fa1af435f84fb2432482c37a907700a20134679911321fe4114294834b19790ad608a8ddb0706499415a8f1ea02b092436d4f1f822a376c1438319058a089c8a883f9024613ec90c86c11fbe43b4351812f1e3e457215ac1151bb60e0c93282b49f37044c11280ea856b29bc6ed83f9022a0c64143923902460ad48c782fd09f648648ad9159202a) (ReplayFast.packedGroup 6 0x33ae36a8d309047396c72a82dd1759155e1a08647251239cc26c8dde88ef0ecc1d08476875f1a44315423186824f5a0adc23102b639942398d7c8463056c1a0804904624db49a383af297e3bda23bc14b029e0b2a1d7c15b068208c49a3804926da0ebc2338e6c875f52fc76d423182b608c42308eea8463056c230834107660e841bf80c10296053c732823108ce397c5428909059508c60ad823100e201d4039837f06821184060814b029e39941d9802107420ebc722836d059624242328e3c875f39943af875d041e0ebc7528de50c8e18ac33684d91d590ebe73283a907660bf43af875d0b42169c10783af1bee37a4323862b0cde19b42b48e070aae37fa1d7ce650ebe1d741078e6d0c8e18ac33684d91ce508c60ad8461068208c420f86130c3652fc34e8ef708ca3b6a118c4610682012405e83b30b5608c423b8dbd028a033a118c3410092118405f80bd075e169c107802d1de611dc6de823119d607540b5447788c20d0402480bf02b616642d38477268e208c9d34ef382b611840a78eeba37211de775847708ca3bca775ced308d63b5a0adc4610682056c78792e51dd64d5c0a791b9298d4d5e230815b1e1e0d040248077017e4b9421083b30b56083c9ab825d028a033c016823103024b3a118c34107660e8411882370c9a0b2a9abceeb298e11840ad8f0f0682012403b80bf0b32169c32993470ace0624061853c9dd72e4c736415b89122e4c0ad8eeb1db53c3e0ad8eeb1b15056e23e815a9c4b10841a083b30b560e8410792e504ba02fc0a780cf059600b40c0823082b72e4c230847f1b2a01dc9ab8341172611fc6ca846100ee01249728421041e3d3c11b8ea5001e11dc787400f84160d1405f81c5082e0ecc2d58145029637dc6e480cf00ce00b4675815b1c4a14940074b93841e191c5c952f98cfe020c976c4a923514a5601b93049e9f1d7c3ae84211e9d49768bb8a96a2c714e42918d26a223346436a8c66868309641a0436586ca08e275ac42109021d7c2d583b50b42166410791111d6a1bdc3288eb125f22a5a888c4810c6200dc3ae87590cb64eb492588af1c2645dc1af922f23ca14548888eb0868339541388d7d06821b84456916329b148be318848124b9458e24488d09e2f1a34775c46123710d06a6c848929b20d0478b8eeb11a13c5e01b8e48868353641a08f171dd6458c73a4eeb80c209aca6c83411cb622d491b9299115a477c447923b05de0b447718ded1b7e032c775922f1c7a01e490e8ed323fe4c642a281230116024c0198e18a43b1d7c3ad94bc9dd73b8c3af875b29763baa8b1d4d906823c5c01b88af22ee479278bd4b110193926318875d0eb20d8432887290a2a10d48b1880c868309ac72d806129b2197c139888f0682487478b81351c920d841af8f3d1c5a18bc01991c38d124a54a2d4e4980c2223c91d8dff0ca6107c32f82450ebe16ac1da85a10b32083c9ce8f410dee3bfc9769299012e374411c8f351b3e22b48ef91ff033e392403c91c2a73b0184447923b1bfe52e4395922f0d02392403e91c31ba24bb494c51c380c208e40658f352386367c0b188b51c5a48dc0198092a43b4874a6c4341a9b2197c91d8061111e0d0445688b5246e4a649ce921d85de0b4490e539da3be194c6ff8dd1273a05040658eff2632474c03c8e488683018444794b90ca6107ca6c82730ebe16ac1da85a10b32083c1a086750dee3bfc46087491e790d06a5c94db0cee0d02a6dd4b91c021a021a0d4b905de0b443ad8340a9b309cc7364b938ebe1d742108b92a9ab013c15c94d3827e484a018c0310262024aa68c65f256d533e25d8432a98b1d7c3ac94c4a9971d7ca64c75b0141531615d92c88a271204289455786de155ca6254c788fa120c76b54c585ba316aa60c73f0abd52fe238847d1da552f633b86e4a97719d437254b98ebe1d74107841f0ca618aaa5bcf35253a3b7aa5ac65d0cbe3a7aa59ce551cb648ec6ef54b18c6218bc77346e38cd61f4c371808ea95b0f4c3b954a9853e476a45bc8b72475529e03382db01395296327941a9c23476470854a38f22514aa50cae70d722b728b9c63122e55276323826f057608ca35dc6a1054a1aeaa4bc35f2451027632f809ca8ff0f8c1dd8337080a0b844204e4b8eb6392aa3ac3d122a9494e08084ef24a51dd61eb85c90ee951ce1fb8786a8e3179c1fa8200a2270a7c889531f86c24c7aa34c53f0a12150c29c859527ed150e03980470a85519609184f88c131c2430486baa53300c494c4e3984de38e2a31c0350125516e03080929c730ae471c488391061562941c54523ff19ac8ff48bd897600f445e9282a8af465c17e545587fa0802a28c51f0dbd511e7429118a71f174c9c79452a88b1e4466554418b8e14e2a1fcc410d7234e2a1ac5e327ed50be59880e1161122762e9889c84a301d412852d18a464b428fdc01d23f5508e5ed8afd011a2aa2a10c5c7287950761e98770a837171c8974db387aa088c6d9540d9cae501692c81f2a73735ac92c88a8881b0cdc2064dd39ba6228238dc71b27354fce1fd8784a7df19c422b53e58d22127a9f1c10520214f7e1e281e6a6ff0efc9bf506b87b241aa70fc3e91c3d3b661f78ed8a733171c4bf409f807e027a453c3d1114d4d161e293448ab702042ad43b187620014356839f0595032603780c88f43)))) (q (q (ReplayFast.packedGroup 6 0xbfc0178e2f1b3100be0178e2f0ebe532479a402f801e056c1a0820f005e3b7c466864d298a2bec6df8f4f1d720a4474d813305ba47ca017c659001e056c1a086310d0a22bc8bb91cf109600bc4c793c51c3100be0ad8659001e18c434288af22ee473c0248341041e47940008557119a1934a628f4f1b7600bc6db45579b9a26142688dfa85ff1504210800f02b60d043af83b30eba0ea42cc85a7041e3c8c76d8d95119a1934a628dc91e9e18ac76184b71d4a19dc0998f2705fe0b746388ab908a602cc63c8b0f0ade2f5c29c8c768a83397c00784b506822f9a183ceb10b32169c29c85231a71003e1838e69001e08c40ad875f0eba16643ac85a7041e155c7698ef7082e18dc323938b17ae38742a08f03152a14a442686f70c5629543b18f0a8def195c336866f0ce63bfc7838e9f0d421b9c10587988aaf2e4c736830784620c1c2ab8ed329963b8a2abc3071cd2155c37b48bd80e64a0237bc6f7117a532c6ce48bd89264b1c73946f7801e18b4118815b1b1e1bdc8bb88af0d0a196ca5a92bb1e0d155e341823102b6021c2ab8bd71e0616642d384a522c5155e183834117ae532c79e90d91d5a197c172447780c20272183ce6908ee208c45e8659001e18b40ad8341175a22bc45691770dc2396c5eb88d3060e362c6d08eeb152a35cc2ab8d78860f2f5c8bb800f0c5a056c1a0830718023a6c7588eeb152a36dc70985578572525a183c00f0d9a45dc1838bd70c5a056c1a08bbb17c2155c1774be19d363794775807d24be36da183c62d02b60ecc1d482d1060e0bbc74d8eeb29aa36da5ddc62d1d622eec5eec2d105dd2f5e1a0875d0eb239525ddcee71c063bac03e925f1ba9155e8bb87590eb61bf42ab87630daa2fe25d6c00f0c5a37fa45ec00f0c5a08c40ad83410b32169c45e8ed31d7a35d44579177118e3bac4258dc31c3a0ae49e2922926463c0c1a285230c0210bc35c8c40917b0d042d58e5a88ef39a400786ad0682208c45e804900ee124c972814508ee38949d08234917b39a44118659001e18b40ad88bd1b161a2445686e1155e234c74d4aaf85ba0bba469c34121b122f673488230cb2003c316815b068222f44698d73263e36848b2815b0682479400088d521b2360a469c15b0c5a22f418486590d5a0d0494e88af22ee234c98f82e51ce9234e0ad834107660e841658aaf1baa2a546d6835f27e9208e1188e648def08c4769815b0b32169c0618f03152a387429c8e2c801f08c40078e2f1df502868fa945a801f056c1a0875f0eba083c2108b9301423b6c79188cd0c9a53146e48f4f0c563b0c01e8ea50cae19dc79382dd076a3654024807709264b940078236876b04bc030937281431d7c3ad80a106820ed4a628edf1e6a19642d58d99006e3b7c0ad83410c7a3ce49e2924b1c5118f697591e48b57124c0a792e4876b0ed40ad834107660ea41078edf1dc63ae43268f4f1d360bfc16e88d3175a01842498d8a876b10840ad83410ebe16ac1da85a10b32083c41194b7253a23343268dd11e9e1bdc01e8ead1e82392431e8f3c904722bc8bb815b0682208c79a88cd1ba200f442591e51bbd208e457917702b60d0432c8bdb092638bc1a08d9910960b944114afb8ebe1d6496449938092261609e920a875f1b94771423182b60d045ed8e3d075e08c40ad8341041e191c6be8ed70ebe1d744c5862b0cda133477143af82b60d043af875d041e26144c9864715f612d41d78bd495f7264c5ee823106821d340b685990b4e150478d852917d1264e118844902b60d0424f8bda930b08c43af8759130a3c7c789498597ba05b4118844902b60d043af875d041e494457d86510a4a2f5c4c9898495f72f740b69251046211240ad834115f6263c2948bd7093e38bc7264afb868212dc5f0817d02f22eec1bf8afa97bb0d042cc85a71c424f1429c8bdc931f0d0479c88cd1ba90ebe4c783ae97bb2f74710823106824f1478d852317d13bae01e94ce9c5f1d7c3ac8f1e97bb0d0471093c50ebe1d6471784b517ba191c3608e4d8c8e0d043af875d041e3ce4726862b0cda133479a4e4d8a46264a722c09324ba1eda5eec4b517b938f61188449093d2f761a093c5046211240ad875900a60d7c3268bdd1e7138be1a08231131e056c5ea84490ebe1d74107849f0c8e0eba710c2310892056c1a08e211c7a2f549288be10942148c0618e2e9c7b0d0425a84b71c3338a44668dac97bb127c5dc4985a7ca18aa118c3410eba1d6472a823088db1b545fb42319dd61974118844902b60d042cc87590b4e14e4a58846d1dce1a2c45686e123be474c71e89850a4e386472284a506be2ee24c2c5a70b3214e40ad834117ae129402483b307522f749998145029e52ca236ceeb08da169c2cc85390cba056c77785230a4a36847178e4523a239344c288ac9ddf169c2cc853906822fa2775c2311cd9395632893c506c249443944e45809207448e64e2d8682014c1af8e2d0c9a11dc9fa4bdd80ea4ccc0a2814f04a637aa5dccbdd17ae1c145dc4e2d80920d7c0eb8193a66a064a703c015002206fa6ffc15b0d09014e02993889bd3053c0604ddf9e7a4f147164231846235f632383410ebe1d74107899f8d22267c31548239c524f1479c45579dde495c7a1423189f20d0432392891ce60ecc2ab81470682191c94483a9046219cc17f815b1045) (q (ReplayFast.packedGroup 6 0x265a4c2c019130a29ba716c00f058938a600c8a6e9c4b389c6f34e218f224e0250fc4e909da287a70ece0f276138663f0889b081d090614f8240948b04445224e13804e29e24e2c9c514f1380ea438b029af30f2415081e892f3174c2ea89788ad3188430d85690db52eee18d8bba924b42cc2a790508ad300640108a6e815735e4492402b82224bd2010c0ab0ad20ff42f6898f005600847354dffa762297e8968f108ad3263c4a68021131e00ac0dc85690ae6297a2b4c421084a17a439e85689bf725346fbc57914a1360e3c99252931f02ac6c18a5f14f22e4c4c744a189ca12846c54df18f26009a6f6d10728a9379622584da9bbf13a42f94dd58d9a136a6e8c3fd0609235e2dc88d69b9f040c6634dcd87da4e6a6e4d1c70956041427490109b731c846dc4a9f8842109454f499fa5ea267c0794dc381c23eaa6dfc42920490d0e382903085f30d0c17c481b8506041440d4dbba4b24d926dbc19b202d36b61fe948c9b4311a47b64a9f8bd62a7a6ced14b03cd36661e08f2c9b2b331c43687de9b07360c1c28a149b1f1ae46cb4d8b89de24926c1c0190c42186c3098625004e1e4c7294b0f89e217ca513c5d32945267e08886de8c5309d411b40198c52006431086250c262c3c513869b133d35f62f1855e803335f400c8d83142a249451d8a790b8212ac3a883c1004e1e3c53f85e50156505c52f8a510bae140497f87b89b0735f400c8a15124a28ec5458a7f0bba1d4c1f285c90bf2178c2f38b9314be25c45288e831bcd35f6210841f131613d424f4d7992e203fc4f049c594761ae44e24019803217ea4c5cb0f144d006621080210032107c4c584a509ea0e141c180b89aeb04047f2498b961e0e0c4c54d7387ea4f2a5ebc2750d392eee1f991e6961f2c3c5eb8bba961f2c3c210827d1aea11946b94d758842107c8538471214531de31c94a8977731dc2108bbb1ae711f485a4c77883e119423890a698030a7c0474be187f252325ebc4610c36184c34e4bd5942a1e4453f4bbd8e96221a5ddc421083e428a5c9c71917252eb653f878d14f12e4e20f8425200d02ae2f480aa961f107c587847308ca3d9a587c4211ed2107c210847f21451fae2ea83e90fd52bde2e88838948b0fe4898475f899a434a013c027084242ec232875e9467455c5814a2f95f646da462c6e90a0f141c46248bb89ea17ea013c0270ebe208c52840279176009a469c3f9040114a619382230591009e0138af68157108421280aa894302cc25040278a521d7c013889b0fc2236c3e384bb1955009e01385c5081d14a601385c50a5217cc2e68a328a531d7c20f889b0a52234c5174a33884210942f985cf0ba628cc0558a4495f7036ca134027804e289a52ac3cf0829212e1f28408804f26140138af70056006445d818f083e28ec528894d10964772013c4e5083e108425080b30ec218843098019004e1b040758a3b1096295257bc6210c36184c3128e5294ab107c52a84b92151295620f8fc09327297c4c7c56b14a126162748a3a91a71f8446d8dcf1cad212e25b84b5109514a63f088db1cae14a489b48bb883e10942e388bb0a761bf40b68e909177107c212944091731fa442e484b9d5e32aa411c5230a4a3a423afc41f21611d7631c91128def1834a554609915e22e446386088ca32ef40bc8af68b4f01d493d455780ba04ac24380928a831b848ef92e90489118e25b846287670b2461843af8c6e3baa1a0c341209e154485c43418a9e153482b4307860e40942919030860f149c29290ac85cb133c8024231808610d20adc5c92959003e1a0800f268e0d841a0800f0ca6014c2cc85a71ff504ce1e6914d195500be24791b8801f003c272802f010e208c5c992f90462208c5c9802f001e056c09982e50c5a0c1c75c8e9b00c211dc46a82d1243a3b8a183c00f0462056c0178823172604cc172929522ee22bc6cf8eb485cb3b6c7618ea5006e18dc25a81350143028421941338462208c5c9802f010e003c0ad820f02663b6c75280370c6e12d41058433109a2f5c79583af1e4e0c1c33282e4875f10843af875d0eb619dc8ac862a860f37dc2688f2685cb3b6c31b841709ca01f41728f270d421e643738f2f0cf64bb2172c2f7243904ce118802f001e056c1a0875f0eb618b41728e9b1b3e11dc45682d10dc204cc25c8dbf1b8a53543068ded18020eba172c00f046200bc0ad84b5252a45dc4578d9f17ae0c1a118c82317261084017800f02b61d7c3ae820f026638bc76f8f23006e12dc3188dcd04623cd433b862b0ca23ce41728ea90cbe018417f8ec729aa37ec095926a85ff197c09a91c285cb38bc107875d0ebe208c21082311e6a19dc31586511e7200bc76f8037001e056c1a0808305e6447c7638dfb026a017472242319c5e3b7c4118b931e4600bc107865904623aa47a7865105ca3ce2118ce2f001e04cc76f84b71b9a208c5c98f230c6200bc01b815b00c24ddc46a8dfb29aa3b1a099c02f010e208c5c9800f09ca12a40ad834117a900be007823107660e84107802f0c8e2e4c7698d8f06da15047178efb059612d417f8eff132604ca17fc75f0eba0bfa2a0c02f04622e4c6c7836d05223b4c323800f02b60d0410794c51b8a3bec6e18637096a3bac42888bb0ebe1d749378eff05ff19b451d862a805f08c40178e64826713446f8402f8a82) (ReplayFast.packedGroup 6 0x3cac83d829d21353cae15282a120e53c9e4f3870514553c8e06c897a8e871d0c1ba4f1f8ce24a7a78ed4a115653c6e2778a909e2717bc9e18b3086070c0c72482fc9e1f094c00dc01b002203aa601cc0303e53c2e2e180db06793c1ea0b87289e071d442de880a9db70f84185913c83cb33543c981e519e136561fc9198904736543dc41e599aa2dbc0f28ced0bb61794a0b8a8b1db6339c67a87f519c214043a8885c83cb179439e8375287217ec54581e50b2e33d43f0855f0ac633848db808110464b12780ce610fbd3bfe1f283e119ee00ac62f484b9096228277dc3f9022207f277bc73b0db24fca00cc3f900313bce25584eb0f9e219c3d68137097e137404384271e01297e1e08a5e9ddf0c2c8f14eeb99ea1e3c67b4ee78a2206d42b147418e861d043154ee387825132760c3bf01b23b049e64edf8f2226126d3c10518bd07964378a8b19ea1d442f285f90bf6171c6738ce11dc633542c483f706a22b340f28b6f236e1fa476f85db1d01079636692f503ca03d4a468da719d93b8e67085fb09ca21bc3f68edb16de0ff497a80f301ea1b3425584e10bae3b7e1828cec9db73b7c76d8cec9dbf17942fc8ce10b8e339c5458cf50ea2176c9d88501163a21743f4936506fe327a76dc30507f6471c62f4ed78bca51ca6cec3bf1b3a186a769c7e111b645b2763c53d25ee14e2761c5e71121240e36a8da2904713d456643758bd21e0a1a3c3e5077617143c78d1c8033179c8cc80190401079658e919901ea179c8cf82010b76048c4ff80db03ca1f943e78867068e317c0898ec3095613ac6eb81b5097e04e4356830917860dd466a8311183e0a1c48183d919ea208c3c7830519ed0dd61ba917d11c2327c67a9459183d0d1e7638309061e0c3466a8347183d3b1e2dd8b1d01b62c1c0f24ec3963a06fc0bc801502c603ac7d54ebd8b9217e25d7c5c90bc617d47948719283650f49fb8055175d3aee3f088db1cae450c3b34eb98bca17243c381970f113ad69f191c69d632f3c5fb878f17e902b62f2811e814702b4051802c9d5f18c403093d10a25028601b847b01413ab6065804d00313aa65f78bcf0f262fd2752c3d914e241ac8bc86bd0c55065e33a91790d46065a751c66d252d3a7e033888e9d37128c35187130d913a0e01f8689247e22bc0bd932c846318fc29282309acb01746b24e7580fa11620d2d23b23f20692739c6a30cee18aa736d0c3200a04ac7ba4451820212ac27584509cd7178c96b4e69a28e505a380c63b082e023c11087010d6139960a092129cbf193c3bb4019803244ca70dc0191c351ade00c86b69cbb006475d4e4f8032393a387c0190e1d396e00c8ea29bbb00646ee4e5580324d9a726c0191cb9392e00c8e4a8fb300643ec46dd80321b72724c019295d128e00c84a29c8b0064a4a4e3d8032462a717c019289d38a600c92049c3300648d941978032065a315c0190c5500b600c802c957711ec55d4e13857a534a6fdc06127d229926fbc5e90e7a1e0a6f8c1451d41362e03b92d284af095c86c4ceb826a4ed22d5c26d0b5518a6024862897f73c749e74bd58cd6475c9904b5597f604145aa4bb3809611025c9c03500be0252125c16303a2011c1254a9f8f623cb2542d4070ac129fe6648c150d7232da537cbb323ea00c2333c06308e6199a532c06128c528ee0a78a1f84ee02f24c9c7db1085232e31b8043053e232a4c7cc8b0daa35624bccceb18e525c60938612881f13bc20741e582f20792481c01905960b1c06591a08ca3015c54293552675184e14e8902894305dc328441f802a48c2010c4ed1a49006600c8a6f0042263c20f44219db244a48e3441f803229bc3098a7f0f2228ec4bc80210842107c4b88899132616e425085f2932725c444c861314fe00645378791147625e42dc8a1f0be525c600c8a6f0c2637c42108a7f11ce289c395912b12e2445c0cc856514ca2e4c4c94a658aa2299253cc555107125c64b88a3b9c52184c6f88a79172600645378021153e264a013c0db1c4500860138a3b003229bc0108bd4947728ec7144bad90823c42587c3c10811294644c88e71db128ee51d8dfa947f22843d8861a94772e4c7094a1582220fe44f0c287063a0c0a4c2c3bb081125360bc939e90971ec478846258bd62912310c5e50f05186e1df884a8c27009c50a4569899a430a055c0f5161d009e00c8a6f004e29446ed83851bf5009e055801914de009c0108a7e815700642dc8a6e804f02ac4b883f1003229bc2ea8985004e15a42f988992256239c0fa80f5098a3b644f040ab8156229c01346078bda422a055c01914de2534310861b0c2618946c58a3b0c0e13ec0558ffc9477009c18d8a3e929b00645378021175a0e1400c8a6f147629444a68ddb1bed2eb600c8d8b14dd28ee53f801914de174c1fa80270ad2186c51d85b50be622644738ed913c20c6c14383831c6d0ba684890d305d24012587d08f213928fe01383d10ad2186c1f982870b1638da4e4c5d3161d10963c68896804f1094272801914de2eb46ed85b914a2009c4e48e19160628fa5d6c385003237ec5374a5180422eb24e2c3f11151265e7e4907d054a43324c5ceb322691e161fb8784884b262c20f8421093e188430986c5130a10944e290bc884b0064537869b0842188430986c5084a376ca36941d0b2a1d1c528855f0ad6))) (q (ReplayFast.packedGroup 6 0x1d2453a8f4f06b7252453d83e50e6a10941ad941b149923de06c80db13691c0e38185e50fe6505c4a48a5b0ade293241ec19f20951c0e38187f387fe0dfc4b347038c3a189c3a283ff12ce0df4014801f037e1c0c1ea87f314062984540894f0e62468a3f9c3ff12ce268c39ac3e50e691f9e10a820f02da05e41b3872114ad1c0e1ff896706fa00a400f81bf077e1c0c3f987e71fca26844d1878f081221044738907127637fc4b047f38fe626841f283bf0b8a1e3c204884111ce241c4d58ec112211fce5408a07139624ac1ef93011b691f9e2f383ff12ce147c1008c61073226844d18735877e085410785c50f1e19847208d9c8e070ffc4b3837d13291b962db840e8da33cbc7e386c39e563ef414f8fbe8cc3499c204434f83b60d3a212c3bf241247c21e5cd9325ce51aa0aac5d50b72102419e8841108e0344895887d03ea17cc07a84e502a90e860b6941a8703174c3bf436f8f2229ea1a7c75b07fa454a149c0ff201d081e508908f124102e61bc89ff0526081c1c083f307ee0f7453d89dd017227044f78337078e1d44311861d0c2a189c141883d11ca394c2db878d07950a4e1c083f512da0a4c1c083f714f50a4e103838107e60a4c4d2838507e6273c4e6893703360d3c3f69310869f0fcc4e783370786209c16bc177069d0a4e14987e10ea60e041ee82d707420e141b743a1938e2cf44f9436f81721f846ed836f13da4d94525436f8fc21d4c1c083dd0d860dbc59e89e886df16cc47c894d12710b5e50189e51bb64d944fe429387020f742f087ed03ea0fcc1fb86230c3a084437280aa83ef1b5408281f6840f0a4c53a88fd07020fcc1fb83dd0ea2243c2ea820713ee272c50389e3078e0a0c19b879f0fda0e148e48954840f243c47e83810f1a081c1c283f3139e0fd400f8029037224dc0cd9058840f23f43c6890f0baa16dc1c083f507ba081c00f802907421df4a3586e70cc21b444f78703070a06e416b893b11ee21e42b9873485af0f1c108833705ae43841b7906685af1d44108820f05ba0b5c86e905f107a066c4728933053e1da21d0c90f11fa23c43f983a10fce27921d0c8eb11b61d441d089ab084a27e21d0c8f10fe623ac1c083dd066e1f6c1d0490f91fa1d441c083f307ee0fd41ee895912be25d44b0895d0ba61e3419b86d50efe1f6c475490191d63b6247ec0b902f50a4e37e8017004a0e041cc877301e216c40148ddb032a0fcc1fb83f507ba1b0c14989f7140e278c5208a5707860cdc141942501c205f43ef8dab10690a4e0148017032a0a4c4af89e513ce03849e687df22561f9e1c28ff312710a4e1e18753052627644fe8a2b05061f9a149c3c30ea6083c14989cf13f20a0ca1280e102fa1f7ca198fac85270f0c3a9820f066e23e44ea936502fa03843ef8fad05263eba47cc33707861d4c1418835102f1f7c9b246c387020fdc1fa89cb135225644d589b926ca1f7c89583a19fe60e14499438187020e8420a43cf89ea1b2a1c0c213042a0e041e983b70b36205c0024381870210541e78383070a25ec0148017031a083c4c1893102ee408c14f901e870300141c091528bfb11e49b04381879e005c01485fd135225ec1c092030d8624ca2fec3830bf91b0e311861502ee1b0c81645fd879e0ee400b801f0052260c4d085fd0fd2239465580b9070a26640c68931130e1e340bb89a3060a06fc4ca819f202d17f64d085c50c4618541078f3503d11046109821507a24d6c9a983b686870fd41e9915282f7188c30e86150c4e394a05cc96701720e0c8458f41002e00a40c6834302f624c21a1c8bb0c2a005c2e394170b3a110c29d417b8052005c0c686150c4e1ca44d0899102f6260a05cc0292116005c0c688fd1e82188c30a86270172179c78394170bf217f43648343082224e44a0817d14a5104618389e902ee294a05cc9670822104c00f908b12ce23f400b802501d20e0c05c890111f204647a5490192ce0e0c014908b002e06347a086150c4e178ca09945d1e0e17f41838990882323f44b3908b002e084c00f8215004a03a448785990b360edc1fa83f31a1a0e0c208890101723d2a487c8fd002e009407480292116063431186151e821b0c4b3861d0426007c3138215041e504ca1c85f9037e1d142d085a3076e461495f83f3121e40bc4cb8f38921f0d044c748fd92ce0f447a08db70c461854109820f0e161b0416648f9a1163d0448788f9123a23f26dbc96707a23d0431186150652426a4b3c9671421294e81690310e0a3c9c35c89b892cf42b48458f410c2a005c0148627031a294c3948f4313de05dc00f802920621c148038ded037227f46db896694a7171ca1c908b215a252453d834713dd0d0e7a08615002e189c3948447060e294a0bdc17b06853d0e8458f4312813f06311861d1f8137b600f80290bce37b27e0c7871f821e0a856cf4114e9426e360935aa11f0c444e0508b870e266a828c5c72871413e2e3850924c644ba493c92101fe277248ec927123a17149cd83e91221401e529834714ad3fee39891389fcb0f8c1f2897484930cdc1244fc187f61b7a7a7c78f14f53d0e7a08939129e1c146f7893a9e833d042e4941314b53d062e4941312fe50e430e86270e8a00a400f81c3230a0d0279ec719225d274e3cf89d29a3b0f1468e4b238bd22c8a79cc9a902ee24ca79ac6c31e5f) (q (ReplayFast.packedGroup 6 0x19c31f80a11eea01bc85c829d095a049c06387f701721b8425b888f2186032648790d281430324857847f01a6432406490af0c7e00d4030806f2172085c802936f218604d44b680a11752434c25a829124ee433a10bc129042d034e06490af0c7e018403790b90cbe1204465854111aa433c16880d321a5032601a806100de42e406490c90c66197c222888f2476434c80293db08c2122c17f90c2888b00d440186e1236a265c9dc8c7708c23f2c96190ce819300d4030806f217212340648445200a0b6c6b287b70f6a46d43708c770486433c2ff92c326ba3f2a222c06f21724dbc9ed90c312da434a064c4850192430a10bc2db042e31dc04790cf0522150422290c88a83197c24082ef0dc2265a222d27721a611fc4b342178ffa48dc23f8d64819301bc85c936f092219c418481a30c8a4e5c0a891b1002213f422b945d088901be03780c908e63dd2064c06f0192119485740c993ae0322037c0c900de3dd410b90c3093a1b8c224898304fa0754060406f819219ac03780350f2e430c2a08fcb0e6a04bc1da863912ce0b44867930921a51e5e01a80c90cd601bc266813521a6299433687b70f6a46d43708c770486433c168925a8a8300d40649397215e18fc2a087b50fee35948ed9005052225822a0c66b00de1b8444782430fa6434c1689005023e0504065811d263201e492640c980de432431987970a823dd401a82ff0e6a03248614541a1921e5c3358217218608742a0479788e243222a0d0c908e203267e586330cd601bc73c89951eea00d44cb86e10f2e0bbc80282d10282032c08d807920ae15040648094932f18cc92749958c664bc41d9c6e126be48ec80242178cd6133c8028217219218cc6c2821d115a4d7c7e54217899e401403882171f9601149af813d0fee4b54857827d2651085e26690d30cd601bc184821701a2118c14e90af093626543fb86e104860b4498483b2932b00ec63b90cf04fa3a8a371c66b029605147e59005053a00ec3e986e3100642bc8da89d70a6643224c8c4cd09b2430c0a29004930f4a2c4c1807304fa02f24c1c27d12f715941a08bd892eb01dc0d1848f219202ec31988d503aa01ac82b496d826a259e53291f91b9525860a080ee92bf19641088135090e4e8c344805f116a415c91b8ead012e0734819495d84da096c161909f212248d474f900492b3134480249558286253e13b894d8cba45cc92588ad2066477c45e91d320ad25060e681cb20663ab482b493b8b8212ac2c949398c8619043b747fb806e11fc94946bb897218e410f87fb0d750ec60ee8e2f076108961f285d3044924de1df8841108644ac3f091170392079a493c4ef124d24ce1dd8dfe804313a4010492b83b641c2490c061253124762e58f3c917b011c45e49118bd63b9a2d3c2650b4d18a63238628921f124c96348f9879244ea154c3c3055123de1e6916c847b082c11e48dfa33e2db2211c759084521162ec88de8fe70eec422476b879a4da2007c00f1c111cd601d93f08e1717b494645a987d21daa29dc3d919a50dbe2f487410f0d0d3e1fb83048687143429d421587c62eaa109ce611131081e3ac8f9a817300ec8ea91da815702ac84e900305ba3fd2012c5c30679007e00f8a110706266a00fc6230c3a1854313801f1e82394a00fc3ff06de02e4103896d0422007c012821513fe084c4ee8121238e04148958ff52006210416e899b213a0c9c4e083bd0b51084e1fd8e510425085605c82070c46187436f83fb060a084e52d85b9077e25b43ac8213003e00a410a820f038627fc6e081a70fda38c482387e1076e07a41ec89c1053a05ea103c6230c3a267a0bdc3e31c1e370205cc0b9124103a619b8ca4817302e4109875906860d3c1fc821503b60edc1ec8123077205ec10385b901d2247438581e90fc2226c207470b8b722444277841187be174484a40e98246005c01282130eb20d0c1a783f9042a076c1db83d901d202e47a082071256301449b8fbe869f0d3c4b683e3077e0c6451b434f817228421a1c12306863434385890f12710d0e0bd812301723d04103873508220d3c97a83d901ea235c1a1441182f6048c05c820708221fcc508441186de1cd450885b9077e23e4499417b9e8205ea1a1c8f7137a26944da89ad09e20c3c88e8ee081730d0c3ac841101720c7c0918017004a03a41e983f322a63c8c6d8441187e60c6c2084343868625b41a189dd0246343407f870b12733e9449bc0db146d24ce7828a4092630efca23492b86de0292493c30d0206235a48ed48b13590dbe1b78a10922303644d5490f924e25b247cc3e511f123f61e287b891f31e449d447f387ca0f844f147e79de23b82103c017004a03ac109820f06121f9c10383d905891f9e109820f07a60b1405c434383b61d641a1473589e228da381c3bf0b86079a1aec79314e90d6e3f9894911f21cac3f9870314ea0d6c3c7891114f50d6e1ff8967002e00a447e818f06b61bf41ae8e910e6a24443f348f991f21fcc38183ff14ea259c1be890f0f1e268c488c5e31f81243e1ff8967077e005c01488fd031e0d6c37e835d0cc23d147a383dd22a50d6e1ff8967042a083c1b38399060a0ffc1ad896691fb0ffc4b385c50bc60efc00f85c70a121c848978ed30ac605b48c888431b3a37447968a0687431bf41d048f98fe61c0c1ff89670e7a) (ReplayFast.packedGroup 6 0x3dd42478499018900c60d28461006241fc0379091001e4324819803f00ba35949f382170f6e48dc7e590cf236a22d43258e050a66027c14890d71d3606ee94d90d2834b00c483f806f212240cc01f81a5219e31dc8da88af001e43240dd821f8c6619743434217801e4324018907f206600fc63b87fd246e12246b241a5806241fc0379091001e4324819803f034a0b7c869867905a2192c221801123250696037909112e23f2c0d281bba32e42e20d2c65d0c664b0c867932f18ed00c607a90330ca600c401c80331f963dd40d2909105b606ec85c84cf21861264442403180623dd410b81a584b601d486c81a510a9085e0188f7501ea424416d81bb2172133c0fdd0c3093246e20ddc3091b1619dc1808271176900c600790c92066073401841a5a17219e40dd4031a37211840188121a172122c67590c2806306948488129010e194c07a83091e6e136426790cf21a6430ca6186a30cf20b0c36d86c102a22a2c27d400fa066003c8028031213e048485c848d03463dd40198129270e4244037907f00ae46fc9d380810a2a415c0e3815d09621edc13987d5255a4db2090c031213e40cc09090c3272e125c7e589d723723dd410b907e8243003c1724031801e401432280311eea068c24d88ab024102e680281a32172191424d88ab037500c6007803104f2401432280b9092e4a2414d8121a1a6136485c40b9a00a430c26780b88063003c802812120ae020485c82790062191424b9289037713648694121a066073400780870332076413c808702420214338848d15f2358c24290c28243401433980831ac6031685c8031899e430a007d033001e01e4038807d00f6415c7ba90b9212200cc054400f9cf639dc018907f237e42e499e909100ae40cc0dd8f750066073423981fb213e09bc79d8e39269a4db48678fcb05220adc157800f0f6e1ed43dd87c323be46ac8ff8341043e430c09884cd0972434c07182f7018a04840fc8e4e843f051c24b84fd274e17bc96c400f80c239dc04881231146003a0fdc03120fe06ec7ba8e77267a424481981cd006601843228e7b01521f0423990570a8a02543da86e11b96434c0fd90c3092e09cc94441fb80c202543da86e1156e0b4493e81fb03f24c24184805709ca09cc3708ab705a24d349b683d5043e4c647449214843f0f540ac81090566393a0ddc05704ea126c75081a32172126c32289912512434a018d03300624244131909f0376430c9cb936f092e3f2c85c82171eea09a40258df0842f04bc0e680631b52049a0ddd033006242440dd8263213e085c10f8f7504d2012c05e421f826a12141338aa2842f123485c84cd21a6099c88f41bb89ca098c84f8673042200fc32281230376118424d848d1eea056485c81cd00c613343ae8da921a6433c86b86a31c0a386436041bb84c6427c0dd8f7504d2068c88f875f217106ee09184e5007e021c24281cd02b2025c96187b7219e46d463b403180de427c0dd90b9091a4f6c9b790d3218600c409f8fcb0d76433c13c923c837701bc84f80b71eea00fc09690c3028e4e5c7e581cd08e6018404a8d6d0f6a433c98c8013037504b6037909f016e3dd4018846f024604fc53284cd1f961edc86991b505ee4c2410f90ce80630284864806f213e09e401840b9a37e42e2018c06f213e028486480b71eea018424280b9091a42e4096854523fe218440487bf156e00c4168925f1f9504b6037909f0142432405b8f75006a02e424690b90152415c242812d2066058c03082170f6a02540e281be842f01bc84f80a1219202dc7ba80350172123485c80a920ae12143709319263a2adc06581c505a213347e590d31ada4c24867412d80de427c05090c9016e3dd403092a30f6e46d404f81278e9a435a05cc0a1219201bc84f80b71eea12143228aa3026222147e540b780e2050c13d9328814302dc7e580b91eea120c038806f213e04fc028865f0c661a24456935f014242e205cc0b71f9601bc84f813f01962d34867863301ea39e401a84871b3e11dc45788ad05a246d4370853304420a8c14b93e1099a42e403e9216816f03d40378e79016e3dd40308487026226cc6fd40b780de427c0388143009602e409388c309ca02dc0ea85650682436c2fd85f117d5049e025806f143e427a069c1d1206502e6025806f213e050c03880a1891e287a037c06f217202847ba80b9215e068c8648127200a10c486982dd01a6048c09e86131f95034e05c90af01423dd403790b9024e401421890d301a6430c0d190c90096120c4ba412781423dd403790b9017242bc0d190c901a6430c24782db247625c409688051f9620849618315053e433a069c0a11eea01bc85c80b9215e068c864865f0c66034c45b900481a702847ba806f217202e4857804b091e01dc6f88145075902e60508f750172401409390c3028a034a093c0b9200a02847ba806f2172049c86993db08c2125423190c926863f2a093c0b9200a02847ba806f2172199409384631f96011409e9327219212544c3412780de42e40508f7500ee118423c91af2191034e05c9005008602847ba806f21724dbc48790c921a6034c29991b5115e11f494e40d385220a745508fca817302847ba806f217201dc05c90c31afe49cc86440b981423dd405c8fcb00ce01bc85c890f0296434c4478803236a023c14880ee8173)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b49a78f75001e42bc018903300824dbc85c846900c602443db917700e74d3c0298f7480bf4d3c861805f21863dd409a8e6d04c6427a02fd34f1eea3fe482b805f001e42bc23d806d006240cc02080910f6e45dc54a812680db4d3c7ba80312066071c7fc905680674b7c86940318ce600c48a28f748063022c018803300e612440364073806615144e8806d9ff20d02019c03300da3dd424e85a680db003c8578ff920ae014c42991ab0e9a435c23f81cb0a461602029c00f215e1d3454b90d68067430c0198f750b4e125485c806d05c900ce9c5907f0063430c00790af08f6010c7fc905721b61d342f890d703964b42007c00f00a63dd401990c9093600c401990c900a63dd4039909f016e02e2039c00f00664324037808a80cb09ec13a909f00de41fa019c03300ca42e4039907f0142217c45a863308c24882050c0a100e641fc0298f7500661264861846100ca42e432e800f23a6133c82b9005117a050c09e812c814301cc83f80531eea00cc24c90c308c2019485c865d001e048445691df23a6133c82b90050142424410882611d5a04b684f821d1f950486039907f0c6600cc2308065244242e2039c00f00e6077c86b40738066118403290b90cba01cc82b91d310be4fb2039c0531eea00cc24c90c300ca42e403981212122096c42a86790ebd04860298f750066003c0b181d10242435c317807308c201943d090b8824314dc8d6406580a63dd40d1848f00664322029c00f00a64324032808ba71641fa032c035001e014c864864500aa4e3422190b9092e430c03290910152415c267900500f204b2032c00f00a6432402a938d0c8a110c24b90c3088e145423082671ff2415c2b2834103962e4c5f187bb235613a42bf4053801e00cc23080532122019485c865d03be435c090907f086e23040e588ad20ae477c03f94cd0115048602981f92121014e0299237116a00cc230800f03be534486b405380c200cc2308087001e014c83f8633006a299404a81c50242122c85c81cb20ae058c0ef90d7118222b43d086e100f246941774121a1860284736405380661184007865300a609ac84f89211f96083c007835f0472433c316803308c2194c029826b213e529c8028ead20ae367c45691df0cbe25048e9812080cb020c03241f9801e194c0d2c25900a502f626c900480cb00cc230848b218601948698659017a427c12b907f006a4c8445a92370aae4014178825f143502f6019848b2186019433f8461061233ac108800f00aa072c82b8163152600b412a91931c9a1c92032c0330916430c33f8461001e019484f8ceb0396415c549855b04aa4fac8984033801e2124341874e8063169c848402f80ee0312007c031213e003c8649033005e3dd424480332172027c05e907f00ae3be412b90d7212218bc95440bd801e4324018909f006642e404f802f1eea12248198633017a4aa484840bd8062427c01992ab2171027e32f86592122434c041806584be0bca019c00f219240cc0178f75039a00cc018909f00ca41fc02b8ef921ae18bc46e4065839a10da017c02f20fe019485c800f2192197404f86330062427c13b9245001e432432e804b0062427c8e9905726a24ccc24c814305ca430a032c031213e09dc017907f2066003c8648031213e012c04f848f00ee02f40a48fcb028640140638633007e08249a8905702ba01940d241e1a32e42420d2c9890f364364457880d2121027e0258031213e003c864846108e2120c85c90c300ee28ea017c031213e003c864802f08e2120c85c85ab218500be04f802f2171027e018909f09a6433c329826d1b8a3f2c04f804b046e0d1411a8291001e432431690330cba030c86b85270c124ada04fc4b903f501b688f875e8063069404f907f006209c403690328377030c86b40cd823607e4066406d8186435c2938be88063003c86481a5042e126486181bb217211c432e8031200a027c83f865300ae40cc28a8271018608d411b90d705220d143178685115e22b445888c723be2084300870900da1bac37490572666048c09e8fcb03c239e48f9831705a20f841e08deb21220b4c26584c72581085e04f91b920fd06ee0d2809f005e41fa0d2c09f20fe00c4802800f219240cc7ba8033034a087c85c848921223dd4864826f042e06ec33b90d284df3dd4848806104de432210fc21f1ee909be86181352765087e00790c908ea003c8649033034a42446b39237116a23420ddc65f00c2015c16e88d5076a18b47e590cf058639920d2c00f219240cc0dd90cf0c5a087c8698659034a42e423a8063254d069610f90d3013e41fc01890050cfe085c0d290c2843f027c83f8031200a096488f4217891648b20ddc031200a06ec86982fb252106ee00790c9013e41fc0dd9237116a3c5a0ddc09f20fe40cc0d290c31c0246e485c846100c64a8a0d2c4cd275642e204fc031200a003c8649033007e01bc3199091034a3dd413790cf0c9606ec45791b5277214cc04f8fcb0522435c0288e051cca3a6c861895f21a506ee7ba90c90376085c85c41bb80de4244864867f043e06ec33f82fb24b509be7ba806f2122432401f8c77236a22bc10b90b90cfe087c990865927d6434a10fc4612459085e23a93ba834b01bc84890c9034a46d44578217043e42e210bc07b269106969dc8533264a3f2a018c1a50062) (ReplayFast.packedGroup 6 0x433c01984b52186124c0a5894d217100ce00790af00164324318804320fe096c34488af22ee010481993c521ae148c2174031801e42bc00590c90c6200c48678053218612d401986890bfa3604457804100863f2c8bb903320fe0ae421791250a46435a019c00b2192197c32c80332121014e017800b2192003c02990ae8063002c864800f215e017c86980652186053c487803080cb134c83f805f21a64b7c848800b2192197c00790af0086019431e90d680cb1a8c324800f215e002c8648d811f960af4362405f801e42bc269907f0016432432c805f218636047e5932712b1017e017800b2192003c85784932172255405e4053829e124c018c94f217100be02f80312172003c857802f1eea00dc00590c90c6222bc45a9177246e01947e5806721864c142ab90cf200a4f6c869865900a6427c17f895f2121014e00790af00164324318805329aa384c289907f009a3a0c819406780ca3f2c033909f029a13e2033c8b5246e22b437080312172003c857802f1eea00dc00590c91aca40149ed922d21a619fc557909080cb002c864800f215e00bc7ba8037115e45dc45a9237006242e48e792a521864014916867f21220184a3280928063003c857802f1eea00dc00590c900c645cc45a92370126048c8eb803080bf003c857800b219218c4910868b2172002c864865f03c1014e03092ab212100be017909104ca002c86480532172197400790af12f6150c925903280a70784017c02f20fe003c857800b2192014c86784d3213e017c924900480bf014c867802f20fe134c84f805f21720194861814509f1019600590c90cbe003c85786311b0a22b46c083b31f95017e017907f00a6433c269909f0092002c864865f001e42bc033900500ca017c6f88fcb1b02430a033c00f215e002c86486311afe019c86188d50191019603b802f20fe014c86784d3213e012400590c90cbe003c857863127b6434c46a929d00d622bc456905722ee1b844ae8fcb1b02430c0a28ba101a602ea029c02f20fe002c864865f001e42bc3188689115e45dc1d78fcb00a642e4138805f8016432400790af25ca09740a4813d2186427c6bf900480a7003c857800b2192197c3188689115e45dc1d78fcb115a1b84017907f156e4d7c1d99005213e040c1368149154500be00590c9005e22bc029402f805e42e403b806f213e003c8578043001643248bb91b50a660a4403288ad0dc2022c86786f700be430c8e78fcb008a052450f405f8476243c916900500ce017a045c00b2192003c8578631008646d4110853322ee06843de806f213e197c1058087082e4c1435884bb0e02430c2818339050a053c3e8813b15b1019600590c900a7003c42d90ae805f01bc84f8277005d00c627c90c2805f01bc84f802f2186053c27c402f80de427c00790af0086002c8648bd51546050c172400b806242440298f7500ca002c83f806f213e022c819804703ae230c80280a124f637a401740a180624244005907f00de427c0298f75011640cc02381d71186401424e84950189022e0189091001641fc037909f014201940298f75001e42bc118884d23be022c24e8495218642e426791ff200a15141a0814303aa4222045c0a1001e42bc292816d0e9a14fc693400b8116003c8578525001619b486980312122014c7ba932b217219ac050878b20ae014c7ba8065265642e40249351093a15a2005c0531eea019499590b90c520d141b68291009202840189091001e42bc054849d21864e2c061903321ae010454a884d10a2214c8ef87c510ee1f5c8ff84cf06824014999813d02463f2c25b80e3001649e42b984f2815301949eb40a180a63dd400790af08c2119494590b880cb014c7ba803100ca4242029c00f215e11fc00790af006242440299033039a01843fd812680a7014c0189091001e42bc9c5907f0e9a435c0508523219e1a3c5d840a1801e42bc31f8061006e435c2918a970ff62ec442b81c503960a943d490571f9608840b1804d068a0632045d38b2065014e8698053219e1a8400790af0c6e00c4848866500c200dc10584171cf2022c9c5907f0e9a435c2918a970ff62ec4426885703961b843cc87a904860914375822105ce1f6c4189138811700c4848800f215e014c8678637206601845fd4053a1a600c48488061001e42bc029907f271640cc5fd92a30c761ed486b86e106c2372ca4e909e80a700c484890d30cca018400790af006e39dc73d806f0c7e427c5fd82792066014c86180a11f9635ec802936f0562051c85c80a920ae074c05b829123b61fdc8ef808a816f01e4197833505a20bd42098243076e201c5a8885f2505028615e804d26e205341978e6507e638fc076405380624244030800f215e18fc5fd903300de427c13c8665006e29bc9bb8fcb200a0af409f80531d8a0cba045d1ff0a8a4c72039c00f215e10cc5d084b5096e40cc86783651f9501b603c80cd022d017e84890d305d24de2029c00f215e00c4848806f213e018401b8a6f15763f2c867804d24ee384c8699377200900c6133805f20fe01b49a78f75006240cc7fc80530e9a415c42990d702ba1f5c0bf405f80be4d3c7ba8073213e04a4802807b267901ce02f934f1eea098c71c9005024a3f2a02fc06d269e3dd400790af006240cc020805f200a017403988570f7e11fc048405f80be)) (q (ReplayFast.packedGroup 6 0x44da125c5511231091638c8ec68413082451c41f98b8a07e2115c45708b218340088442841308242e39439045508260bf8a25149e17ec27282090ada2972104c22b14020f7c6e8830512de0fec10489de8487110ca104235846a15ec2ba8a46846b250c2b6894484630824485422b94fa17ec11a84e50ea608ac118841d083625bc2f08cf31e520f6435689c30b8603849c9422b846a29f44b78a770ea617843c7822a848306ec4b942358bce505c118c231046a293a11ccc170ac21cfc916423582fe29f4512857b12961d4c2b685bb0832106c52e948f01ea177427384dd024e21ba118ca7d149e16ec3a9817f083a106c512896f0af617844a588390fbe4d941bf89f0837704040dd422b883a106c2e0947b03a1087e79089ea841f0efc9218d6a841304140dd417f82fe17ec2728209041e28e210bc19f0fe5084613c8277095107e63c783e5078236741d0866082ff05fc10485fa82ff17ec0bf84e50422085c5098a690d5a08744b281f912ed08762e4897e83f31d4c2ee81f8842f284c51c84170832106c4b78a8901ea170c06d84bf10c621ac43687e909ba17748db8a828423084450985890d9a13940bf84190836085c4b28a3d15121d4407a85c509be21bc3f081270bae28c44db945d127e243451642178b121b341fb84e502fe105c20c841b0b86036c25f886310da137c26d80f50bae2a24182896884234fe4509420f882e106c77085c315f506ee20c841b0bbe46740fa417f837605fc5458a7c837717ec0dd820989ea248a0ddc1230bc2106420d81bb0202137443a87f51b2507ee9c884be83f3107420d85c301b64e4a0bfc5fb09ea139453b85df02fd078620e841b0b261fd40f941d187823c420e3c30f1e0906ee51c84eb1245069605981d8834720e45d641a187c6065e1df831882ff17143a8841d083620ec3d6841908361374080892282f7495441d415d89ca17ea09ec10302022d8209dc3e50ea60a0c1de89d2826b12ac1a9412f8b821e344e4412d9ad6460489c41278836107440541218b921dda08bc39305320a54076ce8503d1038e9e4889a81a70de46ed8190819b052414680ce81930cdca1640c5818a05dc0be8b28818b2c5c0bc8cac817b0d2c3d240bb827a463205cc6490d4a00ba00bc017076102de00b836e8147005c05140a9802e39ca050c0170e81027e00b8196813b005c7524093802e3ae2045c0170d6d01ee00b870e80e7005c72d406f802e3772035c0171ca9019e00b8e4c80cb005c2114061802e1b7202fc0171c89014e00b8e3c808b005c7174041802e3862017c0170c5500b600b802c805307240e68f5a803f1cf4044401793360e0c4cd837d003e422c00b8029031a27bc81a81771291007e020801f005d01060208a1080870e1c19640419e820d6a01ec3bb02f500ce1d385a30f1100be311861d0c2a189c0178e52806303847478b02805f0d74508402389de431200cce670815003e12792af0f05002e1158e5c8003002c864800f215e11f4005800f000200bc25480010032003c00584a5005d006600c909f0016432404f800f215e002c86486312566002c864800f215e00047ba80370c7a435c00c909f004640140a3807d006200cc7e58d69038a072c0e6905720660d8c955909105de0b4408d8013244d00ce00c909f00023dd400590c915ae497c5ee90908063003c857800b277a4322011c00b2192003c85780011eea00dc31e90d70c62008c9178515243600047ba800b2192003c857805d1b2240cc95285131f9607140e5804d059e415a011c00b2192003c94390ae80330004007802f001612a40008f75001e42bc01b8031116a48dc6b29005115e45dc8da8019075e30047e5907f0282013c9054019a19e008c84880011eea003c8578037006222d491b8d65200a01ec00590c9115e45dc1088631152e2e8486b90330c9200cc091812f09f63f2c0659207009a006408d4033806222bc8bb800f215e002c8648631174240cc0008f75006e22d491b8d65200a46d401190910422025c4a08fcb034a12b483f403180161a348644023801e42bc00590c90c6220340008f75001e42bc00590c900de41fc1078061115a22d437092372476144c490900512823f2a000c02f00164324018909f00464244037907f0002430c24990b9006623040dd4033805e000486184932172002c86480232122197c018909f001e42bc4568041076600f47e540018002433c018909f00464244037907f0016432432f800f215e36046bf8fcb200a0b0c91a40018016432401190910cbe00c484f802f001e42bc3188689294e22bc456900522ee01c41d78fcb26be04f406590b90926430c982800124d20272011c031213e00bc00590c9001e42bc03a80230cae197485c8493218600cc86784b5048241fc12d88548067002c864802f0046197485c849321861964869800f215e1a8c34688af22ee46d48e78fcb006641fc021808f23ca0a4486b864900a6128a019c25b1199008e00790af0016432401986310d1201048618d811f9622bc8bb91b5005e127c31e8ba121ae40cc039907f03ae023c1488045257a008c05a90d880a71c343644041801e42bc00590c90c6222bc8bb84350a2a22b48ef802f092642e431e8ba123a6435c819905703a2092c0b191ad20fd00ce017800b2192003c857803d00863f2c83f825b119a) (q (ReplayFast.packedGroup 6 0x192c0fd90fc81231f7c44c88d90f8e3ccc2f9403382fe16e420e841b108200cc05b812701222542093c8430fc20abc09340b790861f840bf812b223205b409385b90ae635ac05b817b123a29da0bdca630b96087a095c00d1425049e01980031ba209d40bf4033908e21f442187e1108221fc001800d037605fc2dc8417083a106420d803301e6221c6e8872b024e173c2ac88390be608d4132826703323c24776936b0262198c2188da4824f000c6e88a4726ca0dfc4f540b7908205fc2dc841d08360242019c8430fc22104001817f0b72107420d8299055e00cc048c75115ed00ce423887d037605fc2dc8a630b9e0242001c00312dd00361c2800d00661d440dd817f0b721744093889b1bbe28e2006cddb001900ce1ff829702fe2a0c4a8857304c1000e0198751000629da019c17f0b72175420d841d0b261fd40018033077e0f141e68a1713ea28148e4837712a100ce0bf85b90baa106c20e81bb024e226c41b88e3000600cc65580919bbe28f2019c17f0b72175420d841d0b261fa40f481bb024e226c2f984b90066282404883e913f502460bf85b90baa106c20e85930fd2079c0f081c9070a24fa019c1bb083610740bf85b90345000e13680030a12172c00485e90122527c05b87730e2604ac1ba8743006504ae04f80a90abd02de2f48399073e1e24a4d80b6812317a428485cb0eb21dbc8bc872307320e7c05b94990f11002614b8a7c800706ec20c90bb0376105c858817f0baa06ec2dc82a5024e226c2f984e5083610742c987f504da07b4158848f0012000c1c583bf078a07d450980f51eee04ac006817b02ae20ac1bb832916a9003614b827b02fd000e0bf85d50b720a9420d841d0b261ec4159817f0b72175420d841d054a164c3f481e901a2079c158848f08c206ec093889b0be613943fa826d0a8a000c0bf85d5037616e41528127113617cc1368df902f5000e091800280130ac4247846102fe17540dd85b9054a049c44d85f309ca106c20e85930fd21ec43fa826d0a8a0f24a4293cd03ce0344159817b0007054c0bf85d503760034004800301ea07d40f88f7707d207240d4809082f705ec1a78912856706ec78842b182fe16e42ea841b083a0a942c987e905660ac4581817f143a15dc51642b387b210fc977864f0ee10ac60bf89bb0aee26c20bdc29702f624b2136c1bb1cfa09b211ac17f037609d420b8eed08323c2411a8da5024607140048003090a024491b88b5083206ec78484171dda181430186851e6219c42468456846b02cc11a426d856605fc2ea81bb0b72107420d85930f623c440bf82b104da09d2159c17f056209d41df826c856305fc2ea8297037616e420e841b1bb60a942c987b10fd20abc7b28a18855f1c642e5817f0b7233cc79483990772079c0b6853f0a7a192c2ce87870f121a8c03042a5837639f20bdc17f0b7213bc0bd4297947205fc2e981bb0b72107420d94831136377a142c8430c3501062e580410edd06ee0bf81bb0f1a0a1453b41bb837629f2142c1bb050a1fa453e817f0b72107420d87530ba6164a142c2851bb6293c0dd8a7d26ca05fc2dc8417083a106c3a985d31072218c4f888010d5a28e42f884bc850b06ec152817f050a286214ac16d27bd07ee8c2845f00fa198a0ddca01054a05fc2dc841d0832106c509834f14ba173c0dd872b052a25bc0fd82970ab229dc4408ddb070a1f844058a4f12960e448f6429582fe173c20e8419052906ee0bf82a514260d3c52e85cf1402106420d88870f0a25bc3668dc10be206ea152c17f0f261e44152894b070e2672152c29d054a05fc2b98a5c854b29f4182839914ee33cc52742a38e7e1ce4017429d8af205fa032c3bf034e176c60140338eb61e24019839900ca16bc352917885371afc3bb429983622c8a0e3c3e1038d0a5e2e28751083a106420d8882852b069c6e087ab0ab109d614a857904e90a564a18573148d0a163c88a1284f709ec2bc857314b20d3c523427b92ae250c1a782758ad62512137c7ed1b81068e2ea81a284db0e141324267923e15ac48d4265941a15ac505423184621dfa131c3e51dbd0986531834f142d097644b830b1df9096e27584be84af0434084802c848301cc926423580ee4e842b342098f2210220bfc17f14d907ee0cc924c82ff096c104851503f605fc1208a23070a08d2120c25b041205fc120856f070a24f2120c56d0413095c10482411432414450542578482293c8288257070a255a12bc17f145207ec2ba8a668483096c1c2825b03f605fc1208235144109060fd817f1bb6505c2f3825d0bf6139412092db04ae1714494424187e2048c12b85c50481095e0fd817f04ae09764b489630aea24ba12bc75303f6107420d85e107e2202c3f69375123e22a447d41bba336136a0bdc41d0832106c0dd81010bbe0e540bd423189a2364a0fdc209142605740fd8261069e09742f1841d0836095c96d88ff125a17841f8875310721f7c1188b0311c22412130c9b728ba17ec4a5817f06a224542bd891a83f70d3c12e85e31d7a095c13087530bba105c20e841b01b607ea130ca83082e106c517425d84ba0d3c521425d8bc63af42fc8a3d0ea2517451685b1083a106c96d89170bba049c2c987ed0fd24dd44868965136e24fa12dc2091425095e2d885f884ab4bd49ed870a849f236c3f08e570742) (ReplayFast.packedGroup 6 0x3582174c42f091e0ba401185ef0722155c6e89481097b13ec29b442f80461e4c3c882e90722133c6b042e985d210bc1bf8540885f13bc2f784fb05d210bc9428d0f1a0a329c69085d109561d4c25e80db0a2f1f7c3f2883910ce145c449442f9ba2520429b42e980461e4c3c884cf085e351c6b082e910021ab472342e980461e442678d4719960eec1748b970ab30f8c18c42e980461e442678d5305d215e45f08b48899f17bc27d84ef1ba2520426745579a421e3468f42e99996354c64b83bb05d24d922a1c5092615127e082849e8a83343c2bc8b248a6f04747fe85278202040c5ad4023804614962f784fb09524312289c30f1769125608e84fb092913ce21d818a89a71c44284872709a60eb422994c089c70f941ef8b7089bf17bc6fa44d98fc23b8465b44d38a12172c1ec8719123a4ff484944d18ac6157c0d992c4899f047424a44cd9a264d9465444cb82fa3672263d3a7059108e60d885eb047112f647e93df02fa33fa23ac43b0949119e23a84bd08ce368225ed0b509023da223ad0a3214e11d47b344b7809601540ec429b87b21c5c14d44b595e612c62bc8b88895b11545478177158d12a62748adc89470a2c16544a187c6300a24fc5d52449126e2778495827a3ff2248c30f1621123e2788d0488f70344449420987ca22843d8820888f313a456d44778b2e4d62237c3630e9d118e1f283ef27a911163488695005d10d68cb93db22b910ce1dd8f2c885f16cc21740238bde13ec01144319b32315a033c5eb07f244c410081b500cd10be2da8d3a88472e5c20ec78d1729106e574878d15cd087e1f7821e88332d243c68b46882f0b9c09c83850773376c1c943a1870a04e20c9c04703250e4e59f85791a9506860bb8f0c8273345417381a10b922b8c69e84eb01b63b842e187e50f9e219c6eb86ad22f20f641c98139020225fc5c6439187b233ca0d4c1a905f90d76835806081db0efc07641a19aaa2b8c0d0821b1a2a13bc2dc8d590ba617cc44d87e11dc234f210dc3a11a29086610c821b05e506861738ae306ba13bc68a81a10726311446b80f502024bd45c641a1876a06821aec3911a2a322c1ae8d3c876b41ac07983b1110d0ece835809d14e201bc39d93f287631cdc03743af81a20cf20d0cb8d034234f21d6c6bf0d7a00ba1d0c7911ab10e7e45083bb153d0e4e1c98c4485cf0b9c1cac38717d904be8db9171025d0e4e1888d148723322c1878d14871f0f140f4438d885212fa14cc3e505310bce179831486ef16dc2f9916f112d0dd692c949086df491c8db436d870a3452173c2e71aad0dae2f294770d9a04042ef8e2484f70d940f7872b0fe244ac310881910821b3413d436587c6066c0f787ef225620cc420838c86bb3b8406d8b0685cf0b9c59f42ed81b60af2173c2ed05ce2b8c69e8c451bb233b443587b127290d4e2ee869285eb0f941ef8cee85df18d438488c905e90bb617682e704ea0bbc1a9823d05ce0bbc13a82ed06a60f046ac8b8d0dea33b21adc3e507c62e3a1a9cae30bca51dc69e8b8d0d9a04042ef84ab09d60f8c8088de6852f0f8c14b42ef84ea0bb417382ef047a0d4c57142ef87f2179c571835b27ba51dc69e873700de171477080db095613ac676874b0fca1f8c43388291bae12fc3568763084e4ebc1778cc286b72b8c69e8ced07be3c2a1a9cd3d1ab20ce606d83e500490cbe76c8d58847b1e3c6ac4003800608f218bc0030f4d0c56001887a85ff000c45242fb8006182a17ac00310f10bce00187a285e3000c3cd42ef82ee03a2176c2e715c60f0469e8c8b1dc20ba61f0830f24850b9e59f8d1505da09d41748d3d15c646dc3ef912b05ce2e346ac8ff319d90b9e1e685890d9a0b9c5c642e987e609d457185e7151251c41bc941711c20ba406d80d918690bb61768d3d15c646dc3ef912b171a177c74a91c918b50bb657182750bce0fd4544947106f2505c17480db1a790ba60c882e90d8e03bc7e38fab02ee29fa174c3d1082a381c192920b032212847d542e78bbe040441142e582ee05e465d42dfa23604da169d1c718cd0b3e1f4819b058705e4a0642bda23a1f1a15cc1cb20b10ade2e28d6a84eb09d46aa42a991b61d44154876485670f94104429987c2323a13dc38f05d909d659f82751aae0a94571829904f61d6c2f683fd249a467c15982b9056e0abc8b886e48573522c62242b79d2606fa159c27505322b8c6ab82b304f50a963c98d1484f709ec68a82a511421ec46cc8cec856749341fe85ed1c210ac638388731db10abe9a28cc2854b1b9414ec78d1ab10a6657180a515c6355c2db8b8d1b0609d468a429787be2daa13dc78d0f26346213ac38317d909b63c68d5684cf239c78a426587f2365410081ab00cd09861fb917c846b20fc38a423187e645f210fc6d509d2138a0fdc7ed0fde1e7c41989a683e3174c27484ab238e041436a901083c3203c8e441a982ce06a20ddc3e5077a3b641859122835301fc0df41a38cea496c400417f89d21b54710417b960645c46ef412b87e21d4c89588e706d620d2093c5c50fbe23646bc8caa816f16d46ef4033a256239c118400d87e20092004c67b03f5000e004800d149e0a744a580031b5a00340bf8a5d0ad6293a006c0b714ee00cc00681bb1426366450040b7800606ec20b84191e52172c07988871ba214ec351873b0d8a)))) (q (q (ReplayFast.packedGroup 6 0x17442f9889922561a22335c01f0d0a0f4c335806d01de16d42f784fb1fbe1a342e985f314a2036c55e468d95d20374627466b87ea19aa344c689192d1a1e34388990d17174405b4689a38e2e5a343c8e722562c448e38ed915e91a161a7801e8cd719ac862468189e22a42335c415028e35ca332c3bd078230ea309c4ef0c2503061ec80c080cb0fa403246618ea224ea32cc5b9126d19362f1904e8c2b1854292c1230a4917fe27485fe85af0f1416b44a989de12a2069c38501a518f61f5863c89c710bc843441787c6138a05dc06d082d01c603880ba80b3048c02c4649879a3b4a31fc3bf0cc118f60cf8ffa8be3171c73444b187c20f8c5b042f187be3bfa00fc4b105e2007c2f886378f2635122f8c01f09620bc431b85f08c7701b4558463798fa351452f91c68be318dc2588b84803f18ec2f8801e8c7712c431b801f1e262e1463e84211a8e0c142bc839919e634e231bc4b105e2374431b86398f22351a31bc5d11ba2351c63e86d5077e1a4a315c3e107ca3202276c4e909da33e2171c3ed1fe6066c19b87ed0fde3b243cf883305c516360bb940c896313a400f42f1803e07c62748d04803f0bc400f81f10f26325417881f10f22007c64b801f060a0e646798431962215e464341f198d6007e178801f03e210c421784310f262e5439e85e9091e3512218c79108622d246a3862b07223ca462786ad006110c6218858d0961188e69b91c88b1b0c141cc8cf30e7a17a42bc848f1a7112c639e85e9091e2cc2218caf3060a0e6467984b083e30bc40f8842f003e17a439e8b79091e34120f8cd050b1a10c40f88d208863163400f8431060a0e6467986230af233fa311c73d0bd2123a2c6c01f16f110c65768b21086207c459344318bd22bb439e848e85e30bc421885578baa16e42f9850791421ec47b2449f8f8e32ac06f80d50d5e1acc179442b885a10ac1794431803e2e1400f8b6105e2007c2e885b50be622843d883e1130a2d4c1be8b6685e3007c1788c6316b6175458685b50be6226489591c918a90bc600f8d050ba216d42f988992256471c5bc417f8b6a0fb424f410795562ae40838ac082eb0ddc44b86b90b1a500a0afd2a11a0e348c61585d31c05007e00f817f1ba210ba00fc01f02fe141c0af8c7f0aae17442f988a10f6210c20afc01f02fe141c2e885b907c217cc45087b1161e3512083c5d306ed007e283817f003e1514083815f0b6a17446ef88a10f62226c46d87e1113212ac2a2911923e235ac0b781750c3632620afc5b5126a2c5458985d109561d4c710938f1bbe1b3c3698899113620e43f088db0dda44645398f2502be1acc290862285d322843d891e082eb1d445398f2510721acc462401f803e041c2da85d11bbe226c45087e10f622c0c6048d9917f9041e1df83e10b6a17446e98dde80d30c2c584401f85d2048c2da81ed0ba212ac6ef88991136228443687e10f62007c36684db0bfe01a431b8b1122324dac0ba816f01aa041c3e489db05e118de1f091e082ff141c6e8817f0f22325c283817f0f2237446a3850702fe37443c8862f0c6e313c3158d970d5a3ca231bc3e1161618d618589808c5f1e441c8862d969218ae2bc8d5282ff37440bf8c7d0b7217442f9889911ce3b646a3417f9ba2141c2da85d11bbe226c3f0817f162244648f8816d123a321a0bfc5b50ba2377c44d87e102fe2d2488c91f102da24746a94629877e3cb2313c3ef1205188e37783148a0f188c5928d05254215142bc8dd11a3e10bc3a884ab0ba2377c44c889b0fc2236c65591371cae35ac41c86b30dd205bc28346239a0a2c942a08c291b2e1ab42bc8f291a1d15061ec8cf30a8118760bc8ca28a0b0ef4777425d87820972001c50500050b8e17183708c2b31ac1868c288c2713a4568460b8e221c7c01745259ae20c44603445589023aba036c2e9070a115403682e9069e376c20d852488ab01b4174834f08aa106c305445585d201b42f784fb09522b841bc845501a640a2305c06d0a49182622986910c0b1cfc3404603a372256c163460181b63bcc3f245ff8ba248422fec64906cd04968068f81024a3f4a02cc00500b21ab470545ab8c82453a2d3c3ab02d638a2251d25b09461b7a2adc2cb0ab61b02222d23300361112036c2e911c201b22d1cb1d167237bc58c459395fa15762bc8be881831ce4060449b80f61d3a036c5ef09f601b2222d1bd037101b6036811d093501b617483d100da4c32060c73f0e920302192c6bd088901b6036849485472fdc0c6c78d17e904c602593be81830eb43b840bd96722d1c74c8b1880db0ba44db83f50bd6076c19283d10bde0de46b98201036a030423081310eb2376c83580d305460004876806d09f613bc87f8447278e02f2098c2e9064a17ac1fa82011ae60de44db834f0aba17ac10081b50bde3a24876818d09f613bc0988f6b2052073420c455da1da4cca05ed0a5205241dc05e90c082633ddc7e68131218913f62ae874e81830ba44db83250bde030427e84ef28463daa2c0c60d261d15fea0082c88ad316dc2da8b328acf165c23b90f90abd156e165864d058912562f784ef0929155e2db85b518fd0a8e15186f91d4d14de780936485af0cdc16b44cf963e37bc59d42e980460ba4569879115ba2ba42f48dd129021cf454d8abd0952123e25581050de110be2ab87910f26) (q (ReplayFast.packedGroup 6 0x16e4083816f2902338c1ef84251a3a34ec65c84d309bd05be0c583bf0b72351461c8d4705e205bc72886d70db21c44305833d084a366c0378d3905421744498909502da1b6c010418b8b720fe4088926d036e06d4143831d008a094c8a4816f996e0bc468e410784c60efc159801f07f2044493680270ba6062c0b784df020d05be2e985b9077e28fc2f9857907ca151451a8d45187233846cc8841108636743498d9b11ce05bc35086b5144e1b4c264872d062a1bbca4142b384c6009c20e8b8484c7009c06e8d0483172784366869281bb009c5988027069e03746a3878d1a8a376c083c5791a71037600f80dd004e18940368c3929162b7206ec0270c4e009c5c285d3004e03743ef93450b25037689591c919c10246a458c3c804f009c04885eb003e29142544027804e024406e81071ba2057e5a487911649041e01380dd003e02442f58a4500da0fe4211834f1bb616d45a4942f05462ce42e884ab0ea6145a06ec5ef004e041c278806d003e13eca40831f01de3f0c06e841a825f37442714107803e02442f58a4500da17bc27d815f1bb603bc0c58107025d062e2bc8ae082bf1ac4013410781ba3f0a013c027003e024472886cd25ea03d42e886b7016d02be21e80af0d321292013c4e9004e13c42da810703160ef45748311082233da083c0270b6a174c2f988a10f62041c1de82b2820f009c2da85d30be622843d8826309e201b45d2837d1829009e27884a9020e13c403680ef0bde009a097c5791881041e08384f115a613c46ed862d00da16d42e985f311361f84343410789e201b41bb812f01ba041ca4485d31ac104be278806d06ee10c40af812f185910c6218806d025e31321bbcab306ee174c346810715d50dde1bb8ae689e302442f58a45003d137e3ac85eb03b614242e587190b5e3b1c29c871b0c961a94362439f8ba2034e1cf80b68123034c0488af288470c1420c40d38a8202445a480d30122007c3c88419164a0f4c2c58afc81a702440698b4885472c0c58440d381220a8c45087b101a6108a256c50f1aed108e30d8b2487972d1c5398b2481a7024406986810122137c069cb490546226400f83f306463acc143889b11b61f841e58ddb14aa2c0c06943cb87e60c8c75982870d110a8e2ea85b51e2617ca069caff160a2c041e2931726c9024600f948101220f2c31180910796007c21183d30b162d4a048c01f29020f2c048806d0bde034c27882a3063e03740778e22863f313c3c88c288547007c1518ddb07a6162c2ae42a381a60f2c048806d003e0a8c18f83f314aa17541c184ad17f22f1c3708bc0895b17542da878d174e2f148e492592909034e1e5809101a62b4c3c88ae88837038455687911569034e048806d07962acc20d8ddb01de0de406984ad1b8518be5ac86b917290f2e1e58541a902007a1e5c091079615042788a9a8a830f2c5cb809100da16d42e985f311361f8434243cb812212a42da85d50be6024403686e2821f239c895931107960664768410b8216043c01642e98852510a048c091003e0ba4a4085410c472de43c88b968a83007ca4085d50a82188c3c88c4f0dbe2c0a311c5d518522c0c31187de8a8352042f784e30c5e52042f7854109c50ba6345801f2902196420b82e88cb319640488b788cb302442ea80b711421ec47b285d51132188e89591c919a912d6759839922a910761df86591e21024600f8091069e188c36e84b5083a2e6236ec3f30646295436e8ddb0dda17549a287df225647242bc8ce68dbb0fcc2ea8a5519924d1437587de8c47024400f83230c462e5425acddb0969188e1a786dd07e616d46b08ddb14aa188a36ec5d507e616d43748ddb14aa1bc436e8eb28de316d43ef8d6b0ddb15e465f46e98baa1ba4375d12b239233d2374c5b50fbe35ac1bc8cc88dbb0a1c05b889b25e61b72372c0f50bfd1b8e44c889b22561f848e4828a8123007c19183f3069e02443c68b9714aa332c2ea93450dbf1f7c89591c919ed024600f8323146602445ac832301220d3c36f85d3172d1b7e1e883230dbd02461e68a33069e0fcc2ea86e3189e024495c8c1e81230f342da80908dc717541e886dfa2aa1b7a370c19b07d2163236fc89b016d1b7644c889b22561f848e48d6b18151b6e21c853e846b03d410f418d912e1ae4070823480bf1ae46b0401f803e0d3c00f805f031a376c31646238baa15e467486231981017e02f801f0d630d3c1c182a28d1f17546e4459386f232da0c6c01f0706007c0c68ddb0b2506360c6805e8cd70fbc3a98b3c82eb2b54a458c2e80bf05d402f801f0c4f0d3c6a3417580be31f436a8779023e435202fc4e90cd6189c347805f01ba3254083c5b502e9017e313805f00da19ac00f834f020d1a3e313805f00da301a218c34f031701b4627417f95ce225c5594107820e2afa02fc62708621a3c00f817f0c4e2d841fa85eb040235cc084805f0876062c58886b10d9f1744364d171016d1aee36a8b968c4f007c1a785b50706189c5fb46b7913221b42ff417f82fe16d42ea85f3113244ac58885d52392317a358d34518a51a3e2f782ca8d132c2444b8b46859713dc862428b9606307a117c045075a0b2c164828b1c5208bc017468796062aca342cb0316b119ae2748685003e19ac3438ddb0d1216d42e985f3113244ac313857916ba3fcc62c46898b6a) (ReplayFast.packedGroup 6 0x357c3a983e519e22fbc1a6837d19890d361de8177069909b62648b030fc2210c3ef882f04da221c67882f11aaa1cac0cf91392661143e6258b030fc2210c3ef912b17220f8c4548d5504da357c7f98cf084db52041368c9089e744ac74343ab8b1e499219fce3510e6112211cc239291d0c0e1d183ab067e0c0a278c4ab0daa099a270c4ab07ad134e36a884484eb09d48e344c1863a0a1c26942678ea614042608e3481db170c076410f84ce043a26fc3bf1c750d362e180e1279a1f8c41487af066e0d349bd898081170f6414382c722a20fec3ad8e93045a1f6436c86d71c96166c04544d790e20dca264c4c90019134e77d83f9022206ac0d780dd008a0eca264c38717dd00b604d802c86bb0fec1ae44c58aca11dc054917883470f640ed81a2876702c4190815086bb0ecc2ca94770f0e1b5c1ae44bfa4ee1d3a25ac5970d7a0eb43b6835d0df5127e8b48b02892322e480a44798bae4f4a227c86f09c107ae29081ea889b465444b43d78bae51f21c6c5bb0956139c1c6406980d22c92049c3d7012511262eb84ab09ce3792218d4250a0222e2211c3c5063110861f585dd09b638d43c0844902721cac2af441d8b8e14f220dc045059110560e88841096a210a1e5c5d710450ee61e68eba80c3018422b43b58e6240821c9c3e1066e264c136413b86160cdc09d42239daa514a0d4c1a9040d00365a1800d0446376c59c877516321724a098b1d167e08741b5d18f15e5088e006822316622c94584836b163a0f7c15189810fbe0c44185912b15222c4428f948115e6370459f436b96122c945988b4905461f7c3f0884306d609b4588436ba2560f941b588e915210dae1f287530a3e2bcc988819913022c743ba8b191b820cdc59f88f9175e2ce2166c5c326d5088e00683d90b921dcc37e877519e6168a0b3d3b70599018673a8677232e0c02006cb431662003403086c7168e2c2435c816716121ae41a890bd1176139c595416781de3f1c06d80e1150d01865988b4725b62a441e880db00c22bcc1fa8a8901ea1054184806b82ba0af2030d2db15222d1c8db87df225623848e38b108063036c07a82bc801b00345a18b47164a00c45798b3100c22a4477087e510ce1f3c3f480db1ba22cfc079806b09224804588406b9662036c2e092230956175c33084bf09fe14042138b390b8e01ac29c4061910e1cdc39d8dd1167e03cc1fe81db0bca1d6ca288201233e505c30791071672059c2eb85010cc21fa415193651c362c62018cb3100c21b1c58486b91612088ca4080311621088e0f68b1d07262cfa030cb1d07be2cc41e0806115220dac24883df1d99018658e8b310b820f043a880611622471c1ef87ed22561f8442081e903ce03440b6840515fa088c58c833726ca07ec59c8199034e2c8c59f4061963a17941fd8287063a5204a3c86d70f0e2cfc030872b1b8240843f68b190fc20f541168cbd03d10e4e0de81a720a90ce6323836684470f541938223229214a40fcc57f075617f205ec73d0c4100360068b49164a1e3c5a3400d96622d240068b2506722a42006c00d164a2d1c5a18b1d07ca02f459f8de3120d02f65a3851f16222c942e087530bba12ac76c88eb0fc2236c127880b0e063c942908b38801b2cc457980bd16922c9454880db001902f657980bd15e62d2458e9183167d02f605e8b471692170459283c1146600342108eb71612034458883cb063a3aaa05ecb49168e2d0c59281f901790dde31b8d04862b05dc0bc8cb285e7113422782f2855f041c00f85731a790a76146802c820f15cc1bb801f020e0a741c988870e5603cc36683ff027233b417883150b6a0abc66187df025a21b40cc86e50cc50e4e0838377003e1e4c2b98d57171a106c44a8392853b0ffc2b9821a84eb44b4136c3bd07c2135a0d1c3b507fa03cc443924d03463cfc8228ea6820f041c1368ddb07061572136c01f04da15cc6ab8d8f188909b62f7801f04da229c2b9827484db09b40838573003e0ee2136c01f06ee09b414e8573054b0a9468b429d803e15cc1fb8b8d083a0a746ab898d18890a763ef912b053910765c682e70652295420dc29d24b20aba14ec5d5239233b2136c01f06ee09b42b985790436376c6a5426d86ee007c2b9826d053a356a208c30f15cd0e2e30a94d682df17440b74377803e15cc2e880b711361f84157831586fa2fb2159c38b0f71098e227844d093d041e00f810684b350fc6a842138bda0ff48cf924d25ea076c3ad83d3270a181a0dbc327179d06d62ea8213016d062e1878c9682eb0f541438e2d125505be423887d016d045e08b8c8c8257241c66a412782220c8c1fa83d1050e13145dd80dd22b64564724825923f9045e6ed8c82820f15cc68a40dd82224ad477d40278d922c0a00fc01f004e2cc2048c3e500da0f0475b812b022e32aa036c841024e309a033c3e31c29007e01380dd003e019c3c894811a8d019e013810700da03742f7801f083a05bc1fc85eb2262019c0488e51095213ec17b909715ba0c4461c409181222b7a033c107003e009c06e841d02de019c51f806d0b720f9468e85d30be615e42be817503163b0456284f308f1062e207863a82df01b454c948b16ad037606e85ef020e01b4077802715a2308406c86131c45041e013801f020e520431c8262820f007c15983f9022249b42f58263004e))) (q (ReplayFast.packedGroup 6 0x4442e885b905320c8c095815702a2139406885f322e20e3a14cc5d1053234d461f8d0b05ea25f214cc2990d0a344a14cc5b905320f9435285f309ca0ebc0a946a59132226c47387e1120e4dac60d80e119b90a666218ce91a760f7c4be412b993a330465d8cb307d61cc4274889c804f009c1c284c926ca1f8442183c5053204aca4683dd081114160538256853313249b287e10ad6210c1e2812b0532102211ac43318b6141460e4027870a2f842e885b305aa08d4352856b004e1b249b2402785aa009c60946a58b6615ac69f84cb19691a661c28d0e8d130a0c1f382268d0b0b546518c230d121a1463246899df606646688517866e483a11ac56b1a421d4c2e9851709921a2434c8c25046a2ffa34cc4630ba650943ef87e911ce1df41c0872b0ba61d4c888885d09fe305a344cccf18421a24631451789922f846808c2501c2509425585168d1b0b5456446898cd62402197c32f12011a1e685868589a6334217cd27505f104ae2e884c918d604aca4683dd1a421b54342877e82573484635812b0d0b23ac614866b19a90cbe611866b19a104ae095832e8d03241c68a42cb984615ac6124209971215ac5c640338baa16e410485f307c600ca0bdc17b1a09094e01082ca819b3bec0d781ab148a167c08883f9014e02c403980cd04a5199620c8b31161228cc5a34659855e0aa232bc2af003e2cfa31dd1a7253d0a761888ba484a70a741294639879216e40f34637895237d2316c31d050e0f5498a408981020222308c6110c1a1d12154c2a91649189e186921e805b029c01646078c0e0dfc311c2af167d184e1bb8df70d9a1a3a305cb790f262e52303c37f003d17f65bc830b16b10d361a68c5289ab135441c40338baa00ca11ac235291d16be1c28ca68113002497e808885470a8c59845a383320dca2c9c7311785150625594830a8e136a28ec56b1671132616a8487070e2efa0a1c16d02860762243c2d508270abc58c43c38f2633221a6c37f06570abc58842db992e241c62f42d586fe0ab6157837d15f90aa63c98b4682bf0abc0af4185855e2d22076c3bf0b7203b477184b9212906060c08185030206c405381d8851f103c567426b833607ec0f782db05aa518212fc3e31c39089e2e2875107860384113889711b2238c41a87af28bd08c62e2820e83c717143a8806d0266078c19e42278d720384156889684230f8c26f403b834e4b3470f402f8076331401780a909c60c24118831d0642089c5d18bf1179a2f945f983c3042108c6017830917de0c9c054822709c608c461b8d431a06199463d862b069a0a0c1548842846302a411384e31aba0f1c2e0876911ca1ec41a68d1a8423170475f4149802a00440e1402f805e0ca42a0402f846200bc1368149249a09ac12f8279042109b60a392f48423221c054822708be0842135d24d07fa076c3ad841325ea221c079828f1715097e01785ed148a0cb2118c0a904621b1c194826c8293050c97a402f805e00ee1958bee805f09b413c826d04d602a41368231064e089c26481c5005e05240a6812304be00ec18283dd0612121a01dc03b0a3900be017827904d900be0178541864e09b2296d01703963d4a294cf9708e23e3a25ac0550885084625382111a5900be26481c5005e0c841c442e3a4ea2074394402f865a0b8c12f826b04ee00bc0a380a9044e13dc2309001218e41ec7b78fc7211a12d4952451d963606f482e905b1ec241b453284b58c664f42243cd1b189626046a042118422139c6a0402f865a09dc135825f0152089c26481c505c60c2428e86cd24ea00bc69684b509ce08467cc8489221d00ee58d81bd20d241b42438f60805f097c13582770a3a39bc054812308c200bc58d81bd20ba41b47dc905b1ec218cc32f803b238500be13b875b0e7a17a4108874f094e193c33b802f0e521aa4296451d9bee2c6c0de906920ba41b47dc905b20de4c6c7b044b5986e2e0c40d8c7a8027004c6c642e3815208c4136c4c9038a0e22118c3270d8d00a6014901903963d5209fc13f25e902a65f7837d04da02a4194823104da02a419484c9114e07146ed8191198a33c46ed817704c2047c6af82e316be32146dd8ff285c70f145c883eb066e1d4c0cd85e105c63fcc0f081fb0ef640ea0b3ce07244d02a666284c904da02a418e828719e20cdc0e283d9072241ac0c88177238240946a78523168902a60548d1a81d34bbc0b340a9998a38ac264826d01522e440d1811f1abe32443a983bb038a0f646a08cf10b860cdc2ee84ab0daa05dc6b5820f0fbe1f8c184839120d620d441c88290322353c14082d70a3a470482040a98992071413683d903da14a43bc8cf3032205dc835854101d20e240608545060a37dc37e832700020e8c1d292750ee21dcc8e086e7096a02a498490250cae409c815917326261cca294c4c91c5607141368391032205dc7068389064e14a464883bb19e2357c19b819b03f63fca074c59318ba03a42ef92651049164e1dd8cf1066e03a40cd882507560b822c7c5c31a3915fe1c6940905990606a47818104ad15f636a833e89a70f0c14184d28af3175c218455d8786209ca33879e8a832c6c0de90168a5306440bb902284db09b4772452189ca054a287c5091d8d0ef683e928920f109b61368d40869b101c8f183e51925010e0218e5884db1324625850f04da) (q (ReplayFast.packedGroup 6 0x1ce01192f5249a36b4084810d035601cc02280a702b203249268073011217bc27b812b037734542b58d0e8257014c21d937d08e9032605384c9078a17441788dd3075d030616a80c116f216e45b086bb172e103c71040c1823e008c264812b016611ec1c0948d291e033412a83a307320e1c07a810d02da093410f8609018206ec0648cd4818303041578911045d0e0623d8d051a4207c4635846307021b5447588ef0f5a0e3c68a44ad91d623bc3d6838e88f702cc26483c518c2374c23d412b804639fc09585ef09ee0084256412b8472523c09585110a0912b608f90bf12f215c44c7446388c631bc1f38cd6825708e4a46948f0bd6033412a85970b4a14441cc83a5021a04ac0228c68870317441c0877d22223b643988c5488f717441d7c5b90be613941d78158881f13a45c243ed878a374a1dcc1f11b460e8636a8c6a84ab06c40ec405b80e6016a02bd2f5249a09540868109035601cc0ea804508ce015c164439f8ba616e44c5439382a20b2405880a7046d0c0e39e84d11bed087e6898c65043e33fa0ddcd2318da087c683408b8baa0eec0dd40058eb60c741fd82f51d26022c08586ad0d7e0c0c002913e80770fa401d436d878a3a5a074d3c101d10d2e1f18404819316f40644213870a084a19ec5df1d6908963c78224865f3c6c00642f99e2600320abc3e302ad0bd6073862c855f1ce4256428d8ad20032145c1c5055d07ee1f381fa82ab0efc0aa424b8b2a159a0f1c5d5280a4d92011c385004506ee42585f282f70e1c5fb416fa6821d9c3828d0e82af0fc41f68c6e80670d349b28c648047008c2ea80330b7205ec614402380462de4019c1bb02ae00cc61c816f1ec900ce1458033077e0f8c2ea84a112fa06645918d3c8067078c12583e3006625f46a3428b80ca092e67086cf051506ee0118b59170a2c0c3f0818d913607720abc1bb0046343c2dc82d502ae1f8444d8b790baa07c42f9415782ae063211ad12b11ce092c9884033877e10cc0198840837706ec0f18235187231043679364846b06ec1f1823512fa34e211ac1e326ca1f84421889b08661a2c67041e385aa141c3458cb68377008c16a81bb16cd07763458b8483772e249b287e1108610cc5b741a58bfa2d820c6d3651819055e581863919fe05f4650413ba6ca343a095c19503ba14d2013cfb106963f72011c0270045045e35c8d1e816f19ec94f4027816e00ac01382d5249a06ac1fe92f50eb6076c1c280e307b60be407940e381e637843518f2881a713940ab40b781a602dc60f8a3319c1034e01380cd016e038c06984c9022e31141f585d31a7a225c46c88e7131e1dfa08bcc491a7e1a2464740d3948a038c05b802702761d8436385950b3a16dc16a80d281c702dc07184c9022e241c47588db11de1eb41f583370256225c1c98c06825702dc3a884c9078e1e7c63e82831871045e05b8d47031a313a071c32f0256173c05b84c905320cdc1ef83c10b6e10cc0f1833d0266211c61e84b92431034e1dc90d1108610cc53f40cda91e04340848053036206940a140b7816e307c05b8027019a33d46ed8cd4819b033462f8edb19c103360138a451df604442ce85950b3e06bc066871919e9033629e853902da014c2139119051a1f94067886708f6338205bc027016e034c06680e30376376c11a8c2481c70bd462240cd816e034c2e984c907d6009c066813b01c619ac475877d0e564d2c6ab8ddb1a29038e28a8117136e52340718c6c822f045c633413b8c4a0db2066c5b907d6174c17a813b067a25f451f80d118f217cc08880cd0a4108d6a4680e3873233ca069c235099102de05b84c901a6241c47588ef11e61eb43d880e308660e1461083938daa13a41c7c5cf0a81038e05b83e709920cdc069890711d61d4c3ed40d3804e13242e780e3187a31446ed80d31859038e05b84c90256010e16883ff0616010c1c940b781c6241c47987b1016e10cc197838518d50cbe05b8337120e23b4419873107d6168c77d40b7920e23c443e88eb0fc2173c16a828f016e303a147cb03196d038e2e780e319ee08d61c28235185a0e7c61e4235870a08d46908843086508d63f08b031a8d038e01382d51972333460c85b51bb632a407080e3016d06ee62389b71855050e284823882570e146904027828604ac1c28c23004e04aca458ae0828704ac0138ae1188216e476083df19cd04ae0a18dd10255050e0138142825704ac0dd948b188106ee095802715c104ae01385b3025606ec9b287e1113615ac1d089b7081e2b4a0ddc1bb05aa26dc561948b181906ee16a81bb0ad6522c60941bb8ad62b8a0a1c56b074104ae01385b30256132c1f285b305aa1a347608c14825716cc16a812b0fc2210c44d814308660a3a0a1c2d51596522c60c412ba6ca2b2c45f8c18804f04ac01383ff0d31009e013812b1b5a352c09580271a1e00ac264924d1b5a02240cc8c8719ce310418583930fe61534731412b804e0e1401584c926ca1f844218dad0ad608d468a4027804e04ac1c284c90376050c689832f18c9050ea4683dd0362523c264814305eb52341d181b1291e16e46ce816d28de14140ec41439912310c674830b072624c40a18e58837713240dd8d1318ca1a1c61141bb837635346728c3f0276320a0ddcd530532306c0dd8c588533241c89084328257009c16a8be1019a) (ReplayFast.packedGroup 6 0x173c27490210e5615342558dd527e5008e264803b02e2376c145803d00d200ec58e8b1116922ce41b588a7004505c6034803d02df15cc20c406980d200f4156803b024f0e0c5df4069807a0114034803b007a0e0c088c5b915fa37345a9406980760fdc3ad803d0a8a17b444380f3249a37841c1872b03321aa446f80450b6201a4064c573163901a61f3812d15f900f61c2803b8076044409382ad01920e440b7803d008b15cc588403d87220efc01e8b1916ce3054185825e807b0e441458045163a01a401e416f85e20a2c5888069161226045984073851601cc02240438ae62ce201dc111024e1e4401d8c9702de1e4444a8391288a0c7c0218cf682df00ec09381558f2215ac6a9413b996e327c24f8c148077049c08885cf0076172c1c887191e5233cc07186f7073212c492d87890b3a14f41c3816d22321f7c8958b531b82369c0fa403b824e04442a2813b02aa0dfc104803b0ad632fa01dc56b19ce34e401e8337020a1a3c16e803a82ab2d8462f834d231e321a09fc3bf09622e240d28e3b16cd04ee26481a30ad6321c67380431881049e66a81110a8a049c5bc8dc10fda1f846828b0303760e44614412798d6044426481271a421b542698e35063e23ac1c887e10275049e2a280e30375044608785730551043e2f783871d5104362f784e301e3079467a40eda2562712063c1770c3901f622c88f500fa07f2045cdc1034e0eec01e833703f500260048886811350241c6405ba59e116401cc07d02a100ce25583d710c60ba2011c4d316110066145801916620064145805b051a00e401185d500660c8c17c85f311361f8404494750545022600c828b00b62d1a019c023003200ca039c2ad08262c748c78b3880b700e400c828b00b6376c28e405b8032195a01cc28b00322c9400c82ad05162c6400c828b1662006414582f90b6a022c0114033836a0caa011c019008a00e4011808901d9008e2648039004601cc019805a80730064145803915e501161458af280730064156828b018e2c6400c828b164a00e400c828b05461f844218433163900e61dd811107f2076c00c85b9003e0a2c50a831d0d9a00e433185d105f201142f98899113621b43f088db03ce05c45988b3f128e2d1c25584db226e1bfc13140398032285436683bb0072285418e83f902220a1c17e86790d9a076c00c85b9003e0a2c1ec8045040a0be48b385951c42424c3bb86fd099d031e264828b018e006459240c7803216e414585d105f20a2c58885f307c20fb201cc5b9051600e42748b35044a2cca01cc01f051617442f98e211132226c59a8b4112a62d2c43687e111b612ac2ff81e903ce1da489b84db018e00e40b886af0d661bfc17940238652006400f828b0046084c09f826d16620a2c17c86c7168e2c24a178fda80470064145801f0646008a076c019003e0a2c59f80c985161472044cddb00320a2c01586650056049a019d24d03324bd408480f50bda098400c801f05162cc45a39473119e381c45380f30e5603c4366803280e70064145801f0047016c0c28b3f00320a2c17c80231661016e00c832a808b0a1c0d4403380660a0c07082271f9e0b647eb4033960217fc19b83e709ad008e36a84ad1db100661c2801880431aec5b040198066008c010831d003201142ea85b903e217cc44d88db00b6347c1e6915507aa05bc653405b808a17542dc801903e217cc44d87e10066008c010835d00b60dfc266405b808a17542dc801903e217cc44d87e11132239c019802300420c746878cd526ca1a04087837b194d00ce0118021063a006402285d50b7200cc0f885f311361f8446d9155166e395c89b83d502da1bf429f8387268d00ce00c8d1f008a17542dc801903e217cc44d88650fc2008401183d906ba424c38c86ad00663424a2184271b7214fc14a8ca88067008c1ec9093004201142ea85b90be62264473912b00660a1c18e801907e222741cf93110e560e8c66a81990a161a042b28453075900ce0118021063a006402285d50b7213b42f9889b0fc2236c01980450baa16e400c84ed0be6226c3f0802300420c7468f837f050e16e4117816d27be329a010c01900b607c400c80450baa16e42f98899113644ac3f0802080b7006402d81f1003201142ea85b90be622648958d2119aa1fac6e0819916460b4a02dc019008a16e41f883b880672cdc10f8e568043471c0194019808a008c039805b00420c2404483e3077e0062044c3e30baa32540768c7c80b70f8c1df802307b233cc0c6805b061224c420588412256471c1a6817d190d01ce18e80218aae008402dc0b307c60552022c073008a06dc0114045804601cc18e80c900460c74264818d016601140d792f5249a36b41368109021a016c0449493094e4edc02a874d1ee506be01184c9077e0c741848c611262102c0be884111ce321c76c8d52808b0c2417885d1019a02cc2dc8023274a24c4272816d03b206bc0d59493008a10ec12b8152831b17bc1294073804601cc2608b79004601cc260824d031a077444d915507aa2e2474c8b66831b063401187e111b6455459b9119226e0afc160816d0dfa14fc1c38650849b008c2608b9500460d741df84c103ba22843d88417081108be1ec87190c0614fa10fd1372372371a060c6ad288501ce060807316f203265b083e103ba2d4c1bd83ed16cd))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec27a810d1a7a34ac6a580e101122c0a086c10d283e3492086c7530b862c0c3ef8387012210c45f4409189c232fa036c17b004a01b46ab878f01222e3428f8c8b04ba34f2048c78f0b8a0244676406d80da043428f813a821b04346648c9509a633d2086c78f021a1e3c09a8c7d089a317a09ac78f07ca0a0c1138154821b327c2268cb680db04fc2ec83e50ea617143c7806d2256239c9888d93123251ac2aa84d4804b00941ca403391ea1164967915f03b1009601285c90bf617e427a859d02c204d42e485fb09ea17e42ce8161021a1d4c0198c390b8612ac62083d7102d058638c93ff1e5100ce2fd84f509ca172410e839107b245e43568033170a0ed467040338ea6170c0b085c30ea605bc01983b519cd05be693918f19b505865c080331711057e0328ce70ada336a086cc15195e0e442b68cbe804b009408685fb273213d409acd530ada34c2086c51f0bb2043409a878f12fe4e646a28c9519ea16c42788d50826b055409a813e82ab0e1c5f341358b8a17643a9851f0bce04d462f82db066e145c47588ef09564d8c0cc880b0f5a321c96e85530d9603d427284dc826b179c1c386d51db223ac47788db0f5a2a9c2248bdb079e2fa2086c5d90a3e179c6648cb7193e314c2e286d509560cfc1338caf079e32fa012c17b021a009409a878f172a0ed467a4135826a04ee1c38b52826b019467a8065183e0a1c18e8414804b00943c785fb172a351464a84e50b8604d2012c025170a04ec6a24025804a04fe1c38bf4804b00945b083e51bc63b62012c5c30bb20f943a983bf1bc6246430d8133004a128442084b314f104ee0e88235108104360868b668223104455f410f861e0a4a086ccc90f1e460c64f41078bce099207dc019189503de0fb8c9e81db00646ae40e38032331206ec0192471032600c8bee812b118404a40bb8f1e2e5a052c019172101ce00c8ae480df0064648406980322b94021c019014900f600c8d5e8077006468d40279bb6358200fcae10622310200cc01f003217bc31b801f8992007c013815f070e007c0138bf70f222f3a013c38305160e1457e401f807a009c00f85ef007652041ae813901de12a427d80431f86011606d80d91871010e00f8ab315ba365c356856b1e522b8201dc01f004e01bc6e8813901e61b34443872b007a0ff42f681db008a010c3ad83451bc21aac25480690a4a00ec039406f808a007c24a4045807a009c022801f1ba204e4071806e808b007c54d801f008600f4013804501760e44037c56b15c1011655e91c7225621041f083bb07161012021c03d004e0d14022801f00de374409c83fd01e6221c2f681db0eb6378407186ab008601a61ec82071fee4452021c04300d101be277801f0bde12f2022c027003e2b4a01ec0270cb2043c013c385003e009c05d83830ae62bf2013c385007a17b48e280f3068a007c2f7804500de03241e98ddb0e2e162c0c8828b01de0cbc27d8e1720ee50bc01340c9870a05f2022c03d069e084c1c2803d01e61b341a7801f05ce032403980450ae6037458440c9803e15cc5484073983e249c62f403d807a007c1e8942b063602ec1c183850222011201ec0ed069e03246ed8209007a01ca064c0ed069e007c173838501ee04340648dc10ae61fb47218b0881ef15cc5a340ed803e0e14548810715b903761f38337078a524406c8283061a1f7c3f28b2f102a20442c887550eae189c17582a701ea03dc07d820b047e198c10c819902c101ce6768c4506ea4ac2021c545008501a62b58c648087249c165403b8fe637cc2e780230fe621042a787b280470eec2d6401f804600ec00f40238046188c01dc38500e61e4401d817b02bd00ee0218023290237dc6e886070d9a00ec1a68b670d1e32da01dc03b00860c141cc8cf307460abc03994811ba212c46fb86cd0046181c39e8069033203740f18d390d1e321a06eccf3027e2dbc5c48def0aee1bf45c08771064a1d3a039c0730046181c653407380e6057c1c38bce80e7010c01d806903320c141cc8cf307ba37445bc81e31a1d01a618283a3055e0e6439e8df7098a11dc38b87728087008c02186071985010e011821b0076010c69e806919160d740158c45052e33b46cb83370d5a2604794829f06da352a034c069188a068c1c88b8d0a6e352a034c3e10c69010e0118d14807717bc271802300765204034879300863252034c5ef09c6008c01d948118d6010e09786130c1500ee15287931aad008e011806907e60c8c52a83850826008c0348073070a00ec0218ddb02dd010e021810d26ca463c3ef8b1d01da33da039c3f306460e0ca0a839d01b901a601d8069085e0e4479486ad063e01cc3c88d971a8d01ce01d8069085e0e4479486ad063e365c6824069807615140aa81ba8077008c01d83fb00d20c8c1c28a55082501a601d8023090e00ac1bf806916ce0d7409d40698786329a01dc02300d200ec01581711bb601ca0b8c02b02e105f61458b31168e363c5844171821a032419b8573168e37043f788330fea069c1f485cf166219842a48372821b15cc5794069870a00ee011802b00760d74034803d8ad600f2034c35d0e323ca43568069021a1cac8108c1f1b2e3382086c35d097e4fca034cb591b2e2e1201ec54519ce0824620849f1a7100ee011802b021a008c015860b06ee37043f887ad0046) (ReplayFast.packedGroup 6 0x1d441098ae304362b4c499878f15d22b34810808b0e5604fc55e421b84262b8c2ed820900e6086c5748ed70e560784566421b84262b8c1058ae704120fc42e2939a84272b340cd83e904262b4c1058ae7041201cc2e28177025a503439585e11dae2ba2109cacd04120f8c1058ae7078e1d4419b82130f1e2ba4a408abd043309ac01142138412082c573819b066e0f1c3a886f51e5a2ba4420948105c22af2105c0730b92504c566819b04120cdc0bb820b15a60f8c1dd81c503da2b8c0de93b104be084c71987ed07b2157455942138ade33cc570420b80e64fe457485e10412376c57093650fbe44ac8e48acc814301cc2f286bd15ba0284247420980d60df455442078e42506a032c3e3079a0194103840b108244ac035820915c637045664209879a102c42187e100e6093c57091f106fe2a42032c76100e63a645708acd08660194421824f05cd081e2e283cd00d6081c3f088db0f8e395c89b876901a20a840b686fd0d5a2acc6d98aa8840f210c7b241e59d320ffc124878f19ee37440f241fb8b8a3472066d48f0472051c2cb920c80af03341bf805683eb4bbc26341e98bce0f3a07dc1f516b2311460f80fb0bce17e4a0b85c918823134124806b03d20dfc58441f5988a03ec2ed941118520f8c0fa8b09033a4ec40f587ed00d61f843ba91f1189a31043a885c5281a171c390816d0a7a13fc40584ab187107d61c38ba483e309145d7407b8a12178c2e3873d017a0c145918e6b0cee0e9c763949b00f507ae0f580fb16b207c42e39439189e0fc4a2e8c452736170c61c41f181f607ac5ac8c4126ca1f7c3f1912b1052307c19b8ff30ed6313c5458c4c83d703ec2f38ebd282e31046268249183d07a62b78c408047066c011947f075621020f3c3c910260aaa0f1d41315c506965e88bb71d322f2202fcc4f00be351a093c62f1709039e0ce819f16dd038e19b870506910246078838880170f541db8e4f0016039c04840c18b024a5a048c39b231101ae071809119921724035897f16cd0246071809100d64e645b34091997e024458c80c10ade330a060c0e3018206940938ca6834b01ac5b38c9f01222c641ef84250f1e374466540918b5e01ac5b381e3159202446618dad17c2332c629878f034902460f18ac903ce32fc2de8751196e3b8404887de83cf01ac5b3939901c5078e071806b16ce179c0f19417197d078e2de81e3194e0f04071806b16ce327c28f8c5307ce1d440788dad291e332c07a85dd0f1e1b5465b8ed9095623ac8fb87e111b6202c79981eb226d078e96d80e282e3176c0ce82c28183517465f406b81122b240358ca7018213643f640c181122b240358ecb194d022607180891632030466185fb09ea15d465740c19632038ca2e8cbf01c617ec27a857b195d02260448c1500d6329c07180f10bc6517465f85fb0bf232dc2df84e509ea17242ef84ab195e332421487510afe03440f187030a36198441c87f510c603042ef806b194e0f8c8e381f518a603d40b841e38bbe13940358ca707c61f7c3f2912b10ce471c0fa944318a603d43568171863a05c2044c06b194e038c0f18b1901e2517465f85fb196e13d40708b03011232ba0f1c0e3038a078c661945d197e064465b817901c23eac45d8cb7197e32bc9e08dbe83c701ac65383e311521fb43f0828e80d7038c03592db1591006600c8af0805f006401740a9803202a2006c0190019077600c866683a3006442741c78032160a0ddc0190f2906d600c8584835f00646aa41ab80322d0a07fc0191a8103de00c8cf080d7006466280f719964fe466481ab182a438c470830918a603fc00c8cc527f2332465b80db00d506ae2e294850fca219c6ec8cb681ef0fc40d58cc31bce1fb43f0828f182a238407b41ab8032331409185e31d7a332465b80db06de314c47080ef0d8e29fc7e341a994be3b2a0d3c19b07c60c3c07f827a81ef03dc62941a5838e32da0d1cd0f0f1e35420c6cd2f19fa1e3c698418585723dda0bec2871ec645420b8c135050e0ecc8b0815082df190442c41618b9217d201bc0370d3622ec554415f877e490c8f840378d221a6c34a813b024600dc0af809d0b924fe419a8a9d01de0584293811d021e3e9a0b0c88701e61d1c984876e82bf2ef434a813b02c22d840b0815f006e048c34a813b18d616241a786cd05ce31f408085db1c4e387a0b0c0370d362d4c5f38bcf09d612ac2c486cd0679057e01b8cd50e963b5a087c0d901b62e7a01bc3ff02461a5409d85e50d3611845f38bc3176a17ec272849d092e040c01b8dd101e604e436683bf079500de00c8bb50206144c09183ff066604745a990091ea2123c01b872b0e8e0d94968810e827704ec09f409d8b92027209fc3fb27b904ee1d89478826b0e6499c410d8c8e2f5a078c05700db0e1c0644057804a50e42e38a8b00ae351465b8d390492338202bc02500ae17ec27a94390b8e01b407840578bf613d4a1c859b15161d6c28f83fd249a221c079826d1bc206ac39d86f924b61aac1db83db070e1d2c02b8bda81e32e345c0856d171101b601294390b8e17ec27a8a8b070e03c4255806c81e3355c6618d4b049233b2036c5df03da2fa4036815f231e03c2036c5011992327c781826e804b009403685c90bf617e427a859d0b9a0584019810d1ab2332c6a38d531a6210c42258e62821b)) (q (ReplayFast.packedGroup 6 0x4bc44381af0e56067c2e2812c846301cc07b83df00da06ac0fd80dc80d300ec03480f707be037403681ab046201ca11ac0690152138a06ec0dd00d508be255825a844f110c220864f0be108960de80c516d2405a111c5c7286d087ea0b819084371724054421581422e9435c8bf48427090ca108055283505de0bb806a8423084481e847d208508462388465207d082e21f92ef1cbd07e666d8cfd1a4e0f7c0af41f7a3de17e20f2c0db19fd05c61ea82c903f20b12082d1e916a5027604e8485090611ac7c8409d8a5212242399104805f00bc19380c8805f00bc193831d013a1b340798104813b00bc193831d013a171ca1c8104813b0c74193802f020a00bc36681e5064e0c741948309017a188439d809d02e1057625883bf080a2104421912b0fc247c45c491c7190d04162368bb4805f05740178327063a041485590a5103a053c27a92891ece429c2448bda820b17ec10584f503ee09b418e881d029e0c9c091814d028e041423e832717b504169448f6d1f8a3ffc23f92891eda017414881050976431c15d8ba90779082e0fb831d024642fc0a7814d028e13d41368f711f92400c23f805d0522041425d90cd05762ea483e410598e204145bd41f7863a0c9c01785fb023e42ac0a78f7109ea11fc5ed402f805e17ea0dbc3a11a4103a62cb85f6805f13d40a781e5064e0ca401780cd00aa1e749fd84430c1a183c2e385f9008217947588184805f13d4074802f24661104a2e81bc81d300bc2f385fb029a051c27a919903fe080c8dc83a5036e03a48e5945d1c0d0796017800c836f0e647744171836e2d3c5e48bcb1a3e08540b841b7877e2d4c12f8bec83430f0412f40e387c60792066c52d039a07247ac402f81c622ec19481b706fe0684071802f063a0ca4078806b019a0eec25881f71712304464341f7863a0c2419480e3034203c406684b100d60eec73884068343038c01781a1064e0c74194830906fe03c403585e3019a504c2cb85c903ee06cc105855f0e960844233843f103a37dc75842119a4e08445c0420ba35e46a430c860d0e5213f20fbc1d90ac615848af92ca83e302ec5ca41e587823a720aad1af2706007400881d906fe0652090c64f0241050e2e48775282603c2084d2f50212090202bcc6b16f2055468a402f80ae061c0c18189005e074c0a9831d0652050c0788c6b1a2a2de42e3943902ab34840fb8cd482a7095c96e414380ae0624a2e802e80af015c0a6815480af015c0d0831d01c607a427a81d9245649f40a94057865207c40f280150022038c0d081d9063a015ca2e81c280af050c906826d0142015c6358cfd1a2a34842be8cd483e3171c07141e581c617e42ce82b48343053c0aac5fb01c503fe23b917481c70dfc01740d58512039406784af0ab502860d080ff02aa0034050807b1a0a0664a388b8503363382050c0a11a8a01ec68283d301fe17240aa800d282633cc0718d3c8143078c6a380d5170a01ac07f81e526221fbc41980a103c6351c0aa800d0c7a33820f2c1e31a8e17841f88155001a03fc2e383152819035603580ff043a35142f380d483c70684035807b1a0a03fc9fc8d450bca03560aa800d056e1f8c4148ce105ae1c14a0c407b81fe035403d92611a8905fe3ba85c90a1207c203dc0d502aa003407f817f00d60d1c6a3807b03ca34e20bfc17f0006078c3ef912b04163b2c5c2420b83c61f8442180d51ba233846a3878f0c51078e06a8155001a03fc72b91f102da081c69c40d582aa003407f8d3d03c62e141f185db2762067406a87ed1a8a1f840b882b7281a34e4035816d04131c842f841e382aa00340f18d4707ca03546a28347034201aa06acd3d02aa00340bf800301fe1dd403582091872036418880d484130554006839101c5078e69e8155001a05fc00180ff110e338439583df033e15bc69c85c7034201ac09687f30b8a0c446a2853b187106861be8be682ff03fc0bf84f51a4a0554006857b0aea34e4a2e8d3c82ff17ec07f40ed849e210a071c56f1a71037e3ba806a81ab0efc0d040a1a82634f2045c45706aa19dc3104073815203b2032c3e50445000e039800315ce1724032897f1535000e03985fb00e6019454d800315a6022c3c78ae915ba374457185e7282e2b8428092f501ea0ff43c486cd09ca175c2558f03089d022e039808b1086236c050806b154e2b84032939915350286045884311b61d84050817f15b90286566800315a60f7c1ea808b1086236c3f0884111ce01cc0328a9b0bce04cc3e386ad01a20df46d7822d06fe2a448f88ae10b8e23dc571890715d20ff409d87870f120ccc39d84a28117000c56983c11e5a2b32001cacd06f201ac039806515364e645708705070a2a440bb83cd0b8a51c40cc876101c60cdc16b8825105a20bc43487af0ade40545718dd115d20fac56e8f1d06e60dc435786b30976037c06a88e10e5a14ac0018abc80cb082c548838500e6019457385c90412022c5748acd076a078a032c08b15d22b4c3c7806481172b4c10480730bca022c5719481017a1cf418283a70426028457381e515c2171c28492d729363b3a050c073060a0e64a408abd0bca17240b0917905361394050408b81162b4a109cab315a609d455e408b80e617941048acd2042463c3958ae10f0e04fc1cc8abd19e6022c3a88ae684170824039820b15ce) (q (ReplayFast.packedGroup 6 0xe8c1cc81e1074a02f43ba800f06fa078c3a7871f034e2164893815d0715078e01b866d0d3a1c7c19c41e186fa04c6196802f0665003e1038305074a0e641d19481017a1dd42f4873d03c20d9c38f874d06fa0dfc42c800f001a449c0f18131042a40e486790df21de439c334924a83c7085481c81cd1f05078605e873d034f0df41b0874f006e4f620aec0bd0e7a504c06188bb228211da062c0c502ba520400c85e5282e07aa0aec0c5003217940f681a723e22fa40ae86ca834f13cc3ef415d803241440ae8513000613d4002857b17d1031600c85e5034e505c06241a78032066c1f4813f0e561d2c1be806b025a161c0f040c5803207dc64381a703c6000c04d8d510ea2031406e41f783360fa42df857b000a1a6c09680dc83d72fb42b78be883c7078c1858ba503d603720f7c57b0009078e1df8e67069506e609c946d05cd06be1c3885482cf153c2a6906482c741842a890ea82870a1c1e883f3076d04860a18121070622f2090c12102c6077c252416382c602041c2837903724e640c84121870a0de40904143870a0de43a681218322059c2e3850e8187178c0fb40a9842a043c7e3408d811a001204dc0a9028613d40d7809b24c24b3a04dc3d919e6026c0d781d70152026c3ba8190813702a493080a9028606bc1ec821b0ee617e42ce812103aa026c05385a7018504860548143001a06bc10d83d90ee6078c27a8121000a1d343ba82110aea0b920f1c0a9028606bc1ec821b03c50486025812083c745e42fc8909260d06be054944b07b233cc10d80a9028613d41ec820b035e178c00287750e9a119c22c88f5006603568fd80d4835f02a410d85f88357076406a40c3805e052c06182c4831b005400e80be82fb05f40e481cd1eb905f680d81cb1ead050e2fd80a88243472c09084428267172400c412f88960012096c02314d604b204ec4a7013a001206fc08125f903462338004819310a400240c5866e0f8c1dd821880db140423c4005800a0064068821d01920e141bc939900da03149b28e571a51034600c838501a2037c09785c91bb60644a098224825f034403580df01920adc69740d181a203de3ba801881a303440648d2f01be243469340df870a2caa068c0c901a205b472b88951a5d0346104801881930de403587df2256006406880c901be04bc96d82e681bf0e14006801901a22e049cc8d2b0ade349a064c0d10fbe44ac00c8385043a376c0648aef16fe15bc5be40c980324fe4698821d26222da400c821d27f20e1402080c881a3336c00c83450fc620a41c2834f001a0b5c37e815b01a22e049cc83831771034600c87e310520b5c37e815b1a660f1419b87df105e44ac3d7819b07d216a47f982e106e20e5c0f7872b18ea08ec14080f50e9e0fcc17e827917bd03265778b2d26ea2a32049c0db16c9022699b871c800b001467e4041a5b60062002c0d11a6200648288005003203dc63980411a56374404440419a4e15bc0648b2a800b03dc002804101c2078a020c0f70082170c0f14041800a4f343f28867003200f406f84e501ee0fec2f28d2f03c6172404984ab09861e243c3806b0d5a19d436b876f00821bf46938def19b5037e01e84e501ee00142e281e30d722c0c070940a800b037c5c080d11a62001400c85e507f61e2436681011d96177c3f887ad198e078a097cdc119b5001607b80df170230c41fd80190bca1e1c3958003000a52046578d2b2042336a085d051003103de0688d3081bf006428f84f9007903465ed80d101bb0df403540d1803203dc06f8e9901a2336c14c843301ba210a07bc0d11a5d037e1ff80d10ef20632068c0d10031002e3c783e5078207ec00540dd9a56349c1278d2e80f7036c03d40d18b920374006941301a103760528d2724c215bc69540d1870a17244bf80dd028603445c040dd870a17244bf8b73014a349c06e936501bd03762f087530fd20e1467c8e8119f50346068800280ff10fc977807e81b3036c06c8c3281ab033400640d383964072068c07b0eea01ac1dd85588113336c1f08a8b077e032400680d101a634bc5c08bdb0ea209ac19b837d0111034e064800d0bca505c1ff81f881a300342f2869f07fe13e436581f881930e1c5ed40a58e323ca42f893fb286101fe38b930280e75024117406f88865294220406d818a395c65840698bc6006201ec5fb0031005e28f8018801718fc212869300ca04cc37386a10e5e0bba002c01905ea1d6c1fd8e9302160a1c017800507aa035400591eb13c205f40688017014212ac01e85c50f8e1f9443380d30985005e0028d45002e001400c92db1a3e17941fd8287005e0bd43ad8e9302160bf41ea80d5001601fc04189e102fa034416687df225633d46e08d5700873b74a09403d8d5a0b1c116813a802f0f54002802f07f60bd43ad8e9302160a1c17e80d5001601fc331824716a5002e00b800a8077493403c92f4805709a41804023913e0b5a00cc0190706032200cc0dd00da06ac07b801900de010c0018023005600f411a840d0c4a06ba015c01900de010c001802b0047010c001807301ba00ec07b83df00da06ac052819b0bbe163200cc0dd00760eec1688023014a01a401e823500320d4a011c0dd077603dc1ef806d03560cdc011830f04d6000c3a8807280d303dc01d83df01ba01b40d58069061e000c05480730462) (ReplayFast.packedGroup 6 0x64085802f0d3608fc3a740b1817201045bc402d816200b2074c0d123960242012c01911760092070c0e9189900ce1c38130804b00640199261006600640068041070e0094a2e80e10e96055406140e1803251741c3800f06fe0104012802f0d8e02e418480e1029a048c53f841709be0962070c041004a00bc3638441087e004430691a901830854048c17503f207b47c94033801a05a40198019007a0304115802f0d8e0e1c0a780b900820dfc048812301c205240a381df025505260ec8149044d04ae828874f0be2184425a40e18e9a05742f89048818300bc00c803d0d8e01041c38131029e0dfc0488123029a1d2c9f78161027e433c07080ff0a9a3e4a019c169003200cc03fc0a500fd00ce00c802f001a05a401e814f070e00cc54585c9047e0304095819703f2075c1234197832e07740fa8f88832f43d40028f9081831d3449c869d01821dba095c12b22163e5410d90fa80670dfc052803282eb3e740fd910882c33ddc85881f7217505360a68f8b04323e720a6c00503da44020a3c79d01c23e4c0fa8f8a81c300140fd90f681bb02cc88040b9802e010409880b9019f0e1c00640b98142010400b81310032179c0178309019e05340a3826d023e4b74101913103c20ea406e8c29036e03840ba80b9032d037605085c3041e0372067c0a10032179c18486cb034a058406782f11301033e05080e10b86005c020830918d6343c0918283019d069600b8041005e0c2407d8c291882003c630815e832f00bc3638017023e01040db81231fc105a645d80188173179c0ed85c919e645e43b986f70e1a02e40b44175805e006493086c7219a048e020802f022f30a408b80a0823307e47b440cb844a3db2059c21903ea4422054c5c3160650240594079873249c2038cf1903762234459404d803202a40d28287061201340cb85e70409013605481a5050e093c184838907aa0134162835702ea065a026c3090246093c00681a501520e2403880790196033402680ea80f3032c07b828700f206fc08c8e8b001e0fe42c091671c6d096e12d85510a9a3fb20dfc1bd00f22d440ba9337037d097699b81c284b7404c2a78ff084af34440f283cd05be1ee2102c3f9256a081212ac0ef050e3c3a127c07d070a065a125c6ad0125065e5e780a117862d4c1ef8196848f3e1c10c8f90844b08647b3422382022de210ecf6903ea3d9a0f3c051241504ae0fc81f52205044e1c3802c80fb01f41c283870151041e06d80a08153144c5e7407d80320e1c03e40a38da203ea03ecd9502260fe42f38201291a041c7618123070a087409c80a300fa04ac05441a5853a2f3a095c74b000204fc2c98bf681530e14091802509f20272051c12306120e1409c81e70146461431d8581050e03bc05440a3802a028c1c2812b094a10f409d837f0349079e00a80a31e3e04ac5f481d30e9a17ec24b8306834b3ac40d28bf700d60a645e141d78436428a0eac74d0be200620d3c523152e45ac0da416b89ea006208dc11d023601e4a3840ff834e3452074cb9507c644f2067c17903cd02ce07086b9098500b61c28025803207540eb80b3004a4b740b582251d4100960598025009611041bf802d003207540eb864d259e033c1278340819f033c06240258032075c11180b301d2094c1bf802d003207540eb80ff0bf6243c5c483070e9218841218139004a2dd2121c477282503fe05980e904a60dfc2a28032816700b400c81d503ae02cc123813901fe17ec24c849304460d043a48243060e2e22121d24d043a3ac207fc01901d2075c0e285fb219640d424c81d1216103a600c80e9093a17ea074c02d003207540eb837f0e9603a42fc847706d20d0409c816b019d03a62f385e327de0d0409c80cf81222dd2016c24b04aa075c00c802d01d2090a016c24b09f2092c12a804b1be2242407f801903ae052c0a78bb3088646e416486d10482193c2d2850d005a033c97080f11739095612a80ff03aa075c1b4874d0a7e0dfc3a58341027203c41838d0a84ab03fc12592cf04a7094c85a81f5214d03fe0ea80190086436403b926106fe092c07f92c508b636f430684f90b02029c0a78145072608dc18080ab0da22e6a037c04b00dd094e0fc82192145093e3a485f0849b1544829424b8166000c04380a101b6040427581370f961f3489587e104930acc6f342478bc617ec2fc84931db9010e2f18042848b15447db424380961104120c5c7056908fe308874926061bdc362823d8c3e1d1211dc7490c4204fc17142358b2e504a07fc5e301d22a1407f42319f6a153c7e8422d83e22de2112c1d703aa00640b585e704020fe487692dc82d7179c10083a325ba029c0a2825701d205aa0e3c461038d06d623081b4812f118404b400588fe001210dc4810009086623e80048423139c002420b8aea0012104c56d000907ee239800483f311c400241f788d200120fac465000907b6244800483d7120c0024121917604820f1d3c103e9022e007808a81e30ffc07841e198c2118a060c6170c1a030404d86c4834f08f46ab415d8c8a12d2062c1391bb60b9a05ecb8d001e33b40628d14801f0064a4080bd001e1cf4a2e94130bf6030c23b808123621d3c93082e2801f00642f4873d1ba2003c237803702ba17d407483030495057639e800f08de00dc0ae84f8801f1cf41a79481060a)))) (q (q (ReplayFast.packedGroup 6 0x110c0d580b11c0d00ae010816b008e00ac0848017019e1a5c0e2802f087e12d422181ab0162107a015c021028a00aa023c02102d6042434e864501e20084180816b0d3a190c06085ab0c8e19140b1815100ea03040b58021005a02fc02386d10a7e0c1c62040f182d6051401740d58bbe04bc8ce8e1e818303040a5816b01e2065c01780c9235e4e0c0aa80d481e306fc07880c1029605ac9f7802e81e303040a580e982d60322060c16b01d2052c060814b02d64e5c0748f6d03f642d2074d3c1016208aa072c16b00a1026604d8099026645e2065c41f0355032606581ed000a429a060c1ed023102d609e8002813b0c1c643408b8e8e030a042c215021e3f52040c09310c621ac89587e90491018605084eb0005014e284821c809f014c05881b1035a0144040802d004201848cb91a90c1a05741c382370466013c0a88135018e004a030c021232e46a413f860d02ba10fc0a6805701c2085202bc0210835014e0298051235219ec1124053836605848af805102c200840c48183030e054c058806101e20e14045805680a30e1c028802d00fe0342028c0c100a2008401680d103c6075c05880e9002a00440e184b680a3008401680d10182078c0dd81750b3a46e404e86ad059202d40a0888500a203943279159043e014c4f081d3010a4abc3a740c1805a1b1c060405380a6087a012cd0f0192028200cc025003101fe03f801880df01bc00c404380860062113d435003108961218018843f090400c421da5f6006208dc11b003104860908018840f081c00c421b883a006210cd4490031084e11d80188187030c00c421184260062104c21f0031022e045801882ff05fc00c415382a6006201bc037003104ee09d8018827f04fc00c42058c420062101cebd003107de981801883eb4f7400c41f3a8f200620f8c97f003107ae735801883d3365400c41e1a84200620efd4710031056e0ad801883bb2a2400c41d7a73200620e0d44b003106fea0980188377505c00c41a586a200620d0c6cb0031065e2e3801882eb179400c41698bce00620b3c5f90031058e0ae929682c300b40ec40a58162006405283bf20a20ffc0b187030fbe1f840b0912b1086271407f8f1082c70efc1ff81671e2221042ef816282cf0064052905102cb082c07f416387c644ac0e481f282c31f7c89593b11ab1057e00c84f50042034407493fb25860054066927f02a1057637b809b0b0104263389197245a0c02053cd7d003101b60368019014e51740ae80a7803222ec0848019014e003411a8238814f006445d80a682bb345400c81e91a42176400b8c6b07de179c3658cd50142139439881b7025e12aca1441099a2a03761048d0e814f07bc687406d814e347c007806c814f2a2c00c406d81e600643a88d1525ea03d401d86cd02ba042405385c502be171c68780a1095601b4272821101ba524a0afd4390031057600c800d1a2a22ec1054109802e042408f4159803216842cc85f882af01dc97e40d1894a03420a7c65b049905260a4845d01a105268c284a4828f19dc01cd1a9004201dc01c40dd8042012c06e412b83da43a2091d1bb2109045606d8fb282231fe404a40ed82220c3c64a40e383da07ac7bf40dd80a20562063c287086a0bf205ec53102c902ee0b381628173005c5da40258cda1a74a07874b004902ce059849d121e02e2059c90f02d602cc06e81f921ed02e685481f5216d02d61cc943a805f087400281fb21450096310813f10390086012810b0172008405a80c706b600bc18489810141010607b806a805f02d4010802f1889009601080bb0172009401080b5008202f401080b51a9602d405c802106b60094184815e818f008405dc0411a2a02d605a80410162343c05c8b79001e34842f080e11a3e00941678cd4816b003c05c80b501c207c40588025018e02ea070d2610031031e1f180b1001e0094184878f02be354a05dc3e30612057c6a840b5877e009405c800f0032178c0e28309016a171c284817f01764cfc4208843135e19246b040bb972e2e54076888a816b00bc01280b9061202842e1811500d603dc0708a3316b231040bc80e28163517400c40ad8776097a010c0ad0a8a02e401281c5037a03dc010819d005e1b1c058812320a902b60128021033a176c2a28041005e0c2405a80ad0342051c06380250082055c09580250b1a02ea063c025038a02e4020810b037a06440639016828f0c240178041004a008405a80ad079a051c12f8041004a031c0ce85db281a0fa42b78cd0828f0c240178041004a008405a80ad079a097c1908309005e01040128021016a02b40ce85db021600940208bd302570fc42c6806a816b00640958f29117602d2095c0250ade02c40208d0e81770094020802f181a32a41e4810b1936328c8e4925923d902c6010802506120efc12f40ad9a3e070412f4021804a02e401080f7016202b40bc8b890216105c5ca8309017200bc2e280bb024e3b8a056c02f00824dfc184812b07be101442187e1015904ae05c8b6e815b02e472b8b94804302e40108b890ade0092010c021015902d600c802f014a1b1a056c025038a01041c4402180320094095802109ea082a010c3210032008405686ca80430c840858545004a02e40178147016a1b1c0938021038a3e7c0e581bd20dd051e1058024825700642a280a50e32) (q (ReplayFast.packedGroup 6 0x24402d8175008e03dc1be8eb0808f0054009859d0b2a01a409c809106821d2429c84390436016c0ba8089012a0e4479480470dee08f204ac01500d205a40ba80030142009408a409180d205a40de401f802a018c0ad821907b20034077856f011e007c4618230803f005400f408f802a08641ec80d90005022e2978446809f013c7af4083802a047203fc0150005007e00f8d0e80f303d40f4407582da081a02ec3bf00b901ce009806f892600f2036c3850019018e09c815b05cd01761e68d1e80a30e1411140478d820e44362403f86fa01ac1c1883d19aa170c3f380ad041e03d45b783dd03f900e6001838506fe2f3c0358bc307763bd201ac015070a000c0508035008e2f3a01ac007007200d40e28455210500e6041867f035d00d60898015006a01847bf40358142044c01a8007038a122c7bd863103a23d5401c90850cbe43647bc40399b0e22bc45991b52356071c0da8523085a3e149e29073011e15e411040358226005427c80e2800f001c2a281130d0601440e281c7111222d478c400782261a0c068800706fe4d1a003d073002a044c341805101a2071401c8291007e3df401a85330ffa48dc04b8095000e01747e881e7201500fe00a8633070a04e4089868300a207142a780631eb601b4299803f03a63d52036c65d0245018e01a8063022214ca01cc01520e6044c0e280ef00723d3421b8fd080bf044c1c2810b001e076482c813906fe154402d915f230e000202dd0bb0a9e416202bc48b014d01560d18d52809f0734069404b80961534122404b9f76153c7ec40478b86036c0398ee08073043c552402f82ee0032016c0e719da066c5c64025804a03fa015c1ff04020fe48764025801a06741164021980a04c2009c03d002613e200bc1970a85005601e8013802a004c0b5801700962ecc221810b22b1005e00b8013005600940b58091018200840a8801523720b2403f821500334fac13f4017802a004c0b5801913ae19141c38046802b00e4027801700b605ac00980190d2e19b409d8025002a0304010802f028a02cc134810d005a01e4164800d0132049c02f86d10bbe26fc626800b183d013e009811f0072016c027816b002600e402d800f01f619b401280c1004200bc08686d0809f004c0b58019004a03040108273059100e60158012804b004c0b5802102ba496c8b383fb027e009493b86c7298604cc04f839d00b64f6ca2b402582d6004c0ae925b22ce0fec010809b02de2164325805b232e031a00ac1a500da2de42ef84e5014212ac00986cd02d6005468a812f09b621bc0128d210ea60fc4a1485490b86202a012c10b01b9005605081a500da0054009802b0162343c2dd816b004a12ac5bc85df0d9a139402d80e1001e022c68f8d210ea20fc4061872b03de1e04a14800d11d607ec016880b0a323e32015c0c102d6051a00ac16b002a00ac058879c805705ac0098015005600e48dc81a50182008403781510356362413f8bce8073275c3228046805703040b58021005a05449ed80e5070e006200ac1a500da2de42ef84e5014212ac00986cd02d6345409784db10ea1fd46e08cd48027069400a802b002600e402780e5001a05ac03f80550162082c68a405582d600840f18bb325de045c04840158056004c01c804f01ca00340b591b9002a0694060802100fe0154058800f03c62ecc97780910da2017c3c78c4c80ab01fc8dc805503c64bbc051405582160592028c05103f604aa028cf7d03f23e0200ac02b009e004c01c80e5001a05ac8dc80c1004201d40258055002a014436886c302bd01460d28c2916b20efc2ef8067183d00560258051002a0394006816b2372015c356815e80ab0304027807500aa00840b5802b002600e4072800d2372012c02881a50142005c036809d01720f8476d858f174a01ac04d8170813b464c13f407581820084027816b237211048e5819705921b4403a81f116b101d6010816b009e46e406091cb05921b44220802b002600e4072800d034a30a4050816b014901460b580110182472c8dc90bb21963f3484087ff21a1013e00980390056016a01cc0c102d600e2009c0130cfa05ac8cb860d00560144027805b087e12d422181eb0096032a02dc16b04a5013e0b58013232e00ac33e860d009e10fc129404f82d6465c02881eb009e034425a805b0885013e0cb816902d605140ff817322f6005422183428027008403a8013028a02aa009c02b00ea0b44009860d02d6013c02380d080b7381c0d5404f81820084306816b00b600ac0b580c9016210fa009c60d018205ac0108051005a016c0a8804f0302004c22180c880eb00ac03a80c1004205ac028805b06fe013a03ac15d005603040b5802100ea051407491b904fe0b243688ba480eb0084180800d0c1a01d433d81a518d60034050816b03de082c6438c8b040a08440bf8c970e4232541f2806b0f1e163a03ac021060200ac0b5820b0c0a322a015c02b0ce619bc338816b004201d40a28301005a003405581ef0416321c0f58c8a80eb00ac338860d02d600bc21f84b503a900ae03a8021018205ac34e8645005605449b7802e805705ac03a869d0c86008406085ab0c8e19140158251265605140b5816301820084016818d013a51a4051409da51e02ac04e407584fa033c0e280c1004205449b7869702d600bc023c43f096a) (ReplayFast.packedGroup 6 0x10600182b7121a395c0358075034500ae00680030122003c005802b045a028402e8041082e0222015c003012206c4015407f877e16b2032c0650f1e028a03dc07b2812024a01fc00f037900e601f807e802b005401c4045808a01fa058c7e700fd015e02b807e815b041c03f40ab802a079a053c01504a90136026807e811b023403f4093812601fa052c22f00fd028e00a80ec8003000400a8420813f00546fe409d9b9e01fa04dc61500fd0266092807e812f00548bf405980b201fa04ac0152219024600a8138811f0af403f408b904601fa044c31900fd006e00a801a810b3bcc03f40819dc201fa03ed1b700fd01ee3dc807e80f30004a4d4073802a4cca037c10300fd01b606d807e80d304dc03f4067825201fa030c01501d5017e00a833080a30c3c03f404b80fe03e4106833b00fe03e407e842b062e035c1174041802a01fc05085c301b62de40308051009634841f883190846010402e404b802a01fc25585df001e04e466a8e1f01aa1fc401b8ef2807700ec88340438002022a015c015000207fc4698b770056010c1bf81bb032900ce080807e806335d403f40218002059a005c0030016012c0188d21002a01fc001810b001e493401d8021027201f400680670ade0792010c003007a003c079924d00764bd4850802119b20e1c8ec403180fe0004025800b077e00cc0e2803100f6028477087e110863cb402f88d3112233dc033c015220e4cdc7e6405f802a37f40324031802a071402380630006428402f8dfd026200c46a4862b0b8a34741be8cb880bf017c03f403380fe002c023800d00fa4284001803300fe01f402fc1e901ea1f9c050404b8016017c025807f00c6000c0098d1f00ce02841588c6a80cf01fc001804d0d3617740f480f5014201fc2e28601236d017e005805f008e000c03380a100fe0ac4176807918d5019e03180031a3d017e03f83e51e0a0282023c01500c1002e005804700062de4025c04b0fc20a12025c07f0006018c02e87b90141002e03f80150016018c001804b001e017c05080db1f9a006c12e404b80fe358469081a9172d002e0318003001a002c0258d611a422e5c1e685df00ce33da005c00d00c6000c0238b7912d62e542ee800b16dd011e03f8063000601741f8804680970054001800f027206f40254065831601fa018c00100fe01941ee83e1226200c464c40659e0a01fa031c0010405015e12b8cfe8097151402540458d8e0212002c1a70009010e08981d8804b1bcc05e4003800200541c28379000601140ed81dd03be0fd48cf8159041247647038b51023603ac01281430085011600081bb0089012e0169058808b0e141bc8191000606f400680cd0002080c00a80450142000c1738383070a3a3488681bd001a039c03f80b501b63e8a022c01500964aec00182e707060e14746910d06f206440de800d1776039c02281771f51012e00a800305ce00f4009849307060e14746910d037a096c02580b511c20112001c015070a0de402b81910006009447080ef008701147d54025870a0de40174003870a0de40068177000200541c2800307ea3a241bc8057032201fc0838faa8007005405a8015023a0e141bc8057032200341c1800320ea111403f80a101b63d240e68fa0800700541c2837900ae064400683830142000c06d8065221a0094031804280cb3e8c0e48fa080c7004c1c2837900ae064400684930199015e00080130342015c92082270e92122c0f04057800214240d0819706f2004c1c281211d8e014c3a4805680b7005405a4045802a011400140278376000600a806900b60b9c07b80c500c61bf40b48001170e2d8c6f78b6a8003005402d8069000201b417380f70b2a06e435680630dfa2b8c01383f11bce02043f68827196a0b5c66f405b802a000c009801500d20004036838502d20e0c1bc81bd00b601940c980e702ee405a032c16900020e1403481bd00da0644066405b802a05a4000838500d206f41bc803d00da016c0508065019a022408a406582d200041c28069037a16542ce84990926025c29c405b82d20004073806c804f01a40ba8d5900fe0004036816902ea17345cb80a1033a35bc22887f50ade151c6a98661004d000600a805b000201a409c816902ea17345cb8b79077e2dbc398806480b7028400a8169000205d45cb8753045a03dc035806916f2000c09c85cd01b63b8402d87e51712219c1258f2880b71404248400180b600040ba817a80b7005400183f11bce1fb43f0805b01ee01ac47e80a080b70174023c3190141009600a800d00c205f2000c06902d206f4023805b00e6004c00685950b3a00f42458539030a0054023801300b601bc039803d09161454034813902d205d438c87490002053c012824d1eb24134975922e80df016c02380690b2a16749f7848d0e9a14e202dc169011e016c023800d00d2004c524806f23f646148c3809080b7023c023800d00d205a4524805b06c60332047c047001a01a4047405b80d2016a048c6910e9d023e0b48191037a01be03480cd00b701bc9674047802a0034034813902d20244023809500b603dc04c81f7038206440668909060e2e2404780ef033a3eca04cc01500d204e404880978e920d0202dc015012201a409c805b008e00340ba856f00a9025600a809100d204e400a80611249011e00a80690272))) (q (ReplayFast.packedGroup 5 0x4ec0f980470a8a002433180af01ea006400f80870932028401780570caa408c20186ad00f5006e00281e9007d0046001804d002600dc00d8005000601341fd813b002600dc00083890142008c0088025012a029c05580d0804b01b4118402381ee000c026800507f61d6c0008545007e4764703803b00c23a4c0224005802600dc0018005070e0134098801b806a4262002c0250009001e32e865f206d001600380030036017c0e080a10612011c0028cf518be01b4037808e800b004c01b800b000e00141be806b003609dc1848001070e00342b7874f0e561d6c3bc80030a8a067c810821716f201c468781db01e600246f0804f08ea2074354804301a1006e0008005070e00342b7837d0006006c0358023005200ac0138d0e8057002c0038003013607040508013006e028c20085c1025900a662f805119a9008e05080010a8a152c01680f30cc60f1436680f50115006e0028387001a011c0008039014100160038003009a04c4002800d0046198c007801a8047000c0038131000a0e240068059009a1d6c041809701e60ff46f080290d560d6200dc66300b63fa2002c003009a004c01b803d0002071408980351f0243c483180050a9e439424590e8800f004c01b800300021514011804d0262001c0158113006a418c2a7855121d243cc05b918700360262015c0070006008c098804d002600340158083007a00cc24981051fd2072c7a840338006013400087490175001e003803f00571d244434007803a000c0118131009a004c01b8001000e43a42a6874921e5008e1c38023004b027c01f402380c649340118013006e00042a2808300b600ac01e8749070e0df410981f504b600340cb83a7091619dc007849b1fe23fbc7f58fe700f219a492580251fc500ae00085450d4e1d2412d40238e92081200ec0010a8a037c22f8204802300042a2860d230a01dc008801d004e063c0d54017801a003e073800180c6000c048800f000200ac00580470142005c019805d00da170c04080b100f61f9402687cf00d23bac046869b010a17746b0876306fa008c035403381ea00cc11692e31dd6066403685c301021f943f187e110ce1f7442180a500fe109c03381cf02da05e40298054802f000400580030122003c03280a101021f84421807f1dd500060018091001e347c69085dd0142000463581b7013a005c43740018016011c001809100560b4400040178fc201f2000c0031a3e02842e084ab001e34842ee8751141e02b402e8041015201ec3ef87e50d5e1acc3b188e710da20e443384ff014a109c66a83eb0046000403586d3002e015428182ff05f6207c0258313011d) (q (ReplayFast.packedGroup 3 0x65c02a80010ade0032003c0a100060e1c0268014800b00042a28013006e001409d8ef7000e194c007835f0042065c004915f0291003e0028013006e04ec0038653001206ac00e80d08013001400380a103e6000c00085450226055c13880490012013404a80730049001e0038009070e02841848014801300140f982f7000200342b78027180a003c00d80311711001e013800100220e1c1be85450322002400e803f23b2381c030802f000a07cc009803703d2407c811902b1f564fac0038228801300441c3837d0322002400b802f202d0026002813f0e92004c01b800b007a00040088387001a15bc001837d0322) (ReplayFast.packedGroup 0 0x21000e002c0998003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37483 : (runProg 6 (evenMask 217) (s37483,get4 s37483 0) p37483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h44 h56 h80 h91 h92 h102 h103 h108 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R (R Z7077 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z773 u80 80),(R (R (R Z4499 u56 56) u91 91) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1615,Z5421,Z1615,Z1615⟩,⟨(R u49 Z2492 49),Z6158,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3718,(R (R (R Z7410 u16 16) u80 80) u128 128),(R u65 Z129 65)⟩,⟨Z1042,Z4730,Z1042,Z1042⟩,⟨Z1834,(R Z5558 u102 102),Z1834,Z1834⟩,⟨Z2626,Z6350,Z2626,Z2626⟩⟩,⟨⟨(R u39 Z309 39),(R Z3986 u20 20),Z7754,(R u39 Z309 39)⟩,⟨Z1197,(R Z4954 u91 91),Z1197,Z1197⟩,⟨(R u45 Z2084 45),(R Z5719 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2956,Z6590,Z2956,Z2956⟩⟩,⟨⟨Z488,(R Z4260 u20 20),Z488,Z488⟩,⟨(R u92 Z1456 92),(R (R Z5273 u56 56) u120 120),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R (R u44 Z2266 44) u60 60),Z5978,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3237,Z6823,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,(R (R Z7189 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z907 u20 20),Z4563,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5455 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z6204,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z175,Z3764,(R (R (R Z7433 u16 16) u80 80) u128 128),Z175⟩,⟨Z1111,(R Z4788 u20 20),Z1111,Z1111⟩,⟨(R Z1866 u108 108),(R Z5599 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2682 49),Z6418,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4034 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1233,(R Z5003 u102 102),Z1233,Z1233⟩,⟨Z2146,(R (R Z5749 u56 56) u120 120),Z2146,Z2146⟩,⟨(R u124 Z2988 124),Z6654,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z524,(R Z4306 u20 20),Z524,Z524⟩,⟨(R u93 Z1488 93),(R Z5321 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z6020,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3324,Z6884,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,Z7253,(R u1 Z44 1)⟩,⟨(R Z957 u20 20),(R Z4618 u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1760 u102 102),(R (R Z5490 u56 56) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2549 113),Z6262,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z192,Z3830,(R (R Z7465 u16 16) u80 80),Z192⟩,⟨Z1139,Z4825,Z1139,Z1139⟩,⟨Z1947,Z5637,Z1947,Z1947⟩,⟨(R (R Z2781 u102 102) u120 120),Z6470,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z383,Z4094,Z383,Z383⟩,⟨(R u93 Z1299 93),Z5046,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2187,(R (R (R Z5807 u56 56) u102 102) u120 120),Z2187,Z2187⟩,⟨Z3037,Z6696,Z3037,Z3037⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4354 u56 56) u120 120),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1504 29),(R Z5351 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z6066,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3366,(R (R Z6936 u16 16) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,Z7334,(R u1 Z91 1)⟩,⟨Z1021,Z4686,Z1021,Z1021⟩,⟨Z1818,(R Z5531 u91 91),Z1818,Z1818⟩,⟨(R u49 Z2586 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3877,(R Z7577 u128 128),(R u14 Z267 14)⟩,⟨Z1160,(R (R Z4885 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u39 Z2001 39),(R (R (R (R Z5676 u56 56) u91 91) u102 102) u120 120),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6554,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4206 u91 91),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u92 Z1348 92),(R (R Z5231 u56 56) u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2237 u108 108),(R (R Z5871 u56 56) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3158,Z6774,Z3158,Z3158⟩⟩,⟨⟨(R u14 Z689 14),(R (R Z4408 u56 56) u120 120),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u29 Z1555 29),(R (R Z5383 u20 20) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z6114,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3452,Z7027,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3506,Z7108,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4519 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u28 28),Z5429,(R (R Z1629 u16 16) u28 28),(R (R Z1629 u16 16) u28 28)⟩,⟨(R u49 Z2499 49),Z6170,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z146,Z3730,(R (R Z7415 u16 16) u80 80),Z146⟩,⟨(R u93 Z1076 93),Z4737,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1838 44),Z5571,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6368,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z328,Z3994,Z7782,Z328⟩,⟨Z1201,(R (R Z4962 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u109 Z2110 109),(R Z5724 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2970 u60 60),(R Z6599 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z501,(R Z4275 u20 20),Z501,Z501⟩,⟨(R u92 (R Z1460 u91 91) 92),(R (R Z5294 u56 56) u120 120),(R u92 (R Z1460 u91 91) 92),(R u92 (R Z1460 u91 91) 92)⟩,⟨(R u45 Z2299 45),Z5990,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3261 u128 128),Z6842,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R (R Z7194 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z923,Z4587,Z923,Z923⟩,⟨Z1723,(R (R Z5460 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2520 113),Z6216,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z179,Z3773,(R (R Z7448 u16 16) u80 80),Z179⟩,⟨Z1117,(R (R (R Z4795 u20 20) u56 56) u120 120),Z1117,Z1117⟩,⟨(R Z1870 u108 108),Z5607,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2719 113),Z6432,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z359,Z4043,Z359,Z359⟩,⟨Z1241,Z5014,Z1241,Z1241⟩,⟨Z2156,Z5772,Z2156,Z2156⟩,⟨Z2997,Z6662,Z2997,Z2997⟩⟩,⟨⟨Z536,Z4318,Z536,Z536⟩,⟨(R u93 Z1492 93),(R Z5327 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),Z6034,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,Z6901,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R (R Z7294 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z969,Z4652,Z969,Z969⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6280,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3847,(R (R Z7477 u16 16) u80 80),(R Z218 u13 13)⟩,⟨Z1144,(R (R Z4834 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u39 Z1980 39),(R (R Z5648 u56 56) u120 120),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R Z2785 u102 102),Z6478,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z391,(R (R Z4106 u56 56) u120 120),Z391,Z391⟩,⟨Z1316,(R (R Z5053 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u44 Z2192 44),(R Z5816 u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6713,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u44 Z569 44),Z4364,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5366 u20 20),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2358 109),Z6080,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3384,(R (R Z6942 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3677,Z7372,(R u1 Z101 1)⟩,⟨Z1025,Z4692,Z1025,Z1025⟩,⟨Z1822,Z5537,Z1822,Z1822⟩,⟨(R u49 Z2590 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3881,Z7654,(R Z294 u78 78)⟩,⟨Z1167,(R (R Z4900 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u39 Z2032 39),(R Z5692 u91 91),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2901 49),Z6562,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4231,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,(R Z5248 u91 91),Z1374,Z1374⟩,⟨Z2241,Z5915,Z2241,Z2241⟩,⟨Z3182,(R (R Z6784 u16 16) u80 80),Z3182,Z3182⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4442,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1565 29),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),Z6124,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3458,Z7056,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,Z7133,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4538 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1637 92),Z5436,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u113 Z2508 113),Z6182,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z163,Z3738,(R (R Z7421 u16 16) u80 80),Z163⟩,⟨Z1095,(R (R Z4747 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1850,(R (R Z5577 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u124 Z2662 124),Z6390,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z334,(R Z4002 u91 91),(R Z7807 u128 128),Z334⟩,⟨Z1215,(R (R Z4975 u56 56) u120 120),Z1215,Z1215⟩,⟨(R u109 Z2122 109),Z5736,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2976 124),Z6610,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4286 u20 20),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1472 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2307 45),Z5998,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3274,Z6850,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,(R (R Z7199 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z930,(R Z4599 u102 102),Z930,Z930⟩,⟨Z1734,(R (R Z5469 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2525 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z184,Z3795,(R (R (R Z7452 u16 16) u80 80) u128 128),Z184⟩,⟨Z1125,(R Z4804 u102 102),Z1125,Z1125⟩,⟨Z1931,Z5615,Z1931,Z1931⟩,⟨Z2744,Z6440,Z2744,Z2744⟩⟩,⟨⟨Z366,(R Z4058 u20 20),Z366,Z366⟩,⟨(R Z1251 u120 120),(R (R (R Z5025 u56 56) u102 102) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2172,(R (R Z5785 u56 56) u120 120),Z2172,Z2172⟩,⟨Z3018,(R Z6671 u128 128),Z3018,Z3018⟩⟩,⟨⟨Z545,Z4331,Z545,Z545⟩,⟨(R u93 Z1496 93),(R Z5333 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,(R (R Z6042 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3339,Z6909,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R (R Z7299 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z985,(R (R Z4660 u56 56) u120 120),Z985,Z985⟩,⟨Z1789,Z5508,Z1789,Z1789⟩,⟨(R u113 Z2557 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3855,(R (R (R Z7482 u16 16) u80 80) u128 128),Z247⟩,⟨Z1148,(R Z4850 u102 102),Z1148,Z1148⟩,⟨(R u39 Z1987 39),(R Z5656 u91 91),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2802,Z6534,Z2802,Z2802⟩⟩,⟨⟨(R Z400 u80 80),Z4115,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1331 u28 28),(R Z5198 u20 20),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u44 Z2199 44),(R (R Z5848 u56 56) u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6736,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z593,Z4382,Z593,Z593⟩,⟨(R u93 Z1528 93),(R Z5371 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6088,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3399,Z6973,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R (R Z7398 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u92 Z1029 92),Z4702,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u44 Z1826 44),(R Z5542 u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2604 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3885,Z7675,(R (R Z298 u78 78) u102 102)⟩,⟨Z1180,Z4932,Z1180,Z1180⟩,⟨Z2045,(R (R (R Z5698 u56 56) u91 91) u120 120),Z2045,Z2045⟩,⟨(R u113 Z2921 113),Z6570,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4240 u56 56) u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1381 u28 28),(R Z5257 u91 91),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u44 Z2247 44),Z5954,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3206 u128 128),(R (R Z6789 u16 16) u80 80),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4455 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1569 29),(R Z5410 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u44 Z2452 44),Z6136,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3464,Z7066,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,Z7176,(R u65 Z23 65)⟩,⟨Z900,Z4551,Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5442,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z6196,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3758,(R (R Z7428 u16 16) u80 80),(R Z167 u20 20)⟩,⟨Z1105,(R Z4775 u102 102),Z1105,Z1105⟩,⟨Z1857,Z5586,Z1857,Z1857⟩,⟨Z2670,Z6410,Z2670,Z2670⟩⟩,⟨⟨(R Z348 u103 103),(R Z4016 u102 102),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1228,(R (R Z4987 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u44 Z2139 44),Z5742,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z2984 124),Z6618,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z512,(R Z4294 u20 20),Z512,Z512⟩,⟨(R u93 Z1484 93),Z5312,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6012,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,Z6858,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,Z7233,(R u1 Z40 1)⟩,⟨Z934,(R (R (R Z4607 u56 56) u102 102) u120 120),Z934,Z934⟩,⟨Z1752,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1752,Z1752⟩,⟨(R u49 Z2529 49),Z6246,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z188,Z3811,(R (R Z7459 u16 16) u80 80),Z188⟩,⟨Z1133,(R Z4817 u102 102),Z1133,Z1133⟩,⟨Z1940,(R Z5624 u102 102),Z1940,Z1940⟩,⟨Z2754,Z6456,Z2754,Z2754⟩⟩,⟨⟨(R Z377 u16 16),Z4070,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1261 29),(R (R Z5038 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2183 u108 108),(R (R (R Z5798 u56 56) u102 102) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3028 124),Z6680,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4342,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1500,(R Z5342 u20 20),Z1500,Z1500⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6054,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3353,Z6927,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,Z3642,(R (R (R Z7306 u16 16) u80 80) u128 128),Z87⟩,⟨(R u92 Z1017 92),Z4671,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z1813 u103 103),(R Z5525 u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2576 49),(R (R Z6303 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3873,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u14 Z261 14)⟩,⟨Z1153,(R (R Z4864 u56 56) u120 120),Z1153,Z1153⟩,⟨(R u39 Z1996 39),(R Z5666 u91 91),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2831,Z6546,Z2831,Z2831⟩⟩,⟨⟨(R Z405 u80 80),Z4194,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u92 Z1336 92),(R (R Z5218 u56 56) u120 120),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2215,(R (R Z5859 u56 56) u120 120),Z2215,Z2215⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6764 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4394,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1535 93),(R Z5376 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),Z6102,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3427,Z7007,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3697,(R (R Z7405 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u92 Z1033 92),(R (R Z4716 u56 56) u120 120),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1830,(R Z5553 u102 102),Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z304 39),Z3974,Z7737,(R u39 Z304 39)⟩,⟨Z1190,(R Z4942 u20 20),Z1190,Z1190⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z5708 u102 102),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2934 113),Z6582,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z472 14),Z4252,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R Z5264 u56 56) u120 120),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u44 Z2255 44),Z5964,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3211,Z6806,Z3211,Z3211⟩⟩,⟨⟨Z767,(R (R Z4478 u91 91) u102 102),Z767,Z767⟩,⟨(R u93 Z1593 93),(R Z5417 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6150,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3489,(R (R Z7072 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3500,(R (R Z7078 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z774 u80 80),(R Z4506 u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1621,(R Z5422 u102 102),Z1621,Z1621⟩,⟨(R u49 Z2493 49),Z6160,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3719,(R (R Z7411 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),Z4731,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1835 44),Z5566,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2628,Z6354,Z2628,Z2628⟩⟩,⟨⟨(R u39 Z310 39),Z3990,Z7757,(R u39 Z310 39)⟩,⟨Z1198,(R Z4957 u102 102),Z1198,Z1198⟩,⟨(R u45 Z2089 45),(R Z5720 u102 102),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2964,Z6592,Z2964,Z2964⟩⟩,⟨⟨Z489,(R Z4262 u20 20),Z489,Z489⟩,⟨(R u124 (R u92 Z1457 92) 124),(R Z5280 u102 102),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R (R u44 Z2267 44) u60 60),Z5980,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R Z3258 u128 128),Z6824,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,(R (R Z7190 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z920,Z4567,Z920,Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5457,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6210,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z176,Z3765,(R (R Z7444 u16 16) u80 80),Z176⟩,⟨Z1113,(R Z4789 u20 20),Z1113,Z1113⟩,⟨Z1867,Z5601,Z1867,Z1867⟩,⟨(R u113 Z2708 113),Z6426,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,(R (R Z4035 u56 56) u120 120),Z353,Z353⟩,⟨Z1235,Z5007,Z1235,Z1235⟩,⟨(R u44 Z2150 44),Z5752,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2989,Z6656,Z2989,Z2989⟩⟩,⟨⟨Z525,(R Z4310 u20 20),Z525,Z525⟩,⟨(R u93 Z1489 93),(R Z5322 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z6022,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3325,Z6885,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,Z7259,(R u1 Z45 1)⟩,⟨(R Z959 u20 20),(R Z4619 u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1761 u102 102),Z5493,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2550 113),Z6270,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z193,Z3841,(R (R Z7466 u16 16) u80 80),Z193⟩,⟨Z1140,Z4827,Z1140,Z1140⟩,⟨Z1948,(R (R Z5639 u56 56) u120 120),Z1948,Z1948⟩,⟨(R Z2782 u120 120),Z6472,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z385,Z4095,Z385,Z385⟩,⟨(R Z1304 u91 91),(R (R Z5047 u56 56) u120 120),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2188 u108 108),(R Z5809 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3042,(R Z6708 u128 128),Z3042,Z3042⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4355 u56 56) u120 120),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1505 29),(R (R (R (R Z5359 u20 20) u56 56) u91 91) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6068,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3373,(R (R Z6938 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,Z7337,(R u1 Z92 1)⟩,⟨Z1022,Z4687,Z1022,Z1022⟩,⟨Z1819,(R Z5533 u102 102),Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R (R Z6315 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z270,Z3878,(R Z7611 u128 128),Z270⟩,⟨Z1161,(R (R Z4890 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u39 Z2002 39),(R (R Z5679 u91 91) u102 102),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6556,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4215,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1349 92),Z5241,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2238 u108 108),Z5883,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3169,(R (R Z6779 u16 16) u80 80),Z3169,Z3169⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4418,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5384 u20 20) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z6118,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3454,Z7037,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3525,Z7109,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4527,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1630 u16 16),(R Z5431 u91 91),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2505 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z148,Z3733,(R (R Z7417 u16 16) u80 80),Z148⟩,⟨(R u93 Z1077 93),Z4738,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,(R (R Z5573 u56 56) u120 120),Z1845,Z1845⟩,⟨(R (R Z2652 u20 20) u60 60),Z6378,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z329,Z3995,Z7785,Z329⟩,⟨Z1203,Z4965,Z1203,Z1203⟩,⟨(R u109 Z2115 109),Z5732,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2972 u60 60),(R Z6600 u128 128),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z505,(R Z4276 u20 20),Z505,Z505⟩,⟨(R u29 Z1468 29),Z5298,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2300 45),Z5992,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3263,Z6843,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R (R Z7196 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z926,(R Z4594 u102 102),Z926,Z926⟩,⟨Z1729,Z5462,Z1729,Z1729⟩,⟨(R u113 Z2521 113),Z6218,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z180,Z3774,(R (R Z7449 u16 16) u80 80),Z180⟩,⟨Z1119,Z4799,Z1119,Z1119⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5608 u102 102),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2720 113),Z6434,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z360,Z4046,Z360,Z360⟩,⟨Z1244,(R (R Z5017 u56 56) u120 120),Z1244,Z1244⟩,⟨Z2161,(R (R Z5775 u56 56) u120 120),Z2161,Z2161⟩,⟨Z2999,Z6664,Z2999,Z2999⟩⟩,⟨⟨Z539,(R Z4322 u91 91),Z539,Z539⟩,⟨(R u93 Z1493 93),(R Z5329 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z6035,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3333,(R (R Z6902 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R (R Z7295 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z972,Z4654,Z972,Z972⟩,⟨(R u39 Z1770 39),(R (R Z5499 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2554 113),Z6282,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3848,(R (R (R Z7478 u16 16) u80 80) u128 128),(R u65 Z221 65)⟩,⟨Z1145,Z4837,Z1145,Z1145⟩,⟨(R u39 Z1982 39),(R (R Z5649 u56 56) u120 120),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6482,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z392,(R (R Z4107 u56 56) u120 120),Z392,Z392⟩,⟨Z1327,Z5056,Z1327,Z1327⟩,⟨(R u44 Z2196 44),(R (R Z5839 u56 56) u120 120),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R (R Z6716 u16 16) u80 80),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u44 Z574 44),Z4366,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1509 29),(R Z5367 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),Z6082,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3392,(R (R Z6944 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3679,(R Z7376 u128 128),(R u1 Z102 1)⟩,⟨(R u92 Z1026 92),(R (R Z4694 u56 56) u120 120),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u44 Z1823 44),(R (R Z5538 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2591 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3882,Z7658,(R (R Z295 u78 78) u102 102)⟩,⟨Z1170,Z4903,Z1170,Z1170⟩,⟨(R u39 Z2034 39),(R Z5693 u91 91),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u49 Z2902 49),Z6564,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z455,(R (R Z4237 u56 56) u120 120),Z455,Z455⟩,⟨Z1376,(R Z5252 u91 91),Z1376,Z1376⟩,⟨(R u44 Z2243 44),Z5923,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3183,(R (R Z6785 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4447,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1566 29),(R Z5403 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z6130,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3460,Z7058,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3533,Z7143,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4539 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1643 92),Z5437,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u113 Z2509 113),Z6184,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3739,(R (R Z7424 u16 16) u80 80),(R Z164 u20 20)⟩,⟨Z1096,(R Z4768 u20 20),Z1096,Z1096⟩,⟨Z1851,Z5580,Z1851,Z1851⟩,⟨(R u124 Z2663 124),Z6394,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z340,Z4007,(R Z7816 u128 128),Z340⟩,⟨(R (R Z1223 u20 20) u56 56),Z4977,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2133,Z5737,Z2133,Z2133⟩,⟨Z2978,Z6612,Z2978,Z2978⟩⟩,⟨⟨Z509,(R Z4288 u20 20),Z509,Z509⟩,⟨(R u29 Z1474 29),Z5306,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6006,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3280,Z6851,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R (R Z7200 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z931,(R Z4600 u102 102),Z931,Z931⟩,⟨Z1735,(R Z5474 u102 102),Z1735,Z1735⟩,⟨(R u49 Z2526 49),(R (R Z6235 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z185,Z3797,(R (R Z7453 u16 16) u80 80),Z185⟩,⟨Z1127,(R (R Z4809 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1934,(R Z5618 u102 102),Z1934,Z1934⟩,⟨Z2751,Z6442,Z2751,Z2751⟩⟩,⟨⟨Z369,Z4062,Z369,Z369⟩,⟨(R Z1252 u120 120),(R Z5027 u102 102),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2179,Z5788,Z2179,Z2179⟩,⟨(R Z3020 u60 60),Z6674,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z547,Z4332,Z547,Z547⟩,⟨(R u93 Z1497 93),(R Z5334 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z6046,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3341,(R (R Z6917 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R (R Z7301 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z986 u91 91),Z4666,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1799,(R (R Z5517 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2558 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3861,(R (R Z7484 u16 16) u80 80),(R u14 Z255 14)⟩,⟨Z1149,(R (R Z4855 u56 56) u120 120),Z1149,Z1149⟩,⟨(R u39 Z1989 39),(R Z5658 u91 91),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u39 Z2804 39),Z6536,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z401 u80 80),Z4117,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1332,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1332,Z1332⟩,⟨Z2204,(R (R Z5849 u56 56) u120 120),Z2204,Z2204⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6749 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u92 Z594 92),Z4384,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u93 Z1530 93),(R Z5372 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),Z6090,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3401,Z6976,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R (R Z7399 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u92 Z1030 92),Z4704,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u44 Z1827 44),(R (R Z5547 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2605 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3886,Z7676,(R (R Z299 u78 78) u102 102)⟩,⟨Z1181,(R (R Z4933 u56 56) u120 120),Z1181,Z1181⟩,⟨(R Z2056 u56 56),(R Z5701 u91 91),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u113 Z2927 113),Z6572,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z466 14),Z4247,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1383 u28 28),Z5258,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u44 Z2249 44),Z5956,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3207 u128 128),(R (R Z6790 u16 16) u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4462,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),(R Z5411 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2459 u16 16),Z6138,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3465,(R (R Z7068 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,Z7180,(R u65 Z24 65)⟩,⟨Z901,(R Z4553 u102 102),Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5447 u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6198,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z172,Z3759,(R (R Z7429 u16 16) u80 80),Z172⟩,⟨Z1106,(R (R Z4780 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1860,(R Z5587 u91 91),Z1860,Z1860⟩,⟨(R u124 Z2674 124),Z6412,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z349 u103 103),Z4023,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1229,(R Z4997 u91 91),Z1229,Z1229⟩,⟨(R u44 Z2140 44),(R (R Z5743 u56 56) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 Z2985 124),Z6620,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z518,(R (R (R Z4298 u20 20) u56 56) u120 120),Z518,Z518⟩,⟨(R u93 Z1485 93),(R Z5313 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6014,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,(R Z6862 u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,Z7234,(R u1 Z41 1)⟩,⟨Z936,(R (R (R Z4608 u56 56) u102 102) u120 120),Z936,Z936⟩,⟨Z1753,(R Z5479 u102 102),Z1753,Z1753⟩,⟨(R u49 Z2530 49),Z6254,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z189,Z3813,(R (R (R Z7460 u16 16) u80 80) u128 128),Z189⟩,⟨Z1134,Z4820,Z1134,Z1134⟩,⟨Z1943,Z5632,Z1943,Z1943⟩,⟨(R Z2757 u56 56),Z6458,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4074 u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1266 29),Z5041,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2184 u108 108),(R Z5801 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3030 124),Z6690,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z560,Z4343,Z560,Z560⟩,⟨(R u29 Z1501 29),(R (R Z5343 u20 20) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z6056,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3355,Z6930,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z7315,Z88⟩,⟨Z1018,(R (R Z4678 u56 56) u120 120),Z1018,Z1018⟩,⟨(R Z1814 u103 103),(R Z5526 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2577 49),(R (R Z6304 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3874,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u14 Z262 14)⟩,⟨Z1154,(R Z4869 u102 102),Z1154,Z1154⟩,⟨(R u39 Z1998 39),(R (R (R Z5668 u56 56) u91 91) u120 120),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6548,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z4196,Z406,Z406⟩,⟨(R u92 Z1345 92),Z5224,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2233,Z5862,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6767,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4405 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1552 u78 78),(R (R (R Z5378 u20 20) u56 56) u120 120),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2395 45),Z6106,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3433,Z7011,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,(R (R Z7406 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1034,(R (R Z4718 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1831,(R Z5554 u102 102),Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z306,Z3975,Z7739,Z306⟩,⟨Z1193,(R (R Z4943 u20 20) u102 102),Z1193,Z1193⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z5711,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨Z2942,Z6584,Z2942,Z2942⟩⟩,⟨⟨Z475,(R Z4254 u20 20),Z475,Z475⟩,⟨(R u92 Z1453 92),(R Z5268 u102 102),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u44 Z2257 44),(R (R Z5970 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3216,Z6819,Z3216,Z3216⟩⟩,⟨⟨Z768,(R (R Z4479 u91 91) u102 102),Z768,Z768⟩,⟨(R u93 Z1594 93),Z5418,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6152,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3491,(R (R Z7073 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R (R Z7080 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z776,(R Z4507 u91 91),Z776,Z776⟩,⟨(R (R Z1627 u16 16) u28 28),Z5426,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2497 49),Z6162,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z139,Z3726,(R (R Z7413 u16 16) u80 80),Z139⟩,⟨Z1065,(R Z4735 u20 20),Z1065,Z1065⟩,⟨(R u44 Z1836 44),Z5567,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6362,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u39 Z320 39),Z3991,Z7770,(R u39 Z320 39)⟩,⟨Z1199,Z4959,Z1199,Z1199⟩,⟨(R u45 Z2090 45),(R (R (R Z5721 u56 56) u102 102) u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2965,Z6594,Z2965,Z2965⟩⟩,⟨⟨Z499,(R (R Z4265 u20 20) u91 91),Z499,Z499⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R (R u44 Z2268 44) u60 60),Z5982,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R Z3259 u128 128),Z6826,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,(R (R Z7192 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z921,(R (R Z4575 u56 56) u120 120),Z921,Z921⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5458,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z6212,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z177,Z3767,(R (R Z7445 u16 16) u80 80),Z177⟩,⟨Z1114,(R (R Z4790 u20 20) u102 102),Z1114,Z1114⟩,⟨(R Z1868 u108 108),Z5603,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2713 113),Z6428,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z354,(R (R Z4036 u56 56) u120 120),Z354,Z354⟩,⟨Z1238,(R (R Z5008 u56 56) u120 120),Z1238,Z1238⟩,⟨(R u44 Z2151 44),(R (R (R Z5757 u56 56) u102 102) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2990,Z6658,Z2990,Z2990⟩⟩,⟨⟨Z528,Z4314,Z528,Z528⟩,⟨(R u93 Z1490 93),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),(R Z6027 u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3326,(R (R Z6886 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R Z7271 u128 128),(R u65 Z62 65)⟩,⟨(R Z960 u20 20),(R Z4620 u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1762,(R (R Z5495 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z6272,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3842,(R (R (R Z7467 u16 16) u80 80) u128 128),Z194⟩,⟨Z1142,(R Z4829 u102 102),Z1142,Z1142⟩,⟨Z1950,(R (R Z5643 u56 56) u120 120),Z1950,Z1950⟩,⟨(R (R Z2783 u102 102) u120 120),Z6474,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z386,Z4099,Z386,Z386⟩,⟨Z1307,Z5050,Z1307,Z1307⟩,⟨Z2189,(R (R (R Z5812 u56 56) u102 102) u120 120),Z2189,Z2189⟩,⟨(R Z3051 u91 91),(R Z6710 u128 128),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z565,(R (R Z4356 u56 56) u120 120),Z565,Z565⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5361 u20 20) u91 91),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6070,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3375,(R (R Z6940 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,Z7341,(R u1 Z99 1)⟩,⟨(R u92 Z1023 92),Z4688,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u44 Z1820 44),Z5535,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2588 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z3879,Z7646,Z276⟩,⟨Z1165,(R (R Z4894 u56 56) u120 120),Z1165,Z1165⟩,⟨Z2030,(R Z5687 u91 91),Z2030,Z2030⟩,⟨(R Z2839 u103 103),Z6558,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4219 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z5242,Z1353,Z1353⟩,⟨(R Z2239 u108 108),Z5899,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3180,(R (R Z6781 u16 16) u80 80),Z3180,Z3180⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4422 u91 91),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5385 u20 20) u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),Z6120,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3455,(R (R Z7053 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3527,Z7112,(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4531,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1631 u16 16) u28 28),Z5432,(R (R Z1631 u16 16) u28 28),(R (R Z1631 u16 16) u28 28)⟩,⟨(R u113 Z2506 113),(R (R Z6175 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z159,Z3735,(R (R Z7418 u16 16) u80 80),Z159⟩,⟨(R u93 Z1082 93),Z4741,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z5575,Z1847,Z1847⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6382,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z331,Z3996,Z7792,Z331⟩,⟨Z1204,Z4968,Z1204,Z1204⟩,⟨(R u109 Z2116 109),Z5733,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2973 124),Z6606,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4278 u20 20) u102 102),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1469 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),Z5994,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3267,Z6845,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3569,(R (R Z7197 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z927,(R Z4595 u102 102),Z927,Z927⟩,⟨Z1730,Z5463,Z1730,Z1730⟩,⟨(R u49 Z2523 49),Z6220,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z182,Z3793,(R (R Z7450 u16 16) u80 80),Z182⟩,⟨Z1120,Z4802,Z1120,Z1120⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5610,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2734,Z6436,Z2734,Z2734⟩⟩,⟨⟨Z363,Z4047,Z363,Z363⟩,⟨(R Z1249 u120 120),Z5020,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2170,(R (R Z5779 u56 56) u120 120),Z2170,Z2170⟩,⟨Z3012,Z6666,Z3012,Z3012⟩⟩,⟨⟨Z542,Z4326,Z542,Z542⟩,⟨(R u93 Z1494 93),(R Z5330 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z6036,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3335,Z6903,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R (R Z7297 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z983 u91 91),(R (R Z4658 u56 56) u120 120),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u39 Z1782 39),(R (R Z5504 u56 56) u120 120),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2555 113),Z6284,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3852,(R (R Z7479 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1146,(R (R (R Z4845 u56 56) u91 91) u120 120),Z1146,Z1146⟩,⟨(R u39 Z1983 39),Z5652,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2787,Z6486,Z2787,Z2787⟩⟩,⟨⟨Z395,(R (R Z4108 u56 56) u120 120),Z395,Z395⟩,⟨(R Z1328 u28 28),(R Z5193 u20 20),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u44 Z2197 44),Z5842,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6719,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u44 Z580 44),Z4370,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5368 u20 20),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2382,Z6084,Z2382,Z2382⟩,⟨Z3393,(R (R (R Z6945 u16 16) u80 80) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,Z7383,(R u1 Z103 1)⟩,⟨Z1027,(R (R Z4695 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1824,Z5540,Z1824,Z1824⟩,⟨(R u113 Z2602 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3883,(R Z7666 u128 128),(R Z296 u102 102)⟩,⟨Z1172,Z4926,Z1172,Z1172⟩,⟨(R u39 Z2035 39),(R (R (R Z5694 u56 56) u91 91) u120 120),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2907 49),(R Z6567 u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z459,(R (R Z4238 u56 56) u120 120),Z459,Z459⟩,⟨Z1377,(R Z5253 u91 91),Z1377,Z1377⟩,⟨(R u44 Z2244 44),Z5935,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3201,(R (R Z6787 u16 16) u80 80),Z3201,Z3201⟩⟩,⟨⟨Z724,Z4450,Z724,Z724⟩,⟨(R u29 Z1567 29),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z6132,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3462,Z7059,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R Z7151 u128 128),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4540 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5439 u56 56) u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2510 113),Z6186,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3741,(R (R Z7425 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z1099,Z4770,Z1099,Z1099⟩,⟨Z1854,(R (R Z5582 u56 56) u120 120),Z1854,Z1854⟩,⟨(R u124 Z2668 124),(R Z6398 u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z343,Z4011,(R Z7817 u128 128),Z343⟩,⟨(R (R Z1224 u20 20) u56 56),Z4978,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2136,(R (R Z5739 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2979,Z6614,Z2979,Z2979⟩⟩,⟨⟨(R Z510 u78 78),(R Z4290 u20 20),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1476 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2313 109),Z6008,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3289 u56 56) u60 60),Z6854,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R (R (R Z7201 u16 16) u80 80) u128 128),(R u1 Z38 1)⟩,⟨Z932,(R (R (R Z4605 u56 56) u102 102) u120 120),Z932,Z932⟩,⟨Z1736,(R Z5475 u102 102),Z1736,Z1736⟩,⟨(R u49 Z2527 49),Z6238,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z186,Z3799,(R (R Z7455 u16 16) u80 80),Z186⟩,⟨Z1131,Z4812,Z1131,Z1131⟩,⟨Z1936,(R Z5619 u102 102),Z1936,Z1936⟩,⟨Z2752,Z6444,Z2752,Z2752⟩⟩,⟨⟨Z372,Z4065,Z372,Z372⟩,⟨(R Z1253 u120 120),(R Z5028 u102 102),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2180,(R Z5796 u102 102),Z2180,Z2180⟩,⟨(R Z3023 u60 60),Z6676,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z551,(R Z4334 u102 102),Z551,Z551⟩,⟨(R u93 Z1498 93),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),Z6050,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,Z6920,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R (R Z7302 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z988 u91 91),Z4668,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1800,(R Z5521 u91 91),Z1800,Z1800⟩,⟨Z2574,(R (R Z6300 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u14 Z256 14),Z3866,(R (R (R Z7485 u16 16) u80 80) u128 128),(R u14 Z256 14)⟩,⟨Z1151,(R Z4859 u102 102),Z1151,Z1151⟩,⟨(R u39 Z1993 39),(R (R (R Z5659 u56 56) u91 91) u120 120),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u39 Z2807 39),Z6538,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z402,Z4118,Z402,Z402⟩,⟨(R Z1333 u28 28),Z5209,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2205,(R (R Z5853 u56 56) u120 120),Z2205,Z2205⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6752,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4386 u102 102),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u93 Z1531 93),(R (R Z5373 u20 20) u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z6092,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3413,Z6977,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,(R (R Z7402 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1031,(R (R Z4714 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1828,Z5550,Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3890,Z7735,Z300⟩,⟨Z1182,Z4936,Z1182,Z1182⟩,⟨Z2074,(R (R (R Z5703 u56 56) u91 91) u120 120),Z2074,Z2074⟩,⟨(R u113 Z2928 113),Z6578,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z470 14),Z4250,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u92 Z1450 92),Z5262,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u44 Z2251 44),Z5958,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3208 u128 128),(R (R Z6791 u16 16) u80 80),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4463,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1582 93),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6146,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3467,(R (R Z7069 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,Z7182,(R u65 Z25 65)⟩,⟨(R Z904 u20 20),(R Z4555 u102 102),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5448 u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6200,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z173,Z3762,(R (R Z7430 u16 16) u80 80),Z173⟩,⟨Z1107,(R Z4784 u20 20),Z1107,Z1107⟩,⟨Z1863,(R Z5591 u91 91),Z1863,Z1863⟩,⟨(R Z2677 u120 120),Z6414,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z350 u103 103),Z4026,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1230,(R (R (R Z4998 u56 56) u91 91) u120 120),Z1230,Z1230⟩,⟨Z2144,Z5746,Z2144,Z2144⟩,⟨(R u124 Z2986 124),Z6622,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z519,(R (R (R Z4299 u20 20) u56 56) u120 120),Z519,Z519⟩,⟨(R u93 Z1486 93),(R Z5316 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6016,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,Z6869,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,Z7248,(R u1 Z42 1)⟩,⟨Z953,(R Z4615 u102 102),Z953,Z953⟩,⟨Z1754,(R Z5480 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z6256,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z190,Z3816,(R (R Z7463 u16 16) u80 80),Z190⟩,⟨Z1137,(R (R Z4822 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1945,Z5633,Z1945,Z1945⟩,⟨Z2769,Z6460,Z2769,Z2769⟩⟩,⟨⟨Z380,Z4083,Z380,Z380⟩,⟨(R u93 Z1286 93),Z5042,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2185 u108 108),(R (R (R Z5803 u56 56) u102 102) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3031 124),Z6692,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z561 u91 91),Z4350,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1502 29),(R Z5345 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),Z6062,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3357,(R (R Z6932 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,Z7327,(R u1 Z89 1)⟩,⟨Z1019,(R (R Z4679 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1815,(R Z5527 u91 91),Z1815,Z1815⟩,⟨(R u49 Z2578 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z263,Z3875,(R Z7500 u128 128),Z263⟩,⟨Z1155,(R (R (R Z4872 u56 56) u102 102) u120 120),Z1155,Z1155⟩,⟨(R u39 Z1999 39),(R (R Z5673 u91 91) u102 102),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2835 u120 120),Z6550,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4198,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 Z1346 92),Z5228,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2235,(R (R Z5864 u56 56) u120 120),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6771,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4406 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R Z5380 u20 20),Z1553,Z1553⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6110 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3434,Z7013,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,(R (R Z7407 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u92 Z1035 92),(R (R Z4719 u56 56) u120 120),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u44 Z1832 44),(R (R (R Z5555 u56 56) u102 102) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2616 113),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u39 Z307 39),Z3982,(R Z7740 u128 128),(R u39 Z307 39)⟩,⟨Z1195,(R (R (R Z4948 u20 20) u56 56) u120 120),Z1195,Z1195⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5713 u56 56) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2946,Z6586,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z478 14),(R Z4256 u20 20),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u124 (R u92 Z1454 92) 124),Z5270,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u44 Z2260 44),(R (R Z5972 u16 16) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3234,Z6820,Z3234,Z3234⟩⟩,⟨⟨(R Z771 u80 80),(R Z4486 u91 91),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1595 93),(R Z5419 u91 91),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6154,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3495,(R (R Z7074 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3505,Z7091,(R u1 Z10 1)⟩,⟨Z830,(R Z4510 u91 91),Z830,Z830⟩,⟨(R Z1628 u28 28),(R (R Z5427 u56 56) u120 120),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u49 Z2498 49),Z6164,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z141,Z3729,(R (R Z7414 u16 16) u80 80),Z141⟩,⟨(R u93 Z1070 93),Z4736,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,(R (R Z5568 u56 56) u120 120),Z1837,Z1837⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6366,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z321,Z3992,(R Z7775 u128 128),Z321⟩,⟨Z1200,Z4961,Z1200,Z1200⟩,⟨Z2107,(R Z5723 u102 102),Z2107,Z2107⟩,⟨(R Z2969 u60 60),Z6596,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z500,(R (R Z4266 u20 20) u91 91),Z500,Z500⟩,⟨(R u124 (R u92 Z1459 92) 124),Z5292,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u45 Z2297 45),Z5983,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3260 u128 128),Z6839,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R (R Z7193 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z922,(R (R Z4576 u56 56) u120 120),Z922,Z922⟩,⟨Z1712,Z5459,Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z6214,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,Z3771,(R (R Z7447 u16 16) u80 80),Z178⟩,⟨Z1116,(R Z4793 u20 20),Z1116,Z1116⟩,⟨(R Z1869 u108 108),(R (R Z5604 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2714 113),Z6430,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z356,Z4042,Z356,Z356⟩,⟨Z1239,Z5011,Z1239,Z1239⟩,⟨(R u44 Z2152 44),(R (R Z5770 u56 56) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2991,Z6660,Z2991,Z2991⟩⟩,⟨⟨Z531,Z4316,Z531,Z531⟩,⟨(R u93 Z1491 93),(R Z5325 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),Z6030,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,Z6889,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R (R Z7293 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z968,Z4651,Z968,Z968⟩,⟨(R Z1763 u102 102),Z5497,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2552 113),Z6278,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3843,(R (R Z7474 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1143,Z4831,Z1143,Z1143⟩,⟨(R u39 Z1978 39),Z5646,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2784 u102 102) u120 120),Z6476,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z389,(R (R Z4105 u56 56) u120 120),Z389,Z389⟩,⟨Z1315,(R (R Z5052 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u44 Z2191 44),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3080 124),(R Z6712 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z567,Z4362,Z567,Z567⟩,⟨(R u29 Z1507 29),(R (R Z5362 u20 20) u91 91),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),Z6078,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3382,(R (R Z6941 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R Z7342 u128 128),(R u1 Z100 1)⟩,⟨(R u92 Z1024 92),Z4691,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1821,Z5536,Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,Z3880,Z7647,Z285⟩,⟨Z1166,(R (R Z4899 u56 56) u120 120),Z1166,Z1166⟩,⟨(R u39 Z2031 39),(R (R (R Z5689 u56 56) u91 91) u120 120),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u49 Z2895 49),Z6560,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4226,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,(R (R Z5243 u56 56) u120 120),Z1358,Z1358⟩,⟨(R Z2240 u108 108),Z5907,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3181,(R (R Z6783 u16 16) u80 80),Z3181,Z3181⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4434 u102 102),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),(R (R (R (R Z5386 u20 20) u56 56) u102 102) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),Z6122,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3456,Z7055,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,Z7115,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4537 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1632 u16 16) u28 28),(R Z5434 u102 102),(R (R Z1632 u16 16) u28 28),(R (R Z1632 u16 16) u28 28)⟩,⟨(R u113 Z2507 113),Z6178,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3737,(R (R Z7419 u16 16) u80 80),(R Z162 u20 20)⟩,⟨Z1091,Z4744,Z1091,Z1091⟩,⟨Z1848,Z5576,Z1848,Z1848⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6386,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z332,Z3998,Z7803,Z332⟩,⟨Z1209,(R Z4970 u102 102),Z1209,Z1209⟩,⟨(R u109 Z2121 109),(R (R Z5734 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2975 124),Z6608,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4280 u20 20) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1470 29),Z5302,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2304 45),Z5996,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3268,Z6848,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R (R Z7198 u16 16) u80 80),Z35⟩,⟨Z928,(R Z4596 u102 102),Z928,Z928⟩,⟨Z1733,(R Z5464 u102 102),Z1733,Z1733⟩,⟨(R u49 Z2524 49),Z6224,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z183,Z3794,(R (R Z7451 u16 16) u80 80),Z183⟩,⟨Z1122,Z4803,Z1122,Z1122⟩,⟨(R u109 Z1917 109),(R (R Z5613 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2742,Z6438,Z2742,Z2742⟩⟩,⟨⟨Z365,Z4055,Z365,Z365⟩,⟨(R Z1250 u120 120),(R Z5024 u102 102),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2171,(R (R Z5784 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3017,Z6668,Z3017,Z3017⟩⟩,⟨⟨Z543,Z4330,Z543,Z543⟩,⟨(R u93 Z1495 93),(R (R Z5331 u20 20) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),Z6038,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3337,Z6905,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R (R Z7298 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z984 u91 91),(R (R Z4659 u56 56) u120 120),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u39 Z1783 39),(R (R Z5505 u56 56) u120 120),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2556 113),Z6286,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,Z3854,(R (R Z7481 u16 16) u80 80),Z244⟩,⟨Z1147,(R Z4848 u91 91),Z1147,Z1147⟩,⟨(R u39 Z1984 39),(R (R Z5654 u91 91) u102 102),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u39 Z2801 39),(R Z6490 u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z398,Z4114,Z398,Z398⟩,⟨(R Z1330 u28 28),(R Z5197 u20 20),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u44 Z2198 44),(R (R Z5843 u56 56) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R Z6733 u16 16) u80 80),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4374 u91 91),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u93 Z1527 93),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6086,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3395,(R Z6970 u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,Z7388,(R u1 Z104 1)⟩,⟨Z1028,(R (R Z4696 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1825,Z5541,Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3884,Z7673,(R (R Z297 u78 78) u102 102)⟩,⟨Z1177,Z4927,Z1177,Z1177⟩,⟨(R u39 Z2039 39),(R Z5697 u91 91),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2916,(R Z6568 u128 128),Z2916,Z2916⟩⟩,⟨⟨(R u14 Z460 14),(R (R Z4239 u56 56) u120 120),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1380,(R (R (R Z5254 u56 56) u91 91) u120 120),Z1380,Z1380⟩,⟨(R u44 Z2246 44),Z5939,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3205 u128 128),(R (R Z6788 u16 16) u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4454 u56 56) u120 120),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1568 29),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z6134,Z2435,Z2435⟩,⟨Z3463,Z7062,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,(R (R Z7173 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z883,Z4547,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5441,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6194,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3756,(R (R Z7426 u16 16) u80 80),(R Z166 u20 20)⟩,⟨Z1102,Z4774,Z1102,Z1102⟩,⟨Z1856,(R (R Z5583 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u124 Z2669 124),Z6402,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z347,(R Z4015 u102 102),Z347,Z347⟩,⟨(R (R Z1227 u20 20) u56 56),Z4981,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u44 Z2138 44),Z5741,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z2983 124),Z6616,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4292 u20 20),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5309 u56 56) u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2314 109),Z6010,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3317,Z6857,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,Z7218,(R u1 Z39 1)⟩,⟨Z933,(R (R (R Z4606 u56 56) u102 102) u120 120),Z933,Z933⟩,⟨Z1737,(R Z5476 u102 102),Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6242,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z187,Z3800,(R (R Z7456 u16 16) u80 80),Z187⟩,⟨Z1132,Z4816,Z1132,Z1132⟩,⟨Z1937,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1937,Z1937⟩,⟨Z2753,Z6454,Z2753,Z2753⟩⟩,⟨⟨(R Z375 u16 16),Z4066,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1255 29),Z5037,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,(R Z5797 u102 102),Z2182,Z2182⟩,⟨(R u124 Z3026 124),Z6678,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z556,(R Z4336 u102 102),Z556,Z556⟩,⟨(R u93 Z1499 93),(R Z5341 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2332 45),Z6052,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3352,Z6923,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R (R Z7305 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1016,Z4670,Z1016,Z1016⟩,⟨(R Z1812 u103 103),(R (R Z5523 u91 91) u102 102),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2575,(R (R Z6302 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z260,Z3868,(R (R Z7486 u16 16) u80 80),Z260⟩,⟨Z1152,Z4862,Z1152,Z1152⟩,⟨(R u39 Z1994 39),(R Z5662 u91 91),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2828,Z6540,Z2828,Z2828⟩⟩,⟨⟨(R Z404 u80 80),Z4119,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u92 Z1335 92),(R Z5213 u102 102),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2209,(R (R Z5858 u56 56) u120 120),Z2209,Z2209⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6756,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4388 u102 102),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u93 Z1533 93),(R Z5375 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6094,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3417,(R Z6981 u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,(R (R Z7403 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u92 Z1032 92),(R (R Z4715 u56 56) u120 120),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u44 Z1829 44),(R Z5552 u102 102),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2613 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z303,(R Z3927 u91 91),Z7736,Z303⟩,⟨Z1184,(R Z4939 u20 20),Z1184,Z1184⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z5704 u56 56) u91 91) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2933 113),Z6580,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z471 14),Z4251,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u92 Z1451 92),Z5263,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u44 Z2253 44),Z5962,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3209,(R (R (R Z6792 u16 16) u80 80) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R Z750 u13 13),Z4466,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1583 93),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6148,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3488,(R (R Z7070 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R (R Z7188 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z906 u20 20),(R Z4556 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6202,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z174,Z3763,(R (R Z7432 u16 16) u80 80),Z174⟩,⟨Z1108,(R Z4785 u20 20),Z1108,Z1108⟩,⟨(R Z1865 u108 108),(R (R (R Z5594 u56 56) u91 91) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2681,Z6416,Z2681,Z2681⟩⟩,⟨⟨(R Z351 u103 103),Z4027,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1232,(R Z5001 u91 91),Z1232,Z1232⟩,⟨Z2145,(R (R Z5748 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u124 Z2987 124),(R Z6628 u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z522,(R (R (R Z4300 u20 20) u56 56) u120 120),Z522,Z522⟩,⟨(R u93 Z1487 93),(R (R Z5318 u20 20) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z6018,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3323,Z6874,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,Z7251,(R u1 Z43 1)⟩,⟨Z954,(R Z4616 u102 102),Z954,Z954⟩,⟨(R Z1759 u102 102),Z5488,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2532 49),Z6258,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z191,Z3823,(R (R Z7464 u16 16) u80 80),Z191⟩,⟨Z1138,Z4824,Z1138,Z1138⟩,⟨Z1946,(R (R Z5634 u56 56) u120 120),Z1946,Z1946⟩,⟨Z2778,Z6462,Z2778,Z2778⟩⟩,⟨⟨Z382,(R Z4087 u102 102),Z382,Z382⟩,⟨(R u93 Z1287 93),(R (R Z5043 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2186 u108 108),(R Z5806 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3033 124),Z6694,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4353 u56 56) u120 120),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6064,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3359,(R (R Z6934 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R Z7331 u128 128),(R u1 Z90 1)⟩,⟨(R u92 Z1020 92),(R (R Z4680 u56 56) u120 120),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z1817 u103 103),(R (R (R Z5528 u56 56) u91 91) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3876,Z7573,(R u14 Z265 14)⟩,⟨Z1158,(R Z4875 u102 102),Z1158,Z1158⟩,⟨(R u39 Z2000 39),(R (R Z5674 u91 91) u102 102),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6552,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4202,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 Z1347 92),Z5230,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2236 u108 108),(R (R Z5865 u56 56) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6773,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4407 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5381 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6112 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3451,(R Z7015 u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R (R Z7409 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1038,(R (R Z4720 u56 56) u120 120),Z1038,Z1038⟩,⟨(R u44 Z1833 44),(R Z5557 u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2617 113),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z3983,(R Z7747 u128 128),Z308⟩,⟨Z1196,Z4953,Z1196,Z1196⟩,⟨Z2083,(R Z5718 u102 102),Z2083,Z2083⟩,⟨Z2953,Z6588,Z2953,Z2953⟩⟩,⟨⟨Z483,(R Z4258 u20 20),Z483,Z483⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5271,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u44 Z2264 44),Z5974,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3235,Z6821,Z3235,Z3235⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4498 u56 56) u91 91) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,Z5420,Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6156,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3496,(R (R Z7076 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37483 ok37483)
