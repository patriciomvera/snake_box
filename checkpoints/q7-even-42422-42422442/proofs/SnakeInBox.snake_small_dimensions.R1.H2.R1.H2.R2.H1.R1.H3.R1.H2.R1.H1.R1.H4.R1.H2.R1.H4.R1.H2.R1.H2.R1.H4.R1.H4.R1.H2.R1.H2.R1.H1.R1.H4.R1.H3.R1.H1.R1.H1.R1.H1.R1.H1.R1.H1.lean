import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s14780 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 135249057988616) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 16308936883) (lf 794719) (lf 7084252365015470014480)) (node (node (lf 95117487743115) (lf 14497022008) (lf 95117487743115) (lf 95117487743115)) (lf 2056381) (lf 16577781959) (lf 1277980)) (node (lf 86321931657349) (lf 15436669062) (lf 17248985305) (lf 116561118134336)) (node (lf 1279055281468424204) (lf 119311307530437) (lf 3424567) (lf 16845832248))) (node (node (node (lf 11074084997) (lf 114358605185036) (lf 11074084997) (lf 11074084997)) (lf 9002857885867424759972) (lf 1585337444088922192) (lf 7084360451406527102992)) (node (node (lf 7527046280383705464964) (lf 14497218640) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4094074925) (lf 15906480301) (lf 117658213859356)) (node (lf 30238650343447) (lf 128656552321162) (lf 9445881521099734106334) (lf 7896071253637961613364)) (node (lf 1315106070263595045) (lf 12618104422856248672326) (lf 3391835) (lf 1130512369261789222))) (node (node (node (lf 11208302727) (lf 14496727060) (lf 11208302727) (lf 11208302727)) (lf 9076653869361651925158) (lf 1892581) (lf 85772107743256)) (node (node (lf 26939175854089) (lf 135256305746036) (lf 26939175854089) (lf 26939175854089)) (lf 8523341855) (lf 16443662547) (lf 9371765731446508404766)) (node (lf 118208171532435) (lf 8707854109071898132620) (lf 3482023) (lf 116561923440716)) (node (lf 12282290311) (lf 9076798002144061472918) (lf 3244397) (lf 138003206406212))) (node (node (node (lf 10268844169) (lf 140747555733526) (lf 10268844169) (lf 10268844169)) (lf 12416639129) (lf 16443547845) (lf 9371765728147973521432)) (node (lf 12013707411) (lf 140750441922748) (lf 17114783987) (lf 100067101294636)) (node (lf 119307280507017) (lf 5436448785) (lf 3440927) (lf 137998642249748)) (node (lf 59926672416805) (lf 2056413) (lf 3539327) (lf 78074452492296)))) (node (node (node (node (lf 1138823) (lf 828737105206640648) (lf 1138823) (lf 1138823)) (lf 1482805) (lf 8523604055) (lf 86871082516496)) (node (node (lf 112711552835723) (lf 114362363281476) (lf 112711552835723) (lf 112711552835723)) (lf 2056383) (lf 7449976939) (lf 7896017197248293535772)) (node (lf 117108257235077) (lf 7047012421) (lf 140753999134904) (lf 116561923440716)) (node (lf 990895282651873420) (lf 121510599237829) (lf 3375425) (lf 2056408))) (node (node (node (lf 13221601413) (lf 9529851918) (lf 13221601413) (lf 13221601413)) (lf 9002857885867424645268) (lf 193522637217872) (lf 7084369458605781860368)) (node (node (lf 2080514063) (lf 140751448047696) (lf 2080514063) (lf 2080514063)) (lf 12953559213) (lf 17114718439) (lf 6715389548831227346974)) (node (lf 47832447049751) (lf 114912724082829) (lf 9408965512754617893054) (lf 7896161325630509187124)) (node (lf 11611185285) (lf 119311441748119) (lf 3440993) (lf 1153059504457252902))) (node (node (node (lf 13355835527) (lf 972885281584218132) (lf 13355835527) (lf 13355835527)) (lf 1515577) (lf 1990887) (lf 94568200896536)) (node (node (lf 44533509398541) (lf 7674737355146901635140) (lf 44533509398541) (lf 44533509398541)) (lf 12819292319) (lf 9224480056519836713138) (lf 112160789856286)) (node (lf 7895918115861830975622) (lf 7449698375) (lf 3408145) (lf 16845438984)) (node (lf 12416508041) (lf 15101272279) (lf 3342709) (lf 138003206422598))) (node (node (node (lf 13624254603) (lf 882787997316579350) (lf 13624254603) (lf 13624254603)) (lf 12416622745) (lf 1892455) (lf 139648178307096)) (node (lf 7748434236364146507923) (lf 5704884293) (lf 17114783959) (lf 116559775957036)) (node (lf 972861642219094152) (lf 14027432081) (lf 3227941) (lf 1130494776001740822)) (node (lf 1062952877763674276) (lf 2056403) (lf 6641512492847125954576) (lf 666607518621007880)))) (node (node (node (node (lf 1409359877) (lf 882780300735184904) (lf 1409359877) (lf 1409359877)) (lf 64325255864341) (lf 8523603999) (lf 94567664025616)) (node (node (lf 95118293082253) (lf 135253084520516) (lf 95118293082253) (lf 95118293082253)) (lf 1400987) (lf 16040943787) (lf 100066027552796)) (node (lf 117110136348821) (lf 7047012361) (lf 140753864687800) (lf 1736788)) (node (lf 10551960982613777399830) (lf 134705007206597) (lf 3547567) (lf 16510050422))) (node (node (node (lf 1006706695) (lf 135249460641806) (lf 1006706695) (lf 1006706695)) (lf 65424767508503) (lf 141302345441489) (lf 7822284257551779889168)) (node (node (lf 711647915559436422) (lf 16510550134) (lf 711647915559436422) (lf 711647915559436422)) (lf 12684992669) (lf 17248919761) (lf 100066161770526)) (node (lf 118207768879251) (lf 114912724033677) (lf 17249067233) (lf 7896125297933001785398)) (node (lf 125906229502117) (lf 118211661586583) (lf 3539297) (lf 1130511270958104632))) (node (node (node (lf 1122313) (lf 936830093333495828) (lf 1122313) (lf 1122313)) (lf 35737953542169) (lf 7047258181) (lf 112160387203096)) (node (node (lf 114908697059465) (lf 118760409989188) (lf 114908697059465) (lf 114908697059465)) (lf 11806208975238779568176) (lf 16443662517) (lf 139648580960286)) (node (lf 1253401) (lf 12322920488879407054862) (lf 3326231) (lf 1130517865209397262)) (node (lf 12349390984) (lf 14564368537) (lf 3449251) (lf 1130534362313244752))) (node (node (node (lf 1155085) (lf 108862657576996) (lf 1155085) (lf 1155085)) (lf 516157) (lf 7047274535) (lf 86871887822876)) (node (lf 46732801155093) (lf 117111747289221) (lf 16577650871) (lf 105565196386356)) (node (lf 972878684850651272) (lf 14430150867) (lf 3227943) (lf 1130534358420930582)) (node (lf 1062952877763625100) (lf 15101305037) (lf 7822104113566684741648) (lf 7674521149379438624776)))) (node (node (node (node (lf 2483200005) (lf 936823496263729160) (lf 2483200005) (lf 2483200005)) (lf 134702322573477) (lf 17114587351) (lf 116557896908816)) (node (node (lf 112710479093893) (lf 13288407110) (lf 112710479093893) (lf 112710479093893)) (lf 1548349) (lf 15906726093) (lf 7822338307344378200092)) (node (lf 7822230220957683957892) (lf 7047094281) (lf 2056427) (lf 2080894)) (node (lf 999886538786652302) (lf 8117540287063797563540) (lf 3539285) (lf 1130537657895387172))) (node (node (node (lf 2617434119) (lf 101165002326036) (lf 2617434119) (lf 2617434119)) (lf 93696104730989123407855638) (lf 1153045214564909264) (lf 117657408552976)) (node (node (lf 1187857) (lf 16509747304) (lf 1187857) (lf 1187857)) (lf 4362592287) (lf 17181819088) (lf 139648580960286)) (node (lf 100615582834823) (lf 130305886822541) (lf 2105537) (lf 116561118134336)) (node (lf 1368103) (lf 9076798002144061571270) (lf 3211625) (lf 1130537659237564472))) (node (node (node (lf 9731907719) (lf 108861718052886) (lf 9731907719) (lf 9731907719)) (lf 12416639157) (lf 6778560549) (lf 7084360455804573614104)) (node (lf 936828446616682632) (lf 11806492703664571351088) (lf 1103514964915290292) (lf 7084360466799689891884)) (node (lf 31337759285257) (lf 794705) (lf 3440925) (lf 1130494775867523092)) (node (lf 128654404575370) (lf 12765696389844098957338) (lf 3359103) (lf 1130537662727225452))) (node (node (node (lf 42334217707533) (lf 16509747248) (lf 42334217707533) (lf 42334217707533)) (lf 1564861) (lf 6912794663) (lf 100066027552796)) (node (lf 99516071190675) (lf 125358554259588) (lf 16577896665) (lf 116560447045686)) (node (lf 1302683) (lf 1089988771796639890) (lf 3211569) (lf 16845668388)) (node (lf 1369129474381414416) (lf 14832738461) (lf 6346382602065745772560) (lf 108860778528776))))) (node (node (node (node (node (lf 1106053) (lf 7231952413996934955016) (lf 1106053) (lf 1106053)) (lf 12282388627) (lf 8523620447) (lf 7822122127965194256400)) (node (node (lf 112709673787531) (lf 12348883000) (lf 112709673787531) (lf 112709673787531)) (lf 1564851) (lf 16577781927) (lf 139648446742556)) (node (lf 99516339658901) (lf 126458200121478) (lf 16443449529) (lf 117660629778496)) (node (lf 846763051944411276) (lf 119311307530389) (lf 3178809) (lf 16845930564))) (node (node (node (lf 13221568645) (lf 135249326424076) (lf 13221568645) (lf 13221568645)) (lf 9002857885867424759956) (lf 193520556818512) (lf 7822230214356251344912)) (node (node (lf 7527046286980976582794) (lf 13959495760) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 4094074909) (lf 1957999) (lf 139648446742556)) (node (lf 47830836387863) (lf 1679437) (lf 9445881521099734106302) (lf 105565196386356)) (node (lf 1315106069726666756) (lf 12617996332616565440534) (lf 3318163) (lf 138003206160422))) (node (node (node (lf 13355786375) (lf 9932963860) (lf 13355786375) (lf 13355786375)) (lf 9076653869361651925142) (lf 1925349) (lf 86871619387416)) (node (node (lf 44531361898505) (lf 7674728341350577111096) (lf 44531361898505) (lf 44531361898505)) (lf 12953575607) (lf 16443662515) (lf 7896071241543333707806)) (node (lf 100615985488007) (lf 8707854109071898083468) (lf 3547567) (lf 139651667968076)) (node (lf 15503646887) (lf 9076798001593970114710) (lf 3285391) (lf 1130534361507938372))) (node (node (node (lf 684626317392527492) (lf 7305739397988488773654) (lf 684626317392527492) (lf 684626317392527492)) (lf 12953526453) (lf 16443547813) (lf 105563317338136)) (node (lf 14161191059) (lf 140750441922744) (lf 16577880279) (lf 105564659515436)) (node (lf 119307280490633) (lf 53331750395921) (lf 3473695) (lf 1130538756333289492)) (node (lf 59926672416781) (lf 1827027) (lf 5756068777307456864272) (lf 81372987424776)))) (node (node (node (node (lf 1204359) (lf 7305793433487435923464) (lf 1204359) (lf 1204359)) (lf 31339638579221) (lf 6376054815) (lf 6715326490739862650896)) (node (node (lf 86321394720901) (lf 14497120324) (lf 86321394720901) (lf 86321394720901)) (lf 1466539) (lf 16040960235) (lf 98966515908636)) (node (lf 117110136316053) (lf 4765294601) (lf 1153056760913395896) (lf 117661435084876)) (node (lf 8117414155484147122316) (lf 121510599237781) (lf 3408193) (lf 2056296))) (node (node (node (lf 11074183301) (lf 101164599672846) (lf 11074183301) (lf 11074183301)) (lf 1499191) (lf 123710025179345) (lf 7822239221555506102288)) (node (node (lf 2080497675) (lf 1769576) (lf 2080497675) (lf 2080497675)) (lf 12953559197) (lf 139654017663206) (lf 7084324430306089467934)) (node (lf 84023517546404981246148614) (lf 130305886871749) (lf 2105473) (lf 117659824472116)) (node (lf 15369347237) (lf 122610110881991) (lf 3473761) (lf 138001863180336))) (node (node (node (lf 11208417415) (lf 7674737328758622568468) (lf 11208417415) (lf 11208417415)) (lf 35737953558581) (lf 133056612319460) (lf 94568200896536)) (node (node (lf 10035389073414974177288) (lf 972886384317087812) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 17114325175) (lf 2007157) (lf 116558836432926)) (node (lf 7896026205551489900690) (lf 7449698319) (lf 3457297) (lf 16845471756)) (node (lf 12416491657) (lf 123709622509721) (lf 3211639) (lf 1130537660177088582))) (node (node (node (lf 11476787339) (lf 7674737329858134196246) (lf 11476787339) (lf 11476787339)) (lf 1581241) (lf 7449944167) (lf 6346391615862070296604)) (node (lf 1220629) (lf 55531042086981) (lf 17114783927) (lf 117659287601196)) (node (lf 972878684850667668) (lf 15101206673) (lf 3260709) (lf 1130504671606538262)) (node (lf 1062944631225090188) (lf 2056395) (lf 6715299469142098378768) (lf 82472499068936)))) (node (node (node (node (lf 2483101701) (lf 7674737322161552801800) (lf 2483101701) (lf 2483101701)) (lf 64324987297813) (lf 15101321431) (lf 9371720687753653223440)) (node (node (lf 112710479126669) (lf 140750642741316) (lf 112710479126669) (lf 112710479126669)) (lf 2056363) (lf 9224444023324234301610) (lf 7896071240443822080028)) (node (lf 7822122132367603810436) (lf 7047094341) (lf 1040507) (lf 139652204838996)) (node (lf 10551960982613777399822) (lf 121510330671253) (lf 3391821) (lf 16846340214))) (node (node (node (lf 2617319431) (lf 140747018862606) (lf 2617319431) (lf 2617319431)) (lf 65424633159703) (lf 9445746397716005191888) (lf 105562780467216)) (node (node (lf 79174434898054) (lf 17181638784) (lf 79174434898054) (lf 79174434898054)) (lf 864795044384964764) (lf 140753462198480) (lf 105563719991326)) (node (lf 87421443301511) (lf 121510062301325) (lf 17249067201) (lf 117659958689846)) (node (lf 125905692565637) (lf 135804116164759) (lf 3195235) (lf 1130512370469748792))) (node (node (node (lf 1677860873) (lf 118757188763668) (lf 1677860873) (lf 1677860873)) (lf 1405154423445291032) (lf 7047258149) (lf 1245208)) (node (node (lf 114908697043081) (lf 972891882009526342) (lf 114908697043081) (lf 114908697043081)) (lf 11806492703664705601592) (lf 16443547861) (lf 116559775957036)) (node (lf 13745439023113) (lf 12322920488879407022094) (lf 3424537) (lf 1130485979774369812)) (node (lf 12349374600) (lf 15101272217) (lf 3187075) (lf 1130537660848177232))) (node (node (node (lf 42333143932939) (lf 135250937036836) (lf 42333143932939) (lf 42333143932939)) (lf 499763) (lf 7986864231) (lf 9371657643955939688476)) (node (lf 46732801187861) (lf 125358554316997) (lf 140204310192311) (lf 117659824472116)) (node (lf 237595) (lf 14295916691) (lf 3260711) (lf 1130537656955863062)) (node (lf 35737416605713) (lf 15101304989) (lf 83572547584016) (lf 675614717875765256)))) (node (node (node (node (lf 4630814725) (lf 118756383457288) (lf 4630814725) (lf 4630814725)) (lf 103915996881045) (lf 14967038111) (lf 1179664)) (node (node (lf 112711552835717) (lf 134153707094086) (lf 112711552835717) (lf 112711552835717)) (lf 4362575925) (lf 130307900154029) (lf 112160655638556)) (node (lf 7822230220957885309060) (lf 630859) (lf 115457138711704186634747998) (lf 7896026217641687826484)) (node (lf 999903581552459926) (lf 9003002018649834406036) (lf 3359063) (lf 137999849750566))) (node (node (node (lf 4765048839) (lf 107762072190996) (lf 4765048839) (lf 4765048839)) (lf 135801968418967) (lf 1153045214430691536) (lf 139647641436176)) (node (node (lf 9346855575561) (lf 17180917864) (lf 9346855575561) (lf 9346855575561)) (lf 8523358271) (lf 17181802704) (lf 98966650126366)) (node (lf 118207768879239) (lf 8707854109071898132676) (lf 3260675) (lf 117660629778496)) (node (lf 161635054829607) (lf 8191327264458147414166) (lf 3228009) (lf 1130538758749208632))) (node (node (node (lf 84122371432581) (lf 14496743446) (lf 84122371432581) (lf 84122371432581)) (lf 12953526455) (lf 16443613413) (lf 7896017195049270280216)) (node (lf 114358941221000) (lf 106115624304824) (lf 2023543) (lf 98967589650476)) (node (lf 1261038683667218452) (lf 663569) (lf 3522845) (lf 1130504671472320532)) (node (lf 1417261) (lf 1827037) (lf 3383707) (lf 1130538762373087342))) (node (node (node (lf 42334217805837) (lf 107764488110136) (lf 42334217805837) (lf 42334217805837)) (lf 1548467) (lf 16577847527) (lf 105563585773596)) (node (lf 117108257235091) (lf 712775) (lf 17249001689) (lf 117659958689846)) (node (lf 1269907) (lf 1744981) (lf 3244337) (lf 16845684774)) (node (lf 3691421747) (lf 1008927826794610844) (lf 85771570872336) (lf 114358336749576))))) (node (node (node (node (node (lf 1138821) (lf 7305739390291907379208) (lf 1138821) (lf 1138821)) (lf 16308953267) (lf 6510338079) (lf 85771570872336)) (node (node (lf 95118293049483) (lf 135252279214136) (lf 95118293049483) (lf 95118293049483)) (lf 1564843) (lf 15503777959) (lf 7084360458003596869660)) (node (lf 117108525703317) (lf 126458200121478) (lf 17248755897) (lf 1572928)) (node (lf 990878240020267148) (lf 134704470319301) (lf 3391803) (lf 16845946950))) (node (node (node (lf 10000375941) (lf 140746884644876) (lf 10000375941) (lf 10000375941)) (lf 9002839869819446395028) (lf 193522637217886) (lf 98965710602256)) (node (node (lf 7527046286980976582788) (lf 134154378182736) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 4094009373) (lf 8523735147) (lf 94568603549726)) (node (lf 47832447000599) (lf 12249124497688531386436) (lf 9445881521099733975230) (lf 9371810779537410097204)) (node (lf 1315106070263537668) (lf 12618104422856248672278) (lf 3375457) (lf 1130537658029604902))) (node (node (node (lf 10134610055) (lf 135249863294996) (lf 10134610055) (lf 10134610055)) (lf 9076626847213796245654) (lf 1990885) (lf 6641539518842936737816)) (node (node (lf 44533509398543) (lf 882806689014251576) (lf 44533509398543) (lf 44533509398543)) (lf 12953575583) (lf 16577880275) (lf 105563719991326)) (node (lf 118208171532423) (lf 5436399631) (lf 3178761) (lf 117661971955796)) (node (lf 126456052375686) (lf 14564384981) (lf 3482023) (lf 1130537660042870852))) (node (node (node (lf 1006739467) (lf 7674674279463350894614) (lf 1006739467) (lf 1006739467)) (lf 12416622745) (lf 15369543845) (lf 9371810764144247308312)) (node (lf 12013723795) (lf 140750441906360) (lf 16577880247) (lf 9371810775139363586092)) (node (lf 119309428007049) (lf 6510223377) (lf 3178789) (lf 10403102742)) (node (lf 130303739076749) (lf 1827019) (lf 5829855753602429288464) (lf 7305577260705321746440)))) (node (node (node (node (lf 1204363) (lf 7674728314962298044424) (lf 1204363) (lf 1204363)) (lf 31339638464533) (lf 1040479) (lf 7084261372214724771856)) (node (node (lf 95117487743109) (lf 13154189380) (lf 95117487743109) (lf 95117487743109)) (lf 1466523) (lf 15906726091) (lf 7084369465202851627036)) (node (lf 99516339626117) (lf 7047094343) (lf 135256306548920) (lf 1671244)) (node (lf 1302559) (lf 134704738771141) (lf 3506497) (lf 16846258284))) (node (node (node (lf 13221666949) (lf 114358739402766) (lf 13221666949) (lf 13221666949)) (lf 31339772698647) (lf 123709890961617) (lf 100065222246416)) (node (node (lf 87420906365067) (lf 15839461484) (lf 87420906365067) (lf 87420906365067)) (lf 12685058221) (lf 16040960209) (lf 94568603549726)) (node (lf 87421443301523) (lf 121510062301381) (lf 70927023611969) (lf 7896071254737473241142)) (node (lf 12148056197) (lf 135804250415303) (lf 3490145) (lf 138001997414448))) (node (node (node (lf 13355901063) (lf 972886381095862292) (lf 13355901063) (lf 13355901063)) (lf 31339772813337) (lf 7315726437) (lf 100065759117336)) (node (node (lf 10035389090457605750796) (lf 891820485338775620) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 17114325151) (lf 13724904574675183108148) (lf 117658348077086)) (node (lf 7896026202252887867526) (lf 12322920488879407054918) (lf 3277077) (lf 16845488142)) (node (lf 12349391012) (lf 14564384921) (lf 3252619) (lf 1153059506604736582))) (node (node (node (lf 13624270987) (lf 891795196571336726) (lf 13624270987) (lf 13624270987)) (lf 12953526425) (lf 7986815079) (lf 7084261378811794538524)) (node (lf 29139004497941) (lf 46734412128261) (lf 16577781975) (lf 139649520484396)) (node (lf 7969822186296669536392) (lf 123159329734800) (lf 3162407) (lf 1130511268676403222)) (node (lf 1062952877763674252) (lf 9224371956932425629850) (lf 7084234350616960499728) (lf 7231799291609604079624)))) (node (node (node (node (lf 1409392645) (lf 972886380290555912) (lf 1409392645) (lf 1409392645)) (lf 93089501971846011145191444) (lf 17114603743) (lf 105562780467216)) (node (node (lf 112711552868493) (lf 114362497499206) (lf 112711552868493) (lf 112711552868493)) (lf 2056347) (lf 59930162339885) (lf 105563585773596)) (node (lf 7822230220957885309074) (lf 5436383241) (lf 2089211) (lf 1753174)) (node (lf 105014031999119) (lf 134704470204565) (lf 3359055) (lf 17181139072))) (node (node (node (lf 1543626759) (lf 82473304375316) (lf 1543626759) (lf 1543626759)) (lf 93694038668630720082395158) (lf 1153045214564942040) (lf 112159850332176)) (node (node (lf 86871083442314) (lf 15972810856) (lf 86871083442314) (lf 86871083442314)) (lf 1564735) (lf 17181819116) (lf 117658348077086)) (node (lf 100615985504407) (lf 130306155323533) (lf 17249067201) (lf 7896125303430559924288)) (node (lf 125906229436549) (lf 122609976533143) (lf 3309923) (lf 138003206307896))) (node (node (node (lf 9739988966106397196292) (lf 101165136543766) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 106115288719541) (lf 7315693605) (lf 139648178307096)) (node (node (lf 79724123619464) (lf 936857581124190278) (lf 79724123619464) (lf 79724123619464)) (lf 11806492703664705601584) (lf 16443547829) (lf 1409068)) (node (lf 31337759301653) (lf 663629) (lf 3375389) (lf 10403086356)) (node (lf 11611234443) (lf 1008925627905638552) (lf 3219847) (lf 138004548747372))) (node (node (node (lf 24740957921293) (lf 135251071254566) (lf 24740957921293) (lf 24740957921293)) (lf 516123) (lf 7449927719) (lf 94568469331996)) (node (lf 83418980840614172431630340) (lf 116561924366468) (lf 9372058511608756486326) (lf 1474612)) (node (lf 253979) (lf 16309215443) (lf 3326247) (lf 1130538756467507222)) (node (lf 167129056116752) (lf 14832804045) (lf 9371630615761105649680) (lf 101164197019656)))) (node (node (node (node (lf 9463472261) (lf 78074720927756) (lf 9463472261) (lf 9463472261)) (lf 134702322458773) (lf 17114587295) (lf 139647641436176)) (node (node (lf 112711552966797) (lf 135253218738246) (lf 112711552966797) (lf 112711552966797)) (lf 4362575917) (lf 15906676941) (lf 7896161312436369653788)) (node (lf 1237015) (lf 15772262603) (lf 115457138711704186634616894) (lf 100067638165556)) (node (lf 999903581552459918) (lf 1761367) (lf 3424599) (lf 1130504672680280102))) (node (node (node (lf 9597689991) (lf 108861583835156) (lf 9597689991) (lf 9597689991)) (lf 135801968320663) (lf 876647) (lf 85772107743256)) (node (node (lf 26939175854093) (lf 135255768875116) (lf 26939175854093) (lf 26939175854093)) (lf 4228309023) (lf 7986913395) (lf 7527091324072197799966)) (node (lf 118209782161559) (lf 8117504253868195217548) (lf 3293443) (lf 9371909865326282195008)) (node (lf 161635054706694) (lf 9076798002144061571222) (lf 3342697) (lf 1130512371275055172))) (node (node (node (lf 9731907717) (lf 10067181590) (lf 9731907717) (lf 9731907717)) (lf 12416639129) (lf 15906676933) (lf 98966247473176)) (node (lf 1543675923) (lf 1153027620231151800) (lf 69826975031351) (lf 9371756731943835041836)) (node (lf 1261038683667218440) (lf 6510223377) (lf 3359007) (lf 1130511268542185492)) (node (lf 26941055131661) (lf 1810643) (lf 3441023) (lf 1130538762775740532))) (node (node (node (lf 81000834017446539126980612) (lf 108863999754296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1548459) (lf 16040911047) (lf 116558702215196)) (node (lf 99516339626131) (lf 15436792007) (lf 17249001657) (lf 1490998)) (node (lf 1269899) (lf 64327135043605) (lf 3424565) (lf 2056240)) (node (lf 12282405043) (lf 1826911) (lf 6641530507245635469328) (lf 14496628744))))) (node (node (node (node (node (lf 1204357) (lf 7674674271766769500168) (lf 1204357) (lf 1204357)) (lf 1089971177462849682) (lf 778327) (lf 9371648630159615164432)) (node (node (lf 112710479093899) (lf 108864805060676) (lf 112710479093899) (lf 112710479093899)) (lf 1564827) (lf 197919140266084) (lf 7527082315773431414812)) (node (lf 99516071190661) (lf 5436399685) (lf 140753999134936) (lf 139650862661696)) (node (lf 990895282651873428) (lf 117112149942421) (lf 3350935) (lf 16846028880))) (node (node (node (lf 11074117765) (lf 82472901722126) (lf 11074117765) (lf 11074117765)) (lf 9002857884217955877012) (lf 1585337444088922192) (lf 9371756716550672252944)) (node (node (lf 1171471) (lf 135253889826896) (lf 1171471) (lf 1171471)) (lf 12953559221) (lf 17114718443) (lf 6641602572536254922782)) (node (lf 47830836371475) (lf 114912724082885) (lf 9445881521099197104318) (lf 7822338320538517733428)) (node (lf 12148121765) (lf 119311441748167) (lf 3408225) (lf 1130538757541249062))) (node (node (node (lf 11208351879) (lf 7674674278363839266836) (lf 11208351879) (lf 11208351879)) (lf 9076653869361651826838) (lf 1925351) (lf 86871619387416)) (node (node (lf 44531361882121) (lf 936849884542795832) (lf 44531361882121) (lf 44531361882121)) (lf 17114341567) (lf 16577880243) (lf 7896125284738862252062)) (node (lf 118209782210711) (lf 7449747471) (lf 3195149) (lf 10402988040)) (node (lf 11208532105) (lf 119311441764505) (lf 3277173) (lf 1130517868967493702))) (node (node (node (lf 9597722763) (lf 7674728322658879438870) (lf 9597722763) (lf 9597722763)) (lf 1515701) (lf 1099008066820014244) (lf 117657945423896)) (node (lf 14161207443) (lf 1613893) (lf 17114783975) (lf 9371864818334892130348)) (node (lf 828746454143238280) (lf 15101206733) (lf 3195173) (lf 16845553686)) (node (lf 846771849111306380) (lf 2056415) (lf 83572547584016) (lf 7674512142180183867400)))) (node (node (node (node (lf 80273610948740) (lf 972885280778911752) (lf 80273610948740) (lf 80273610948740)) (lf 64325255864357) (lf 778271) (lf 86871082516496)) (node (node (lf 112709673787525) (lf 134153572876356) (lf 112709673787525) (lf 112709673787525)) (lf 2056371) (lf 16040943819) (lf 7896026204447548293148)) (node (lf 117108525670533) (lf 5436399625) (lf 140753998905528) (lf 117661971955796)) (node (lf 10551960965571011592206) (lf 119311307415701) (lf 3522881) (lf 16846323828))) (node (node (node (lf 13221798021) (lf 14496677902) (lf 13221798021) (lf 13221798021)) (lf 65424767508519) (lf 141302345474257) (lf 7527136352371890192400)) (node (node (lf 87420906365063) (lf 15973679214) (lf 87420906365063) (lf 87420906365063)) (lf 12685058205) (lf 17248936145) (lf 98966650126366)) (node (lf 100615582834835) (lf 130306155323589) (lf 2105599) (lf 105565330604086)) (node (lf 99517413499013) (lf 119311441649815) (lf 3514795) (lf 138002668585008))) (node (node (node (lf 13356032135) (lf 891794097059708948) (lf 13356032135) (lf 13356032135)) (lf 35737953558553) (lf 7852597349) (lf 105563317338136)) (node (node (lf 79724190736521) (lf 936856481612562500) (lf 79724190736521) (lf 79724190736521)) (lf 70922862534705) (lf 16443662549) (lf 9371909846634584522782)) (node (lf 7896026205551489900678) (lf 12322848423588385046542) (lf 3277079) (lf 1130512367651176462)) (node (lf 101166211170440) (lf 15101272277) (lf 3342711) (lf 138003206504528))) (node (node (node (lf 7453250302387237781643) (lf 936831192845123606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1515673) (lf 7047274567) (lf 7895918118056491204636)) (node (lf 46731190542357) (lf 125908377247941) (lf 16577781943) (lf 100067638165556)) (node (lf 972878684850667656) (lf 5839167571) (lf 3211559) (lf 1130512368188047382)) (node (lf 8707709974640019669132) (lf 15101305045) (lf 7526956208386795044880) (lf 7305586267904576503816)))) (node (node (node (node (lf 2483134469) (lf 891787499989942280) (lf 2483134469) (lf 2483134469)) (lf 99517816152213) (lf 15101321375) (lf 112159850332176)) (node (node (lf 95118293049477) (lf 14497136710) (lf 95118293049477) (lf 95118293049477)) (lf 9224227824150015983770) (lf 13429720636300764741676) (lf 9371810766343270563868)) (node (lf 7822230218758660702340) (lf 7046995977) (lf 2056435) (lf 1835104)) (node (lf 855771350710796430) (lf 9003002018649834406084) (lf 3457359) (lf 17181925504))) (node (node (node (lf 2617368583) (lf 7674521155976508391444) (lf 2617368583) (lf 2617368583)) (lf 93696104730989123407855654) (lf 1153045214564942032) (lf 9371864802941729341456)) (node (node (lf 86871083442310) (lf 16375513192) (lf 86871083442310) (lf 86871083442310)) (lf 4362592311) (lf 15973843152) (lf 1294366)) (node (lf 118208171548823) (lf 130306960629957) (lf 2105569) (lf 112163071557696)) (node (lf 1026919682631049348) (lf 135804116066455) (lf 3178857) (lf 1130534360702631992))) (node (node (node (lf 84122371432583) (lf 107762206408726) (lf 84122371432583) (lf 84122371432583)) (lf 101717107974297) (lf 7852564517) (lf 6715425574329711493144)) (node (node (lf 936828446616682632) (lf 118760544206918) (lf 936828446616682632) (lf 936828446616682632)) (lf 11806492703664705568816) (lf 16443416757) (lf 6715425585324827770924)) (node (lf 31337759301641) (lf 6510223437) (lf 3391773) (lf 16845537300)) (node (lf 15772000427) (lf 680011) (lf 3416479) (lf 138005219836022))) (node (node (node (lf 42333143965709) (lf 13959299120) (lf 42333143965709) (lf 42333143965709)) (lf 94905178124558540946620442) (lf 7986798631) (lf 9371720694350722990108)) (node (lf 86321931657363) (lf 125358017388676) (lf 17249001717) (lf 105565330604086)) (node (lf 1286299) (lf 14430134419) (lf 3178801) (lf 11007123492)) (node (lf 167130062790672) (lf 14832803997) (lf 5829873768000938803216) (lf 107761266884616)))) (node (node (node (node (lf 10000343173) (lf 9395634188) (lf 10000343173) (lf 10000343173)) (lf 6936804533563976614036) (lf 1843297) (lf 6715425569931664982032)) (node (node (lf 7526974222789667537028) (lf 140750776959046) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 4362575901) (lf 15906676909) (lf 116558702215196)) (node (lf 17044108140563) (lf 13758980235) (lf 115457138711704186097745982) (lf 9371765743541136310324)) (node (lf 1351717) (lf 65426780905495) (lf 3359067) (lf 1130511269750145062))) (node (node (node (lf 10134560903) (lf 114359142055956) (lf 10134560903) (lf 10134560903)) (lf 7010591510958326464662) (lf 1594336947366314084) (lf 7084252369413516525592)) (node (node (lf 44531361898509) (lf 135255903092846) (lf 44531361898509) (lf 44531361898509)) (lf 8523341879) (lf 7986896979) (lf 100066161770526)) (node (lf 100615985488019) (lf 8707800064226900869260) (lf 3449251) (lf 139650862661696)) (node (lf 1324114369164140550) (lf 9076770979996205891734) (lf 3195245) (lf 1130517868833275972))) (node (node (node (lf 10268778629) (lf 135249997512726) (lf 10268778629) (lf 10268778629)) (lf 1515703) (lf 15906676901) (lf 9371756720948718764056)) (node (lf 10134659219) (lf 1153027620231151800) (lf 13798700558169410289718) (lf 7084369473998944649260)) (node (lf 84122774184073) (lf 6510223437) (lf 3408159) (lf 1130512368053829652)) (node (lf 26941055082509) (lf 1810635) (lf 3506559) (lf 76974940848136))) (node (node (node (lf 86321394720907) (lf 114361557975096) (lf 86321394720907) (lf 86321394720907)) (lf 1548443) (lf 16040911015) (lf 117658213859356)) (node (lf 117108525670547) (lf 14362927238) (lf 16577667257) (lf 139650191573046)) (node (lf 1279055281468424212) (lf 1531287650685304852) (lf 3359031) (lf 12349300792)) (node (lf 12148170899) (lf 6510338135) (lf 6715317483540607893520) (lf 9127657480))))))
set_option maxRecDepth 524288 in
private def p14780 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb8a206c40d05f613741b783a09327137428e4991879e263e1f78434931b12042df498b86420fb24c4c0910311261e12d82e291d7047426d82428183013417f405588b225ca018c03101820152103c04511d503860708206930b124414b498380920eb24c0c46512bd25fe01285b5023125e6232897892fb00a417a497b88a625ca248c49103b125e601782f8874f0eac1d383ec92ef0e3c48e4395805a0e524afc02912bd11d623a81bc89270c74249497583fa090a2c1c1610b0525ce00b81df034506fe01c81be92e30ebc2ea496f87b60ef24b6c13101d107de01b847103ed25ae2b185b9090d25a6124816a8687040c15783f905ad0cfe19f83df068512de25084b687170b24121438387160e0a4b3c42512cb14ec2d3496383fa087a4b0c2c505c1256e2ab88da92af09f40c449018072256a479c2cd11c310740ce45db83fe03a22ebc41703310e561ca858e8bab010c17f45d1863e01ba2e4c0370b91171623e830484ef16dc243420b91c20b720eec1dd041609da2dac07f001d16be20b819c8b5b0fcc0c245a3889a121a2d0c17711e5033615280cc85231464148459f8076255a0bfc17302fd064e0ba81928b230fe4480418182e606020c8c1750321063e0ba818e8a3b144c28e451b8a26146a28fc5130a3d156e2c8855a8b2716bc2d6453d8b4614f22a5c5c50a9515f62e8857c8a77175c29d42778bae09da2c2c5d70b250f662ed83d88aff176c2bf45478baa151a21fc5b5087d0f662cf83d88a7716841ec42778b0a09da000c53b000114f629e80008aef05dc2bb494b8076252a08dc5150235130e02684c281d305ec07444c98a2e1322290c5150a41149628a8524830705dc0c1418582ee06120c5c1770315124e28c8492833305e40cc419782f2065a279c2cb09e5029628a80a492bf0cc417b495d825a003a0f8c0ad001d07ae0f5827d03e1245602183ad88fa0c02123c3ad048d173e22e85ce920b0c7c1a044c1897a0e7c11984c08b8f053400680b28aa3100c48a44c18256137c2e38550872713041f680e781ce0de2027c04f12090e1e1c9838692b711c40df45c988e206f21c1c38307d915ce01c85728b7f010c18045878baa16fa2b6c56d03e915d62ba84cd0b0e17224a6c38f12992566163853505c1255e116894a92ab058c00f806292a713c4122495189e20efa2bbc3f7030907de0de81f70adb15dc2b641bf845a06fa244c489092d173e014833905ed1386270844a8b8f161c2e745b38baa16cc21f447788ee171a4a7c5570abd253601682f8929711e40df4949859a170e20e819a86070c0c2ba4253845a084412985c2928f0e3c08943c187ca0cea1dfc3bf07c60f024a2c02d02cd1656027859492870f1c4a0c37107790e36230838d124d16f611985c28607161c2de8486848f12040218302848b09141418246927f0074067892a927b000c0a445c388e200e40df457381ba055411681bf025615cc2a7c5c30a9d08a60248300844b08a413d8224927704dc20d83bc927304141fb839a926f1c8c36dc29b053a1b6a0a7c3e107b60b2c292414b829e002c0a5439189d60e4249ac2b9080a247a499c465036d0e1e1c383ec9263037c08b492f84d624b629c82e29257019c0504929852e131e2638206887709ac171443988760f6c21c45818ba216020c4c1770311174e0ea800e8b8f08bc0df456b8ad6170c2e345cd88fe112a2a2c0b70a890ea607383a906f115ee2e6857a8aef174c2bb492780460be22c1c03f00c5130628b84c107d9149e106845300320692129c2530ada174c2c140c98a4e032405e882c8a4f20740628820814b107416685268147028c00280a491db0b24476491f923e1092279c515083213cc292492582ea0af4090819092470b1c28a84e10a661492490c427123f0b54172c5ad0b5e16320cdc1790335046e1638526822b0454003811a85c70b9413c82e2923b00b417a491b86ee002c1de83bb09020c0248cc48f064124460268910922f1454270852507c6132248ac4270a3e244e2ec85a48aa717442a94911876e1204182490f88a6068a1c8c2cb04e50e161c2839107d92436102829692170fd41a0490989ae1432483c1fd048114a628a85288acf119401782f68ac717542b344c3875e0bfa037c17d00dd086610c8463098613622aec9070ab915062a08562838b14540e2847f090614a22cac48506010d3e200834f084e1654483c5db0b49043e08780ff001d042607d8109001d061e1fb8186920b1214182454982ee1522481c2ab05c117062ed85948a9b170c2a6459d8b9a17022cdc5db0b35165e2ab85a68a8315042cb453f8a7e16722a4c3f905560622291c3f90a9109ce28a8522847309cc11c49018132062247fc58b0aaf175c2ab48fd834e0ab40f348fb86de0e9247cc47d11ef013418048f5855e040c16b48f383120614157811691e309740b748ef821605c2476c179026a066a2c7c46105f102de2e9856c816b02d400480b68a87150c2c748eb81be003a474c09b03d906760bc819c91cf0dc41cd48e58b12238e2ed855c8bb3176c2ec48e184f6090246fc2ad03d123762ec85db0b1115260bb809d05620622066c17300ea060406685570bae152216cc401084d061e0bb8105030d0b5e0bb818684e30b6413882d691b705cc14f817e91b305d420282b903210a46249829107d9) (q (ReplayFast.packedGroup 6 0x360068203130908ee04b81010305039611d80e48923001424840b1800a000c05840e581ca131a551c26f02dd116e22d84d8953f0fe40808a9e954304ec01e816e903f0ac440f494188362502015c02b03cd2a7e04c8184852327cc1484a9d950a29d24b0c2ab12c12a6e0d581cc953309bc0e840b3801a002c05942e189d20b824d0c53313410e6e1cc839b09a60bda47fc25111fe267254bc1a900be074a54ac20304850b861e28940858b0b1415482e093a707344e981d0831f02a40c742c38a5610ea105c2c30a6613ac1054a938a5e29aa4e9c02113a52a46160840e951f134c2884a37854603cc0bf457d856e0b4a2acc2bd146d08562ac857d04292a3601e80b29517134c2254a898006044a543c22300560882542c00900060282514c2c1145128261608a0891cf050c09f800e804f0fd44734025804a009c1124a83859a291a248c003016501ae035849093b70fe415789da835b0abc08681ac85ab0a7416a4a818ac2154c0ad41478592051a088c4d707ee0442475c4110582238c2ec88ea93870b2c4e14a7f88e2121a4dac2c91369044608888e7878a239a1d2c4070b82166c1a883d707490176297805c94e70b1c5394273895209ca249c4a7092529260428a49001d23fe47f82d294fb0a7c077817e85bf0b1416f420186ea138c268820094f705b410e850c94f30c244094045833601140ce4a77855a043404b818294eb00740314a738a660b7a538c37907d9085e10b8296835f0ab40d7810d043d29be0fe84eb048129b601f814c85b70b1416d49b5828626d2535c4eb1429051e2788147048515ae15b824f05a513362b584cc808f1074166804694d30f3409b816a89271264249410b89ae042c1124a67834e07aa532c1a714c712840f5405d814a129c02e41ad835a087a530c29f066d297e25184db0a51297601e804502d1296e2c488e3081d296615c840e91d7264c475819094af155c0f9858b05a9075e28c81d7052d295615681b109aa08824aec13312b9207e04e881e94a714bc41948e1859a029c4704a5189aa0892527c52f0721293609683729497069c0e649db821a276a524c1cd0082074a523c19d00ce28f20f7c2ad093e06c40f74a45883a23b20e2c0fd021a003a023c1c5008e23822e3ca1509d6171a264c28b04fa0882100c2010991290e10084d1122d21de0ff800e903f0fe40c540c98192207c43b80bf105128d651a8226948306c40f54a3f940e249251ec19b033a011405945c7883a0b3450a819b033a13a402285c6947700340a6440f8152103c0c94529883a0b342944a2b87ee28aa51cc1d70925265e1578996946f04a42058190946b0a2c0f74a3389ca13bc225438b83fa0e2a518c2af05ad1546289855093bf10044ef48fb87fe23ea46ac37111a9063e205818e933b0a8c4ce49af855a26ba0dec0370379094e0aa825280f70a9403d49938822264a292c2bf0a49280e0268a0293130ac44c4499787ee265a2c8c1770b2124ce0178932945f0b144f44a2d85a623fc03d4a2b85ae0624033810e93270b0428e45258812264a20ac41505961492219c3f106ce10ca168c29d03e60b42514c41111c617640c882310a39289e29684030849289629a811a9447048446c4a2189d6090a50fc3ff0849287629780a494370abc0c34a198816048c0c84a17884a244e489851c942b107416685249367135c4d94a1385ca109a4ccc2ad04ce069c4cc89ae942313a428544e187f2062219bc07703010176166841d014a149425484e080b3024415881a704ce23f40e9828b00b2017410f80fd0ba50cae195833707d9122e22d848a81bf00fc06f815f0299283e03181650399116600d84590345283650685e901de17f2506c0f301e2178a197c32f0acd251e0168946941704f40b54a098822064a503c8e505a5251e0bd8177128d15b62b6847493ff117401189fe940b05ec0be8023001d17360ef897b0ad215ec0fa457983be25ec2bc89fa8917122c2e64a0382f605e41d78148940311744ffc32f05ed15e62b1857893fb121411449fb817a07d24fcc2b905a510f621e8486831f048c0c7407b80f60602132c10b04ca05b24fbc499093a112a4fac41b09e2051c1de49f38a32123c1f649f18282051400749ef8592106c0a3819a8e7b0ffc201873c93db0b2409a819693d7106c09b819893d3106c09b819a93cf0b240a1819693cb165c21249e386ba10044f0c8cf0b2e109a4efc0a906ba27760c9855d0851276e04c818a93b3064c4e5c55d084923561e389ca919f0a9403a81809033233c40c830b11a9275e0e08244891b123419049d580c2036a4e9c463036d2746274850e939f13a420c8524939b04142bb49c7855e271a4e5c105073123d61f988f49393024c0c2451f8582104428f49c78206060a4e2c26305bd270e27585248a93024c2a449c180c209bc0e949bf87a610d24dec2bb0a39265629c8994811b0d5c2104081811a020400749bb83fa088a4dcc45d05f126de26d811d048926d60e0823e864b0c6c19249b382160e6a4d8c46105ed16662ec851e86e70dcc074455b8ab616624d7c1a7044126b61b883ba934f14e44d349ab88260f2c21a49a986360d424d3c26d05c52696250809503d9268e161825b05b52686161825b05bd267e24082fc933b03b40bf499b844e266614581e8932f044416b499584c6) (ReplayFast.packedGroup 6 0x136c164813512e90cbe20e832e85b7156c1bf4263854e098c16d418b87f2024c0c543d9859a27a21bdc3f913910d260fe82cb14410c2e18587fe865f0b3451e42dd8b2e10a2144c2cb149509de1b18426848f047446c4241880626f211fc413077508ce1378062845f105c1f9843484570f6c16b421d855225620fcc405057a24aa0fbc31714f106ee2008424836f0aec16941a3882e10d2074c4550345037e1a483d880770c6c4b24021807616543c280210e920c443c5403b8ef600843a480df016e16dc3c5803b01d20c643e740e981d20c5c3e040e994fe113419787d48077037c05b85b70f1611c401d850301d2121c18c81ba81d300ec28180df016e16dc3c58471036d037e019878b00760c6418b831104ce172423a81f701be1ef407487c281bf037c49941f78fa21f1c4c1875081bf00bc149828101bd06ee226844f0fb20cbc3e940e98a32145456140df930228040f6403b83a200860e381cb0f16037c010898d01d20a3c144823f0a2e0f9c28a83e9157e0eec0fc84f508f61ed43e4830d0f462af455d803a81d3091c0748ac112f20e341c781bb0f661e8410e876e8377091c074838f071a0c345648281051e088c23d8abf051213ec1e882dd090e16dc05b81bb0f3a1edc5628474837700ec3cd87690eb21e943d4815504220b3c32c403b8076167c23a877081d32afc07483090eda1e7c3d88901016e16dc27c81b78f8a121a074cabf0375008606f878b0396071c0748abf045600840db81bb8f661e843b787bd03ee24020dbc3090f0500861f383e907860084140828f08ca25e417b838d06f60e3c11181b7103e06ec3dd87a70eea1d8c12987dc83770a041478223157e0a2411f81bb0f3a1dac3d9875b0f7208cc1cf80dd09821c6c076868e837706ec3b487a10eb21e94118839f04221c6a0ddc22f03761dcc3a9876f089e084425e8575129506ee0dd839f043b1f2c129875e837708bc39940e981be0f9c1f480e9077a1752074c0df0f16072c0e380e90f0e1e043c987670ef60c4c23689010f0602dc1c685b70f1e113c24340e98086037c3c581c700420a4c1f583e705120a3c1f481bb12aa03a40cd800f016a01bc4c087930e9a1e0c23681f7816e114413b41bb8086071c14780df0f16008414983eb05020f841f4806101a2034c0c4806f001e03a42ea830108d211044a683c5022a08743e284870b6e02dc3a640df81be130c0fb80df12221e2c0e581c70a32145c2868463089611a43d187b50fae1f041178451060606ea0fbc29301be2b0423e802108ca0bdc49381cb12220a0412089ff12be07b40fb4241896e07de48481b681bf071c0e5878b01be07dc56083e707d2090427683b8848300840fb89790b060e3c23b41f78f060c243c240df80420a2414781f70482037c11581610b06052c23b84ef0ada0c3418987bc8adb1f1c18487be89df0f9c14480d1033911de010829305020a3c23282f7071a088c4d281b684572afc0fc8785061a1e8c3da87d7157a00ec55d847683ef07dc3c441f98f920c243e041f78042160c0fc87b30f5a1e840fb87ad0f660a04144828f09f613e427782dd0f9a1f2c06f82cf0ebe088c56341f781722b043de84fb06261f343e382cf01a207dc3a741f9957e145c28a8309061a07e456084f50f3e08ac27c894b15920c0a0fcc4ef08f61104010858301720a4c140828f01be13ec27c8223036e076c56481f90f561ebc4ff895f03d907e655f84870b7615ec0fc856d059e1e5a2b6c79d0f6e2b142b64ac9889a113c3e287d313fe1f62563c2110de112062408228958b1ecc01d879c958711f42554ac18a32145c232844a957f11bc23887a0957b1f544ff87ce8e9b1dec2e4874c8f8b114422787c49577113418141a383c2068a55cc3030b9126f629689bc956f14b451382e50af92ad615c840512412ace054835d13b92ac60908925049a2a02557c28d050e08fa556c03d00c52aae0f081a08bbf177c4de4aa9882626b2489c40312250e5e1fa83969513002c5444aa78b2e108a537c121057a272a4a7c99d129e2862526c9ef0bfd292e12c8a6e946b099c52542df85560b7a07dc0fb1499130601d84c0945b0afc37b45998806166421246ff85760adc37f42a5854a0602085c269021507fe07c81fe8d9f100c20283ff0d9d285e15c8a189337169c213492b8fc2109a465c02905ed119e26a8466905b20b417a44678362119a407c8cb101d206e2018920901f203c495881a809b01340cc45df954e177a489c913084d16662cc85a48227038c0894551857615424b6c05302b9235e1528a2c91a30a7c0c048cb9196234418588d692570c2440a48cb86220c5c4654025804a24aa0ffc37703fd20b60178a349043100c50b481d823a272a3efc0770cd5023e047800e83ff07fc4b640c7855a266a061c45d05e502fe14f829d0ce902ee06380bf104202ec3fd40bf817e030c3ef47e18aba0642063c82d103a031c3f049cb880a272c0c84a35855a00a40168a348c1318243594aa78b26109a270c09309c1182635281f30c11277620282b913b92a96033801d01412a2e15b823694770f7407449d9880a0ae44ec498583e61922494c009147523561fb89888233002c0018118899f133c545421587a204240b840f381e6085451b445f87ee235219dc933036e117c19d44c781ca0a5a101c06b1251))) (q (q (ReplayFast.packedGroup 6 0xc2444e8043116211440b284ef10f2208c0e58873002725cc00981df0ad221d42bd848513f608a4418402f8456066a00dc8b908e2007200bc1610549004645c88b100220e544608017089e00b41c7891d12f226e443c832310e622f40f0820f034215a42b1859d0b7210f424b40178022005c4398979071e22c200bc885002e072400d8800802f005c43a4011802221e200ec59510e90046019889d00620074439802f002220c445c884511620e344608037061a229a01bc0d10396071c2c1888510ea094c42f40338062007443980111062211445885bf090a21d423483b5073a0ebc0e5885f0ae62212018c01d10e6004441888b90f221e4c4008031113a0c644bc8567114e22c41c48327074e0ed2018c801062222e200ec0111062211400c801d1002004c43a88b9062227f444e401d802621d445c80310ac616e44fe801d113900c64bd890f01d2208c0ed88bd067224fa00ec45308de121a008c01110e622e44228019002621d42bc8823003a165444e401d88de114c2e788bd12d603a2008c8b9108a119400e80150022208c40081c710ea172405b85b7006222741a2895f114d007600e8801038e00744008465117221d42e4856f016e151c2db8031113a0d1445389ff0ace257c45e8323104602f4032807c806322e443a847108ca1e443c985bf008611f445f81cb0062121c235844f117a0cac4604031910a21d445c884510be09140aa822d04a61934460838d02d50076232802f117221143c88793003a054c42f88b10632229c1888231113a0eac060401d806221d400dc5950622227200bc8790027004c40088b9003a20c400b80b9019e17344114017803622440098801002e22740118043033e06e4069401d8036224445c801d114e17242bc80c50ae2208c2bd85cf03ea078445e401d917211c4229801d157220c200ec0131002005c44e801b1122008c021819f0372034411981cc8037004c400801d1062015445380d1003a20c400d80131002005c44e8915117200cc4878565016e00e442f8971116100ce0ed81e103be22f441183351549007600b889d00262004021819f037200cc411801d006e02e4069ca0f116100de00d8037114e015618988b8806f004c4008033104600dc1738017113a010c48a84ef01a622fc23a856f0ac603a422c88bd03b60cd430b80a305d2186422f85d4806700dc0098801002e227402a8565016e11d448a88be802722e400983171121004e0198017113a22e400984750b9222fc4c188308027004c2b7856312f603a441185cf1179005e45c8479033e06e4188830d0612200445388911162005c1c08023141e25ec01e8565106202dc0de43819172067c0dc882306220c2440088911162005c00e8331141e1d64542897d07ee0ac41c782d6802f11e406980d1104620c40ef8017037a15bc2b1890f117108162728205048501a6034832912310cb60cc819707b61512118c2f705f20cb4193838107d905360038003029904ae06e823102aa04aa2d1c52d0cc5142e3b8899c872312a41c844898a5e0f44527826109d6129c25484cf0a15023e14d808e889b113424441f7862607da235c46b0b4514c61308766869309641a444158a62105224dc49b14711de604b8a48801b05ec00640c3818620b22e1c3d11365082e12d820a840f170c10388f28b7b291c4e644b7896e109201cc03908ea22fc2de88b48eeb0aec3ba433785460cda3bac52d10351dce1bc898a8ee3155c2d38a1e8edf14bc50a4227844e140c10f44338a6e10ca3b6c40512491dae2c6859305b11da61b480da8ecf04f44a94763854623fa170c41905c11d6e3ad87f110ca056441b475b8eb61f9c0ab88468eb705540a988068eb30024001809e86b7281c0c84353880e0d6c17d83528ea70d8c55a47518246272a3a7ca910aba0b62103c0ad040d1d360ce804514550a9653680070b0501d614f807514ae0a92399c52d0ae90836296820c8cb31064290464585722a040c842db85b605fa106c2bb1041078e106864480fb078c03e4657833a151613c8188882b13ac20a43b580920bfa018c5c90a8a00c21d8c12f0272020a1c2c4050fc2108a195c30105fe111c1da83b106560bdc061800506420e122ddc41909d21482258c259120d11b632c846d00420732236c0210cb21e243cb85010cae1e2c23685950e6511b63cb878b0f1214042dd84fb095e12c423684870b72158c010877d0ef22aac3c647338f0a0c343c3471b80460bd2236c46d08d61f6a32bc6570ef1196e125857c8caf1e04107878e8c8b055432b86450252196a32cc7970a0a1e222ddc02108a6113c3cc44ef81a629d216cc35d05b1023e12884ee8107020c04745b5811616d228dc8550fea054c41c4409800e24f21a5c34b12cd09d60f982d481bf1024289836f084216942ec859b0a3a146c1d0827501bd0b9651382e5036d167e4ad85a68aeb0a6c12882d2836f0a7c0db456d87c20f9c21b41f9824207e213bc40304ed156e1608a1885bf14e416f45518a72258228cc30d0632202a286c537086d13e60308a9889eb14b42a842dd85ba2672277ca1711ca27e222ac311101900ee1b7803a83270d7405482b908aa064a1a6c2fb0699130622a8a16896f0b94169447b859a273a23bc0f11561118e2118597133911562ae842285570aac4ac42a7854e14d416389c486ff) (ReplayFast.packedGroup 6 0x155c33888d100e202d40644195878a0dc420c84e905c214bc32c88f90771027e1ae80630056027c1e6819b032a10a42d38557156619c446d86af01da190a108cab30da1066e20f846d083213a429789cf0f2a00c42908279050a0db425681e903da22ec4bc83290666224c1d38309113d05161b683230942051204fc1db013e0c8c25081451141065628b81098e9e1b1204fc41f0999026e1de83b902760eb2044c3c5032a2502015c08906e2106c0bc8063078a00ac09b816312760424276898d06020024001809b083e0db404f80ba81370fd41cb81948057018c1e282a506e2106c0bc846d05ba0fd41cb83ed063e28f413c8285032a25044f882f1013600ac1cc4195878a13b418140cb8806177a044c35d0422113421485ab0a96107c1b6846d0942106c0bc8089014e02cc2488497032a066c13c81e903da25e403883290666032c1d3805106150656248841b075e06542c18a47061625e40f5444d883e08441b684a10646076c0a2c8b3028322b425788ab115e11342c385b908d5022620d8199033a05040a28279050a23a4044421180c611d41e68115006220fc2808505114a21fc10886f482c704dc20d816285bb0dc41e289f508fa147431085ed0c5e18041af82dc8a3b1bfc28e84030a3e0a7c29387630bd617bc125835f142606f2293c5e90c3e093c55b451f8bfa178c2ff825105362ada28ec5f50c0e1d8c313447d86e20f144fa847d06ca145c2018a2d084e16942d485d90aa6147426d8941023a147c33184630e45147e342868d0c7e09344b645178cca1c9416e869688fb1bfc23e840306ca109c2d385b10aae150c28b8a610e19145e32087330d1511f637f836508fa1434169829f0d4514362c68593085111d61b288a0861711d428683090615143644c83170ff111d6443888d06221fda044c4750112003a27bca0d0c0617c40768622891f0d5c31a406380c614bc291841f06da0d644544321891e01b419044ef834e237a272c5950a61134615d85a50b6228a42a181bc899b0db4450406380c6186a0a3c259028d13261ee896e83df06c426481ee88eb11d400744c585761cca111c4f709fa088a10bc021042d115640c81f708aa232223ec47d0cc2092c32f41b3836607aa24dc4d90a0d0dd61ba83bc88fb093c128871e872f27cc24d430386e2133c18182ef072d11d62e985d080df0f7c037440f8536196a03ec08508e9018e0318ab30e7e018c55980630582148c20788e30b4a09dc39b406380fa1adc38c870508fa29dc03186f488fb1c14031841b0dea094c24b81a704ce11f2031c52305360aec20180630ca2094425b4063857609dc2d885430aea194a01ec0630b0600f40cc4497850a01142e942e985d2222203ec07d0d6d121e1b883f50b8512161ab863688fb1de447e40498092003a03ec3cd047627ac09b841b04de29a40b78aa101ee003c033807d07ba0eec4c683bc88f3002c001811688eb025c00744718a9e00020adc0f102b5039e26280e688df09bc54b402f825a03dc017446993a61442232c2b71241117e151818084770ac411d42df84da0b7a21fc53d087d116625084ba88a7145c486445183aa239a227c2a9134510f607680ef0e51027604e8a62882307cc05b43b5849e28fa1d5c1f306ba02da1c6c12107090e2616480c500ce16ba032c3f300c90e0629a896086ef01ec1a3c59701190d1614288ea836b06d45284339834e270219bc11d05c10cd623082f2865b133c284432b87a209a426b8510860713b4271844a8133096c4964087810e02640074283830e09e44f44207859a081a07dc187139a09ec13c808b00fe03ea099c37b01260fe454f80f70265015e08181ff138e16d409d805702d100e601c89eb020203dc0f84039826e27a44f58039050609e405782d7147616d2173c53912050a96274876e84a70ddc0a080fd0bb508ce075818a845b12a42dd422b825e04e42da40fb81f607c44ae8196845307c419641c986ae108a099c18904f207c40cb8657026607244ae41f1815e07c2109c9ed03c207c20fac105030e2a7c0fa420f83e60ae452d82d483eb273413d808701f62574007827907a229740cb40cf83c20b241fb8197033a04fc1f285b5019e07320f0c0af13cd077e2958960839b043c2bb41c987ca033a0d1c0af034506fe01189b8837b14b416940658a6e01920d5c51f068e28220d2c31d0895068e056810f06f5068623683ec82cb0bf417f844100060bda0b1c93b077613b4114414783fa051a00dc3f10035042620d89ac81d306ac0e940d384ee03462cb8336819f16d44ab806e818b105c473819a8183134422540bd826a27b40b380ad015e042205bc29d0ee901f6158818880cb0f4c0d14055842613340d240398306061413c83db033500de15784e08067104c1e4843280271764471841100260642018c35d115100761d483ec8037105c1b3850c802726dc4c94011917200444488309113a006c228830311720044448831710020c2444e801310e62454458801d075e217c01c81c710e9007645c801111220c5c40083090baa2272009c031110a004444888b90612227400d88b1062e2004009816102c6217c42285270aca02dc0df801c8027004444888b90626229c184889d062e200402184ef104621e445c801111220c2444e8451002500c645c801111220c5c4008313114e)) (q (ReplayFast.packedGroup 6 0x19bc3b6868e812314d44c3406982860244088807b02b610740bc85150a5e017450e84d5093e06c418184670976031c03483870185056e03d802b029606bc37b81250a5e2182088c2a700f502460a1807b0056053c08882b103860ffc21285a90aa602443148621024a29bc0ad860d0c620b3420e874c8123024403741c3822218e40d7809181220ac44a488d5029a0ca20d7c35703f104460d78110829f087403d41438e0a050c156807b04aa29ca088c3230221050e03d8143089e1854275852f029e26220a1c143089e06be1ff8425035b169c2ab86f1133a19ea0a1c07b0056050a0c2c52f1385050e17985a70aae044415489a082231a4c4ce8720818304442ba407b8e3200ac1dc81eb00f603040a1836308221b520a1c3630e2a032c26e86fd0e2a0d8c08f81fd0196136c12c8a550d6e07f40d782af02ee0b241c581d7120e04fc0a185d308a6070c22540c1877201ec13b85a70aae2984340407b8c360ee451385b10a86030408681eb077203041e0807b144e16c42a1820d09b60e9c1e2829d037a09240fe86b7035a06121e2c0c10da901ee51385a70aae1b5403d868084a711441c540c183d60ee40158715018207b610681b789ba1bf2060c61b03fa1c5410684db074e030412c81af0d6e06161c5813f03e20612060c1fd144e16c42a1820d09b60ab40db82490d6e05e41648a55120e075c0e180c1135d06de0db8680835301c40d441eb8772289c2d88543098a1bd20eac4250b4e155c129409981321a420d4c1ed03d60a2c0ea81a911ce090a1e0c02b0e2907e636181f90e590efe37984630cfd0616164819d032e0f6c0c240df86ae137406f418583c2033c09f85b50b42035400f8184877324bc38243b587aa22ca1adc55700f61b8a1a3c5a706b60d1a1d7c5250d210e9e1608750872f0ae41da421b853e101415c8425096e086c4e5436d853a0ed218fc3b7075e141a126c36d0dd9056e126815a811b100418f808c871b07cc14e875286db14b437143658d8a14b4368425384a61a521afc40508ed0d6e2d285a711c6155c492899d00f61b5a1a3c557133a01ec353433380f60d5c553432b86be0e12192c32510490ca64988182864b01e43ef432388020d1a18fc5a503b717040ed402b925e00aa181c49f14810bce200808c85db23840ed421b82aa167a065c52d019506f615d81bc83b70d5c0ed42178436085a175c3f3137d0b96297832a818b0b2406242e38a5a0b9204fc2b9013d0b860a08714845b14bc11641e585720d6a095c1e50ef1047e20584c082230aec15c86b880570d6401540dd86ba121203fc29f096d01ce127807e80df1b14537872e805701bc015852b0e0a14b432986b70e320ae4279838d0df901662008422805701bc1ce82e10e0a016432986b7080a0ae421385b10a8615d438c86f50e1a044406584f50572101421385a511c6064408f89dd006a24942d3839d0e2200ac36a84730a2616140ba831b0156129429d84bf09be0b8c2e58325092a16ca02cc0590d6e101415c84270b4a169c2d888e30aae150c0c882eb0d01016632a864305721014328863d0196109c4ee85a50b4e16c447185570a86064446d88d1036e037401a812b002a01cc238402b80b200aa175c29f11b605544fc42e385da0bac21f42e185c20b8c20282b9084e16942d888e30a86064408e8653144615d4178c6fd06921bd2171c06f0d6d0b86037864f0d66101421385a511c6249416e86f68003153400042dd8a5e13ca142c9250d89094e03d899d0db101be382806f0a5614b423d871880df1c34382806f054a194c200808d0b62150c38c810d05761ccc0a386f4821b1b5437e829d0ad501be382810d005601bc4f782a50dfe194c28685750de908a603d86d4821b0a943298681080202342d885430b4e155c4ce87190dea06dc12781470df901fe14f857c80df106c129806f011601fc0f889f1033101be20d8253021a08a44f881f100dd0436157810d030501be0ce828500de195a135c1f30da9080610084d50895084627e8505077d076e20089a883370f6c1e0419382ae1f8a0a2c75914e90506015853905c609ac015c02b0c3503261378a9a805700ac38240638a5a1c62015c02b0a5a1c64015852b08f61adc018c405032500ae03186330056018c0a080c9005600c20a0c0b5021220ca015c02b00c61852015c02b0282051425084d7133105160a0835d083e0f14266414180c618cc0a284a1064600ac0ed8365028214044cc4141828222820a2c35d083e00ac061836d1112228c18488950b2a28d2084c0a90d650326250802b0836299c2778285148d018e031861a81870bcc23080c28063107c1b68030813f0aec15b86c080c7018c16c85a70aae23440388a6100562994386406380c61a02015c02b0c660d64031802b013e101421385a511c6236408e85b10a86169c2ab82b901920a6c2ba89f9049217ec46d80eb021205ac2f940c9823a17f414f88db13f203ac084824902aa05ac2f4409f80c600ac312809f0802109c2d385b10aae150c46d899d081e03ac08480c90bca182c1308a0a82130f141e684f68193103c2ab8a3701920dc44fa862c819313dc315813709ca254204fc5fd0bee100421385b10a86103c526402b86ba027c1e2841f00c600ac0ed819502120514064410982121cfa064c19504222acc20184270b4e) (ReplayFast.packedGroup 6 0x1852066c9a70e09009601282630de900960128704808b2524096841d059a0114479851502f20e04299892304da046c10a832107f629c2045c369019901ce04581a301fe065c53680d6805f05e411d82b1005e23b4541849703060a5c03980e081e3124455640d985f6234a012c0250de90336049837b040e007c06d409d856601aa04ac94911e602b44ae805b025a0b3420e804501061da2038c369012a275201bc59308490096012803700e2021c06687150e3203c40f6409784521c32043c00d0ca50216292864c80e302140154037804a02740428071019a09a401b867f0d0614b404b85dd0a7e03c401b8679010e103433e407180e20336166841d019901c614f836900c606ec2d38557030201c44ea409d804a027401b8680813b0094080809d06d2018c08380d90376169c2ab88db01df1c44077865281b30964031829f09ae06ec2d385570302236c03880eb044a0364085865281b30b2438c820d09b612c40e380d88217029c03181bb0b4e155c46d85a50b361c6438a840305c60bec1ac815507460f5c1a741078dfe018c14f81bb0b62150c0834101854a018c0a381bb0dfe0a7c2d385b10aae150c46d82d301d6009c08086f901de1932083c2d30dfa0406127865281e327b412b813503c20492066c8f31292011405680f112ba017413481b4813b0da402e852f093a12ea04bc24106fe0eba043c26907a201844774085879a043c083810f026e016c0b44075929204b447983d9083a14540bc83f903ea0cbc03683ed06f201ce222805c804b01cc37a802500ea14b4042871880eb0094134807505c2021415682690d021c6414f82bb034e042c388836f104205740db402584d2021c29687190c361b5402e81f309aa0d7447980a7004a033434040878c361b5414e81f3010e1c641528a930e2a1bf41ff835d08c9021e0f982bb05aa162c2c685570b26233c13b868106861c32042c41d04d2017426a8a8303dd01d608189c71462025c04283db12ba06645468166804b0d0c01289c6804f135c01340738ca6186c0398a9300c61bd40068a93059209640fe871905760b642d285a70bb2155c12084db12ea26d409f835d00ea1c4453e84110d021b540438a6480eb265c26b8681029e01d436a40738c3601cc296806f0e3101ce37a800d0dfa0b642d88543021a01cc34081a7013901661ae8058814b0da422c406b82f2145416680a5142a23cc035894881ef018409a816701ee040410941a593ee06920d8c369012627520d7c2cb09d60984097c12f1529069619f890b05de06920d6c1d905660a5a035c06b098d043e4f581ff03e1004e471810f002628240e080a701061744007416b80c2059a0b1c06111e105760fe8963044203ac26582da82b7058c4f54125815a01840788166817b018412e80bc821f0a2c1a240f987a22734082822b02d503d64e3822b069103c607c8107001d000600080f481db101c18d83550699033e0ae831910b902360468422818f0d641c240c38a6610ea02ac45700a9028e09281230d790246048868701e21a62048c0ed01de1c9a03dc52f018501a615f84dd10410036386800d0056024403d83570a560294251871507fe01a4211407b80f600ac1ab8715023e1ada048c00d00c601ea046c3a50b4901ee006852b00f602340ad802b014a128c47980a70e760ffc0ed8090811b00ac03d808d05561c0c05182ab019d028e1558703149e128c1ff831b06ae108c2d285c10699023603d80a3011a0a9c01580c7019f0ffc1ab84230b4a238c14286f6818f1b0c3968121057a0caa046c0a3005602341ab83ff0846169447186b707fe249437784630cf102361ab808c814701ec006852b0056107c05180c389d6293c12c84a70952030a051c0a3080206b40e440a38a56031a046c401077d01ee03d808d01461c12045c1e1019e02b451581cd021e09ec04585b511ce0dca051c1df00190236015800d02b6023439d407b80f60034015815b0e7a028a0adc2c30019028e12683330d2901ee006807b01461c120a7c2ad02f20b2412c81fd13762a1c11081d714aa085c5198252814714ac162407b805601ec38a408d86ca1cfc09182c1065501ee01586cf011a1b44091835700f5023604680918b4a0722046c8e30ab61ada03dc38505821c62034c5a50b820bb2006c02b00f60034046852f142a29ac26d871507fe10942d285b10afe150c03486fc811b0034015871507fe10942d288e3142e1ada034c24f056e049411c856a801b01ec0068069017201be29785c680d3003403483c106c60ffc21185a511c6063c362406980561c541b183ff08461694471814f00f60b1c29a82e70172028c0c78324801b01a403d802b011a0244006873b02b60abc39d83ff084a16942e0841d059a18cc479804506360d5c05380ad06a2071425181830a520294045887704450036048808d00d201ec28a802b035e0abc03782cb06920a240258149001a293a0d7c73b02b70ffc21285a706b61a52088c1250246182a048c111011b023438282ab00f50236034802b0122056c03d88f3014e107451284a301190246034802b0122056e39d83ff03a90246034807b005602420a1c43d0d1203c434e409181220ffc2128143068e1a445378670828714d4063c41f04b6082c2758a4f08fe129c061c32d07aa143a048c40101220bcc2d2834711c6)))) (q (q (ReplayFast.packedGroup 6 0x37406f805b86b2016a06fcab30c750376559862480b705cc21385a70b62155c2a188db00b6234206cc0d113c6001c03a860e81a3001c03a80d10bf219ac3a7867681a301d4068820f00ea1812068c0070bee0eac33940bf8d56278c306407580ea1c1205ec5b10a86103c24486a880ff24cc4e0407580ea02dc34083d100fd02de00386b681670d6406c407580ea1a0400080b30e2101fe14f82b9080a01fc4e58425049204742d3855702fe03ac030816c816710144f28a36812b092c05f40898d6a0b743584075800e01d43388067037501d600380748107001c3384075812e1aea033c0390b4d011647185d9035500e62ab8a370d95001e022800700720f44136806680730114166841d0072001c2de8039008a025c1598007010602cc03a876e810723cc0224075859a14540bc848904062872033c05d0a5e2a3a022c0670106001c0338715083604dc4a1828300ea01141ae84db09e2032c48982bf01de1b7a041ca2f0e2901d601c807500ce1c5400380dd0506022420080830ced02260338715000e0a0c05b89e30d4501d600380670e2a04dc0bc83f506e2106c0448499063a0a42033c09500ea001c01c89cd150a061c13c80bd07c60674033893f04de085205ec3d1020a0fdc49c839909a6232a05bc0390c75025600381f500e9020e04b86130dce1b74068842680eb1b544d3804506ba011403a83ff13c21a5415d850d04e901d61ff89e10d45016e1508513057602dc0ee81bc808b186c01cc075129223cc056895d00b6001c01c80fb012e107c04180450215020e04a807480730f1c01c407580ea001c1e881070df901d605e808300ea037c086802504960584375407580ea02f40418025021a043c38a8a2f0e09043e15f824b02c2235c385410d800e03ec34040838dda020c003810d004a01d415b824b11ae1d0a086c0fb0d4502f638c80250a4a17842a1840f019901d600380bd00e9037e3758a2f0dc501d601281330e321bf434089a70e0a092c0b0814f0e2900e61b8815a800f1c4401c83d90e2a0ffc0038039129223cc03a811d014e04343864075826601d201cc0070e3200e406f82df0e09037e201809705761b6c30d826b123d00e601c80df134e1ce2041c9a70e7d00e600380df00721d1404180250dfe1c4c37c852509ba07ec12585dd0b0208dc07bc1b909f1037e00380df00721c5206fc08302661bf438c80df0e19020e13080f6800f020c00386d30c32278c33e4083821e0a94041410f8e2a287c2d385570d0228dc0124083828e020c08789e30dd1043e04180070c31020e00381470106009451b85570b4e287c38a8a2f05b218ca041c147000e009451b85570b4e289c0128a370aae169c16c861c800f043c041800711e602b44a4895d00b60f6408d8095023d046e0128a45012a1b4c37c813f0e11043e34f8083800e23cc056894912ba016c01283d9148a107c0418a370aae162c2d38a1f024a0254179811a8107001c1ec86a1000e0254087400782ba051c09388ed07fa025c369800706ee1c22003c8ed07ca0f6c13083690106001c19d89c0810723b41f283db026a0784109808300b6251419e415d824e051c4d3815d0e020094389816104961be20b0c40313d20ad403f415d804a1c0438787130df2053e29288dd081d051e093867c827f0adc12588d6824f1a040128a370aae169c0dd4125881e1bea08fc41f008a1ce208dc0450e69043e2008949023a23cc053869b021b0d5c18d84210b4a17042cd835114be23ea085c2b30a5e01aa083c13502c5040e35f86d10a4a1b32080c81d02cd03fe3a786e481eb2acc3a7869681df278c34640cf94b218b205fc12903c902ae0b08948812f082400040358b4619a2018c1550325004e1ac842280031bd400989a70001005615e81290709000600a80010672004a000c0150026009400083d114360184132811d0d6e1c1434088d90abe238c2ab85a5012e121c38a8a1f05ca018a000c013004a1adc38282b9000214ac03180310e2a00d4178811d018d00d609480c6806309a411680350b76129c1004001804a004c01886b7002a1c1415c80bf0e2210140ba80010e32144c05580cf0e2a03861b789d906961662067c269079a13c409e806114f62702055c4050dfa13442124001802609a429780010e2a015e1e689d0806b0f345084031802a004c01283430d6e1c1438682b900621c5401a806301ea1bf4094832a806b005400980250d6e1c1415c810304d2272c08e816a80630f3402b4015804a1adc30d80310e09000615c84050026054421289d9139616942d3811d006a049c094859b0aae1bf40fe82570596090c05580cf06de1c4450d868111b6234400a8000819f136c17d83a080b30ae44ef861a8027004c37a402780b2063a009c995004a004c329802700f7018c3824027883e01ec38286b70dfa0034090824f0eda157c2b085570aa60384340829f02fe03ac07780270e2a052c067811e81c31adc382841f00f61bf43b688e30b12093c09082b9080a003415785230daa0b4432282330c35004e329802500261adc382821b0d01004e00685230d6e1014006842501fe1c1407082590b62150c2d282b913b60abc38c86d504ea186c0c580fd002503fe20f800d0d6e01ec29187050572101436a836d0df9038653786fc80f714bc279807a80b3157402c40d78212) (q (ReplayFast.packedGroup 6 0x5401b80390aea162c2c685570b26267433884050025011e01b81510186011c03182a505ba065402a40478a5e005401b8151018601bc02b4037806e005402382a500de01a43334047806e0054003805d1526011c0644037802a020435b80150a5e02d4419802f8152186a015c02f002a00ac03a808b00b2005401c85750b1a164c2008012805f0054040802b805e00ac02c801500c2001c01b86ad0c8e183c0f982510ed609c201bc015000e101401b864b041e17ca030c02b00b2148c17086b707fe0054006829b04122acc04485f2806f0a6c128808f03ca0cdc38a402b8412005401b841909d20504015800707f214bc2dd89cf04f2164416b84791262045c07183ad078500de2978015006e001c00a841f076900de02c87150a460ffc14d8015006e00e421385a50b62238c2a1840f05a6092435b852f019e064416584eb149e04740304063802a030c034873a805f00bc037405981861c12017c2cd083a082428a8015005e001a02bc0b501ae20ca01fc25d025e01f409c89d6805700540158141000d00e615c86b6806b00542a48074802b000400a82c300f5009e01f8148802b0b0c00a803500de00d402b863300ae005401c82dd0e2a1b140138662807300d405a80570212005436286630e5e00e40908827032a052a02bc0350c3600d402c80b500ae20a4167825f1055016601a8015016a015c0318141032a20a4304898503e60162031c01500ae1c540a588270ca6048c35b405781521ada00ac52b04de015c00a8a93008e09bc03180ab03a1018e02e8a9b041211a200ac705006a1c5400a8a4f0946186c35b80a914b215041a94015806a1c5430d86b70dfa0d7400a403786ba123a01ac92f00f6000401b852b006a11ec16e81950d6e194c37e835f0e210166374835f0dc1015636280398e5e1ce41af8662806f000401b8705006a0b740ca86fd0d021c440fd824b00b2067c4e04035806a1c5201bc0350a561c541e68039139e09e420c8131027616d40c483dd00cd00d6497870500c600dc01a80550e0a0ae43298681129e000202ac0350a56025c03580a50566015435b406b806e021a02ac0a500d500de01b8369006a14ac038805504c20b2c244818509d60e441ed83e50a1201cc1d8833d068227dc521807e80e725d410284d913ee11840cd405580aa0ffc03988e30b4a004a038c36900e101ce2ac86fc80c3142412282050486122c13d828b043207a201bc061031a0ffc1ac803680c314ac01a80558d6e00940308209013900d6046809b013e152401a8369073a024c039836500aa048c06340938136025c04f8369073a107c1ea839d0a56024a04fc08d001a026c49780348137033404680628127029c059408d811a0da4049852b013e138413d827904fa026c24984cf122e0692053c2fd133e1124220849a813f0e7420f809f07aa023404b83690a5613841bd827908f2026c18280b2813f06c4046409b89ce09ca046c359011a0ffc01bc4230b4a238c2e086b70ab21c3401b86fc811b0ffc2958a1d1292285447984a3023a136c053835901190266034800080e7138413c837b012601ca034c08100ea01a404c82ab01161c1404786b68133020428586808077094414d803a80d31c6403480750a920204382807509c20a64128803a80d30204285809b0d2a1a8c0348098813702042858251053600ec3514095925203940d6408180b6194a03ac05b010d01c6250852f0975019e27483cd013616ea030c05d11e6252405780ad093e04b44ae80810365016e003806109f211bc13780e900e2165417b830a80b30a8c079405585720162006c1510019006600c8054800f269c38280070da900de52784a301d9001e05b800700b60e3430d400780b600dc00383cd080a0d5c21385a511c6091c01c4007806e001c1e68038800f016c04b8007006e1aec08e813d05e6001c2d2857f0d7e0adc0fd824b01ee08d201dc40300cd00de38a80b700b60e342028037007601d414e8097012a02262448088812b0a7420280bd0002025437e40898112189203ac0b700761c5404b82b9080a0a744ec8935139612dc05381f30252092430d86fd00c213e40d7810101aa07044bf405b80b61c3201dc03b000e016c10786d1057609d42c6859304ee1b2201dc61b007601d40038037017a027c08286cf07a20a744e584b7023a25a203ac037000e025c05f403b800e1b3c02d80b70e2a01d438c87110a2605d401d8a1e80eb1d0c03a8740817f02f436886cd0d76040c35f85dd03f6092c26e858101ee2a2a05ec26101f1016e38286d5016e083c02d4089812a18b202dc05b0c35020e2c68593037501d628982b9080a05d40704067857612da02dc1b1006f00dc382405985821c1a01cc061154500de02c8037014e276201bc68100b6000400380390802122401b840f0d6100e601c858b0b4e103c50f808880b7016c00386a480b71a0402d8000806f00dc2c6405b800e100402d86b880b3001c03a80d100b2019c05f80d90c65019e30080d90cd9016603a805901060344003807501be019c00380eb13c602f416c406781d6019c16c40eb812e278c35340df800e183a041c0d100ea020c30280d98152294a068c00700ea034406c80bf0c66278c07f40458aaa155c022899a81b3180407a866c81a3001c03a80d10d4a2acc30840d181a2036403a8097080a) (ReplayFast.packedGroup 6 0x11c03980a50052008c016808d016202ec2f940a58156008400a404b8186011c204802112f2030c02380f70b06073a013c021014a02ac00a4025804225e40618047128e00940bc814b04fe0a3410f87650eaa1ddc0f1877e804b05ec0bc802112f2030c0238025004e052402581ce804b035c0238947050e0a340108aaf048613ec24180e7140a009432940e780060be44dc82f5088612ac05e84b280e7030c010807280330df400c406b80d61ffa046c0e7011903de204814b047a163c28440e781ce1d6c0a98159061e218a077c7f3061a1fc2073c08d01de1d6c0aa87f3061a1fba046c08d01ce213c187885080cb0e4c032850881cf023407383191095021600d82f480eb01d404283170632219a043c07d0632021a07ac30f062221ba079c7ff061a1fe2077c807100a0c3440440b7817e02da076c39f102503ae02180ea80c3025c03040eb812e03a62e284b881c7001c04880c912ee00b41c78331064e08c4049844501d2038c063837881d300b407185a1022501ce17f82fd088201ca046c08d0fcd039e188830d0fcd03961d4809281c3210c41e83091075037e12f814c81b31ff445583171115024e04983ed0166001e1408006808b011432940758fe21fb418987f280d71ff4188889680cf0e540b8405f8196031c06c806b00be031c17b82f500ea019a035c26f018e02ac035850f076e01b204fc0ab0171019e06f837102be019a000c09f0001025604a80008127024c000405980b20002035c06b000101a6034800081bf2aa4000407180e20002033c06700010126024800080c7018c00040338066000202dc05b0001015602a800081bb0bac00040db87120002062c0c50001006e00d800081b310cc00040d7882a000206ac22f0001034e2d7800081a3264400040cf8bae0002066c5ad0001032e2098000819310ac00040c787960002061c3c9000103061f78000817f105c00040bd86ce000205cc439000102de21b8000816710d400040af88620002048c42d0001011e1e9800080430f3c000401380020f9c1f08007086a0fac14a83e90125001e0038013015e008400083d3079e04541e4836706d61c6c2ea84f70ec21d74184875e804300040578013000e0f4c1e7811500420a4c05c83670ca605140f38757008e0242057c001015e0f4c32980530e9102be0008013000e0f4c1e7811506d613dc3ab4047808e1d2a009c001000e0084147822706d600041e983cf151200044aa83c906ce25dc059400780020a4c1f0818905ae001c47a899701fa0f24009836706d602bc5428a9d01670bfc18540af84ce04ac277400780020f3c00083e105ae025c003847907920bfc1f0818900260b5c04b800708f2255418540ad800211b4295856c815714dc00040a580460292054c88102ae216a053c1190601029601480da81472a244aa409f879601aa04ec8590137217418488568133159c0e9409786d6000204ac3f11209024e295842f0341023e3fb83130ffd02363f4830d0fc9022e41f884306321f8a044c08b01120c5418988088117230c4038317118d022640183191189021e18a888c810b21bc18a886880fb01f43fd408392fa1c6c06d407f80fe020c44683071131020e189830d110d020643e887b0612220a03fc89511120c24451407d91460c5c444406183a2074c027806080f7223c44d8309116d01261f78371135a01241f640798fd60e7c3fc407785f6205203ac4410b7d01ce00182f880e313244d5406d80da22aa037c8ab0e3601b644b8309111501ae4d583dd0992263411f406988260eec10883dd0869019e1f7839a80b70f7c02d40658766039a031c3f30b5a007c2d0402f805e1ada030c979006d01762718374806305a40184015802a0be2024c06d009100e617e8449088e0bfc004800b0ee500c601c86528057146c018802a80b70f9421a4059879605a202bc85902a620f201dc03b01461cc202ac1150706263a023c07700f219d201bc03708aa07dc28c40459406009201fc85d02a6210a01dc0a302421b1a01cc8410ffa054c42d403788aa00dc18a8307102d00de408830f119900d6133850e8057146c3f58159106900963aa874702a61d9200ac45d0975004e198897c801b09bc2884007800e0194000400780021adc1e980b5005e20ba000c717000e000401280150026100c00689e51339003634080010aa2004c0038001004a005401d8704800f00343298015000e016c170400d801a00541ff8099005600d44d386550c7a179c4f1835d084e19242d285d9089e021201ac0010aa200ae3298013005600540008099004a001c382814f006a128430d8681002a001c00080250dfa0b2409a826106ba0b6406585a709b6155c121845f04f606a201ac001004a005430d868101a61c32015c0130ca61c1400a8001004a053c00382b10dfa083416488ed09b60f6c01f818880031adc0098001080a005401c80370d0200ac01c8001002a003401a8083018100d601a870480730054040802b80561ada01bc045133900ae00a861b0e9e004e38c800d812e0034012800d0d7600ac00a8013013201d402d800d0186101429780a5126e1974395839705ba1c72009c00d002600ae00680c30e45004e35d801501b9003601b800d0a5e05440158209018614540098179059a28741528a9300de28544a484a7014a0252009c0470056))) (q (q (ReplayFast.packedGroup 5 0x33c48d848101e2124402483bd022600c2007c00b017e260c02683ac801b0a04009400b812e00bc04b80b5000620ba002c44911ee0172000c003000202ac002826f0a1e14444cf8067101d001613780ab000a02f4288800b004626c2005c0010baa01b2004c0ab0a1e244404c880e8003017c00080330156031c06580d1001a09bc19a850f1222203a000c0ab0002031c0b780ab04d2032c06e80c701a201a4038805909da029a003c0030171001604f80038186000c00380050a0a0024007804301d100260048003800e001428280210016000c03980f3061e0c6444c4003808e194c01080050a0a001c0058003005a0052005c1bf0975000e003808b000e001428284bb004226e400c8003000e001427f80c3002e00440a182ff0015006600280c3008e037a008c021005226e2005c0110016054c076401784ce0012007c07d010e023a005c01d0049002603f80078186011c01080c90122001c00485d5017a0bfc001803902fa05dc0bd80451512003a004c097008e0024005830b128e038a005c005008e0084133800a8013001427f80110a06030c0108009002e072c38a80bd0e3601ec07084bd00320e7c04d401990e2006444340178012001427f80110186011c38a80790ca6015c188803e8013025c0618047004200241858017012203240a6814b05f20bd40bc8445064e039200bc25f0009002600280c304be005a002c005017a0022005c47912a90026061801b001200dc02781d08013006c06185d500fd001600d80c3008e194c002800b0012007c04885d50112055c04787fa803f001406185d5004e032400f800b0012001402386530186008401c877f02ae1d1a013c0ab016e02ac0058009018600140238653003600844cf804f048a00ec01380eb00c1009e38a812302221b2c1b082e8803f001c056400b89860012004c0050036030c010800900ea032404880070eca00e2004c00501861752002c027000a011c329801b0616020400480e102aa0272004c097008e00844aa80a3003e0024005804108f2018c51a80a0800b006c013830b015e025c06180470b06001420481790056246424684b48057001c04880c9015e030c01080650125009e00d807e804b03bc3f7401d81ea21b418c886a8037009406180470042006c0718027003a02f4329871b0055007600380910192102417c82f5088a0c9c00e4027808e006c04b80c9004e008c01e4027804225e40e9401b808e030c013804b017e006c041814d09220662041c021010a009a025c0270036008402582c90922034a025c9b905ea031406d80948037009c010801b010500a6014802d0199009e01380ab0096) (ReplayFast.packedGroup 2 0x141c188891110990016002800f8006002c05580d4800b000c05e8005001e17540b280d8801f02f400287150006002c05f800f018202ac059400f80de01da002c003001602fc05e80ab01a20014037800300d60016055800b017e0344002800f00220c7c25a8911006a116a008c00d001602fc0bc8001012e)) (q (ReplayFast.packedGroup 1 0x194c0288267001202a2005c00b017e00340078001017a194c002805300a205e404b80ab01a2016c02a84f70062004419a8853062e2122008c0ab10a6) (ReplayFast.packedGroup 0 0x558007000602f4002800b0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14780 : (runProg 6 (evenMask 217) (s14780,get4 s14780 0) p14780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h16 h20 h23 h39 h44 h46 h62 h80 h87 h88 h100 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4413 u23 23) u62 62) u87 87) u126 126)
  have u81 := (R (R (R (R Z4414 u23 23) u62 62) u87 87) u126 126)
  have u33 := (R (R (R (R Z4415 u23 23) u62 62) u87 87) u126 126)
  have u97 := (R (R (R (R Z4416 u23 23) u62 62) u87 87) u126 126)
  have u84 := (R (R (R (R (R Z5338 u20 20) u23 23) u62 62) u87 87) u126 126)
  have u36 := (R (R (R (R (R Z5549 u23 23) u62 62) u87 87) u100 100) u126 126)
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have good : Claims4 f s14780 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z6791 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R u93 Z1287 93),(R u45 (R u39 Z2384 39) 45),Z4757⟩,⟨⟨Z276,(R (R (R Z7437 u16 16) u44 44) u80 80),Z276,Z276⟩,(R u93 Z1488 93),(R u113 Z2615 113),(R (R (R (R Z5113 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z496,(R (R (R Z1814 u97 97) u100 100) u103 103),(R u124 Z3090 124),(R (R Z5535 u23 23) u87 87)⟩,⟨(R (R Z695 u16 16) u46 46),Z2164,Z3575,(R (R Z6308 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6938 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1355,(R (R Z2456 u44 44) u46 46),Z4827⟩,⟨⟨Z296,(R (R (R Z7461 u16 16) u44 44) u80 80),Z296,Z296⟩,(R u29 Z1505 29),(R u120 Z2776 120),(R (R Z5181 u62 62) u126 126)⟩,⟨Z518,(R (R Z1920 u97 97) u103 103),Z3258,Z5602⟩,⟨(R (R Z905 u17 17) u20 20),(R Z2210 u44 44),Z3735,Z6416⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1408,(R u113 Z2506 113),(R (R Z4919 u62 62) u126 126)⟩,⟨⟨Z359,(R (R Z7486 u16 16) u80 80),Z359,Z359⟩,(R u29 Z1569 29),(R u113 Z2927 113),Z5257⟩,⟨Z551,Z1974,Z3335,(R (R Z5800 u62 62) u126 126)⟩,⟨(R u84 Z970 84),Z2240,Z3813,(R Z6544 u44 44)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z7306 u16 16) u80 80),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u124 Z1449 124),(R u113 Z2556 113),Z5001⟩,⟨(R u65 Z440 65),(R (R Z1656 u80 80) u88 88),(R u124 Z3026 124),(R (R Z5452 u62 62) u126 126)⟩,⟨Z600,(R u36 Z2043 36),Z3463,(R Z6212 u116 116)⟩,⟨Z1108,(R u109 Z2316 109),Z3886,(R (R Z6733 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6833 u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1307,(R u45 Z2394 45),(R (R Z4770 u23 23) u87 87)⟩,⟨⟨Z283,(R (R Z7445 u16 16) u80 80),Z283,Z283⟩,(R u93 Z1492 93),(R u49 Z2682 49),Z5121⟩,⟨Z500,(R u36 Z1821 36),(R u124 (R Z3100 u116 116) 124),(R (R Z5552 u23 23) u87 87)⟩,⟨(R Z721 u80 80),Z2173,Z3614,(R (R (R Z6324 u16 16) u44 44) u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1359,(R (R (R Z2461 u16 16) u44 44) u46 46),Z4838⟩,⟨⟨(R u39 Z309 39),(R (R Z7467 u16 16) u80 80),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u93 Z1528 93),(R u120 Z2818 120),Z5210⟩,⟨Z531,Z1954,Z3263,Z5632⟩,⟨(R u84 Z921 84),Z2219,Z3760,Z6448⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7250 u44 44),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1413,(R u113 Z2512 113),(R (R Z4952 u23 23) u87 87)⟩,⟨⟨Z369,Z7733,Z369,Z369⟩,(R u93 Z1591 93),Z2942,(R (R Z5283 u62 62) u126 126)⟩,⟨Z560,(R u39 Z1989 39),Z3393,(R (R Z5972 u16 16) u80 80)⟩,⟨(R u84 Z1023 84),(R u124 Z2274 124),Z3849,(R Z6576 u44 44)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7356 u116 116),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u124 Z1455 124),Z2575,(R (R Z5056 u62 62) u126 126)⟩,⟨Z455,(R u36 Z1723 36),(R u124 Z3031 124),(R (R Z5492 u62 62) u126 126)⟩,⟨(R Z613 u80 80),(R u120 Z2072 120),Z3491,Z6244⟩,⟨(R Z1143 u88 88),(R u109 Z2323 109),Z4738,(R Z6758 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6842 u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1323,(R u45 Z2398 45),(R (R Z4811 u62 62) u126 126)⟩,⟨⟨Z287,(R (R Z7451 u16 16) u80 80),Z287,Z287⟩,(R u93 Z1496 93),(R u113 Z2720 113),(R (R Z5136 u62 62) u126 126)⟩,⟨Z504,(R u36 Z1828 36),(R u124 (R Z3104 u116 116) 124),(R (R (R (R Z5570 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R Z747 u16 16),Z2179,Z3620,(R (R Z6342 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7080 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1370,Z2478,Z4852⟩,⟨⟨(R Z348 u103 103),(R (R (R Z7472 u16 16) u44 44) u80 80),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u93 Z1534 93),(R u120 Z2880 120),(R (R Z5223 u23 23) u87 87)⟩,⟨Z542,Z1963,(R u124 Z3296 124),Z5674⟩,⟨Z927,Z2230,Z3764,Z6496⟩⟩,⟨⟨⟨Z141,(R Z7266 u116 116),Z141,Z141⟩,Z1425,(R u49 Z2525 49),(R (R Z4970 u23 23) u87 87)⟩,⟨⟨Z386,(R (R Z7748 u44 44) u116 116),Z386,Z386⟩,(R Z1627 u16 16),(R u124 Z2976 124),(R (R Z5312 u62 62) u126 126)⟩,⟨Z565,(R u39 Z2001 39),Z3430,Z6140⟩,⟨(R (R (R u84 Z1040 84) u88 88) u116 116),(R u124 Z2284 124),Z3861,Z6616⟩⟩,⟨⟨⟨Z247,(R (R Z7402 u16 16) u80 80),Z247,Z247⟩,(R u29 Z1468 29),(R u49 Z2579 49),(R (R Z5071 u62 62) u126 126)⟩,⟨Z475,Z1756,(R u124 Z3035 124),(R (R Z5510 u23 23) u87 87)⟩,⟨(R Z617 u80 80),(R u109 Z2110 109),Z3501,Z6280⟩,⟨(R Z1147 u88 88),(R u109 Z2357 109),Z4744,Z6771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z6857 u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1342,(R u109 Z2420 109),(R (R Z4819 u23 23) u87 87)⟩,⟨⟨Z291,(R (R (R Z7455 u16 16) u80 80) u116 116),Z291,Z291⟩,Z1500,(R u120 Z2763 120),Z5158⟩,⟨Z510,(R u36 Z1837 36),(R u109 (R u93 Z3151 93) 109),(R (R (R (R Z5586 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R Z772 u80 80),Z2184,Z3715,Z6392⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z7191 u16 16) u80 80),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1383,(R Z2486 u80 80),(R (R Z4892 u62 62) u126 126)⟩,⟨⟨Z353,(R (R (R Z7477 u16 16) u80 80) u116 116),Z353,Z353⟩,(R u29 Z1556 29),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R (R Z5234 u23 23) u87 87)⟩,⟨Z546,Z1969,(R u124 (R u120 Z3308 120) 124),(R (R Z5736 u62 62) u126 126)⟩,⟨Z936,Z2236,Z3794,Z6524⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z7298 u16 16) u80 80),(R u84 Z173 84),(R u84 Z173 84)⟩,(R u124 Z1443 124),(R u49 Z2532 49),Z4980⟩,⟨(R Z402 u88 88),(R Z1632 u16 16),(R Z2997 u126 126),Z5432⟩,⟨Z579,(R u39 (R u36 Z2035 36) 39),Z3454,Z6184⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R u45 Z2312 45) u46 46),Z3880,Z6680⟩⟩,⟨⟨⟨Z263,(R (R (R Z7432 u16 16) u80 80) u88 88),Z263,Z263⟩,(R u93 Z1484 93),(R u49 Z2591 49),(R (R Z5103 u23 23) u87 87)⟩,⟨Z488,(R (R Z1762 u97 97) u100 100),(R u124 Z3081 124),(R (R Z5525 u23 23) u87 87)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z2133 u97 97),Z3546,(R (R Z6296 u16 16) u80 80)⟩,⟨(R (R Z1227 u20 20) u56 56),(R u109 Z2364 109),Z4753,(R (R Z6784 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6829,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1292 93),(R u45 Z2385 45),Z4761⟩,⟨⟨Z277,(R (R (R Z7438 u16 16) u80 80) u116 116),Z277,Z277⟩,(R u93 Z1489 93),(R u113 Z2616 113),(R (R Z5114 u23 23) u87 87)⟩,⟨Z497,(R (R Z1815 u97 97) u100 100),(R u124 Z3094 124),(R (R Z5536 u23 23) u87 87)⟩,⟨(R Z718 u80 80),Z2166,Z3581,(R (R Z6312 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6944 u16 16) u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1356,(R (R (R Z2457 u16 16) u44 44) u46 46),Z4831⟩,⟨⟨Z297,(R (R (R Z7462 u16 16) u80 80) u116 116),Z297,Z297⟩,(R u29 Z1506 29),Z2787,(R (R Z5192 u62 62) u126 126)⟩,⟨Z519,Z1924,Z3259,(R (R Z5606 u62 62) u126 126)⟩,⟨(R (R Z906 u17 17) u20 20),(R Z2211 u44 44),Z3756,(R Z6424 u44 44)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1409,(R u113 Z2507 113),(R (R Z4923 u23 23) u87 87)⟩,⟨⟨Z360,Z7689,Z360,Z360⟩,(R u93 Z1580 93),(R u113 Z2928 113),Z5262⟩,⟨Z555,Z1976,Z3339,(R (R Z5816 u62 62) u126 126)⟩,⟨(R u84 Z971 84),Z2241,Z3823,Z6556⟩⟩,⟨⟨⟨(R Z189 u100 100),Z7344,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u124 Z1452 124),(R u113 Z2557 113),(R (R Z5010 u62 62) u126 126)⟩,⟨(R u65 Z441 65),(R (R Z1657 u80 80) u88 88),(R u124 Z3028 124),(R (R Z5462 u62 62) u126 126)⟩,⟨Z606,Z2045,Z3464,Z6228⟩,⟨Z1111,(R u109 Z2318 109),Z4733,(R (R Z6749 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6839,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1310,(R u45 Z2395 45),Z4772⟩,⟨⟨Z284,(R (R (R Z7446 u16 16) u44 44) u80 80),Z284,Z284⟩,(R u93 Z1493 93),(R u113 Z2708 113),(R (R Z5125 u62 62) u126 126)⟩,⟨Z501,(R u36 Z1822 36),(R u124 Z3101 124),(R (R Z5553 u23 23) u87 87)⟩,⟨Z722,Z2175,Z3615,(R (R (R Z6328 u16 16) u80 80) u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7071 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1360,Z2466,Z4842⟩,⟨⟨(R u39 Z315 39),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u116 116),(R u39 Z315 39),(R u39 Z315 39)⟩,(R u93 Z1529 93),(R (R Z2839 u87 87) u103 103),Z5211⟩,⟨Z536,Z1956,Z3264,(R (R Z5641 u62 62) u126 126)⟩,⟨(R u84 Z922 84),Z2220,Z3761,(R Z6456 u88 88)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7257,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1414,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4964 u62 62) u126 126)⟩,⟨⟨(R Z375 u16 16),(R Z7734 u44 44),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u93 Z1592 93),Z2946,(R (R Z5296 u62 62) u126 126)⟩,⟨Z561,(R u39 Z1993 39),Z3395,(R (R Z6044 u16 16) u80 80)⟩,⟨(R u84 Z1029 84),Z2275,Z3852,Z6592⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7362,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u124 (R u84 Z1457 84) 124),(R u49 Z2576 49),Z5058⟩,⟨Z459,Z1729,(R u124 Z3032 124),(R (R Z5497 u62 62) u126 126)⟩,⟨(R Z614 u80 80),(R u120 Z2076 120),Z3493,Z6252⟩,⟨(R Z1144 u88 88),(R u109 Z2325 109),Z4739,(R (R Z6764 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6848,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1327,(R u109 Z2409 109),Z4812⟩,⟨⟨Z288,(R (R Z7452 u16 16) u80 80),Z288,Z288⟩,(R u93 Z1497 93),Z2731,Z5142⟩,⟨Z507,(R u36 Z1830 36),(R u45 (R u29 Z3121 29) 45),(R (R Z5571 u23 23) u87 87)⟩,⟨(R Z748 u16 16),Z2180,Z3672,(R (R Z6344 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7081 u16 16) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1380,Z2482,(R (R Z4857 u62 62) u126 126)⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R (R Z7473 u16 16) u44 44) u80 80),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,(R Z1552 u126 126),(R u120 (R Z2887 u116 116) 120),(R (R Z5224 u23 23) u87 87)⟩,⟨Z543,Z1965,(R u124 Z3297 124),(R (R Z5696 u62 62) u126 126)⟩,⟨Z928,Z2231,Z3767,Z6500⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z7272 u44 44) u116 116),(R u36 Z159 36),(R u36 Z159 36)⟩,(R (R Z1437 u20 20) u60 60),(R u49 Z2526 49),(R (R (R (R Z4977 u23 23) u62 62) u87 87) u126 126)⟩,⟨⟨Z392,(R Z7769 u44 44),Z392,Z392⟩,(R Z1629 u16 16),(R u124 Z2986 124),(R (R Z5424 u23 23) u87 87)⟩,⟨Z567,(R u39 Z2002 39),Z3434,Z6172⟩,⟨(R (R (R u84 Z1041 84) u88 88) u116 116),(R u124 Z2287 124),Z3866,Z6620⟩⟩,⟨⟨⟨Z256,(R (R Z7409 u16 16) u80 80),Z256,Z256⟩,(R u29 Z1469 29),(R u49 Z2586 49),Z5072⟩,⟨Z478,(R (R Z1759 u97 97) u100 100),Z3044,(R (R Z5515 u23 23) u87 87)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u109 Z2116 109),Z3503,Z6284⟩,⟨Z1215,(R u109 Z2359 109),(R (R Z4749 u62 62) u126 126),(R Z6773 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z6863 u44 44) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1350,(R u109 Z2421 109),(R (R (R (R Z4824 u23 23) u62 62) u87 87) u126 126)⟩,⟨⟨Z292,(R (R Z7458 u16 16) u80 80),Z292,Z292⟩,(R u29 Z1501 29),Z2770,(R (R Z5163 u62 62) u126 126)⟩,⟨Z511,(R u45 (R u39 Z1873 39) 45),Z3232,Z5592⟩,⟨(R Z773 u80 80),Z2185,Z3716,(R Z6404 u88 88)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7192 u16 16) u80 80),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1402,(R Z2487 u80 80),(R (R Z4903 u62 62) u126 126)⟩,⟨⟨Z354,(R (R (R Z7478 u16 16) u80 80) u116 116),Z354,Z354⟩,(R u29 Z1557 29),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R (R Z5245 u62 62) u126 126)⟩,⟨Z547,Z1971,Z3323,(R (R Z5741 u62 62) u126 126)⟩,⟨(R (R (R Z958 u17 17) u20 20) u23 23),Z2237,Z3795,Z6528⟩⟩,⟨⟨⟨Z178,(R (R (R Z7300 u16 16) u44 44) u80 80),Z178,Z178⟩,(R u124 Z1446 124),(R u113 Z2553 113),Z4985⟩,⟨(R (R Z405 u80 80) u88 88),(R (R Z1653 u80 80) u88 88),Z2999,(R (R Z5441 u62 62) u126 126)⟩,⟨(R (R Z588 u16 16) u44 44),(R u39 (R u36 Z2037 36) 39),Z3458,Z6192⟩,⟨Z1095,(R u109 Z2313 109),Z3881,Z6696⟩⟩,⟨⟨⟨Z267,(R (R Z7434 u16 16) u80 80),Z267,Z267⟩,(R u93 Z1485 93),(R u113 Z2612 113),(R (R Z5104 u23 23) u87 87)⟩,⟨Z489,(R u39 (R u36 Z1770 36) 39),(R u124 Z3084 124),(R (R Z5526 u23 23) u87 87)⟩,⟨(R u109 (R u93 Z663 93) 109),Z2136,Z3547,(R (R Z6300 u16 16) u80 80)⟩,⟨(R u29 Z1255 29),(R Z2381 u126 126),(R (R Z4754 u23 23) u87 87),(R (R Z6785 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6830,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u93 Z1293 93),(R u45 Z2386 45),(R (R Z4766 u62 62) u126 126)⟩,⟨⟨Z281,(R (R Z7442 u16 16) u80 80),Z281,Z281⟩,(R u93 Z1490 93),(R u113 Z2617 113),Z5116⟩,⟨Z498,(R (R Z1817 u97 97) u103 103),(R u124 Z3097 124),(R (R (R (R Z5540 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R Z719 u80 80),Z2170,Z3591,(R (R Z6316 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6945 u16 16) u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1357,(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R Z4836 u62 62) u126 126)⟩,⟨⟨Z299,(R (R Z7465 u16 16) u80 80),Z299,Z299⟩,(R u29 Z1508 29),(R u39 Z2801 39),(R (R Z5208 u23 23) u87 87)⟩,⟨Z522,(R Z1945 u46 46),Z3260,Z5607⟩,⟨(R (R Z907 u17 17) u20 20),(R Z2212 u44 44),Z3758,Z6440⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7200 u16 16) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1410,(R u113 Z2508 113),Z4924⟩,⟨⟨Z363,(R Z7691 u116 116),Z363,Z363⟩,(R u93 Z1582 93),(R u113 Z2933 113),(R (R Z5266 u62 62) u126 126)⟩,⟨Z556,(R u39 Z1984 39),Z3351,(R (R Z5841 u62 62) u126 126)⟩,⟨(R (R Z988 u81 81) u87 87),(R u124 Z2271 124),Z3830,Z6560⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7345,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u84 Z1453 84),(R u113 Z2558 113),Z5011⟩,⟨(R u65 Z446 65),(R (R Z1658 u80 80) u88 88),(R u124 Z3029 124),Z5463⟩,⟨Z611,(R u36 Z2048 36),Z3488,(R (R Z6234 u16 16) u80 80)⟩,⟨Z1140,(R u109 Z2319 109),Z4734,Z6755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6840,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1321,(R u45 (R u39 Z2396 39) 45),Z4773⟩,⟨⟨Z285,(R (R (R Z7447 u16 16) u80 80) u116 116),Z285,Z285⟩,(R u93 Z1494 93),(R u113 Z2713 113),Z5127⟩,⟨Z502,(R u36 Z1824 36),(R u124 (R Z3102 u116 116) 124),(R (R (R (R Z5557 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z724,Z2176,Z3618,(R (R Z6332 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7074 u16 16) u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1368,Z2472,(R (R Z4847 u62 62) u126 126)⟩,⟨⟨Z328,(R (R (R Z7469 u16 16) u44 44) u80 80),Z328,Z328⟩,(R u93 Z1531 93),(R u120 Z2869 120),(R (R Z5220 u62 62) u126 126)⟩,⟨Z539,Z1961,Z3274,Z5657⟩,⟨(R u84 Z923 84),Z2223,Z3762,(R Z6460 u88 88)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7258 u44 44),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1416,(R u49 Z2523 49),(R (R Z4967 u23 23) u87 87)⟩,⟨⟨(R Z377 u16 16),(R Z7735 u116 116),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u93 Z1595 93),(R Z2970 u60 60),(R (R Z5301 u62 62) u126 126)⟩,⟨Z562,(R u39 Z1998 39),Z3417,(R (R Z6112 u16 16) u80 80)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u116 116),(R u124 Z2278 124),Z3854,Z6600⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7364 u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u124 Z1458 124),(R u49 Z2577 49),Z5062⟩,⟨Z471,Z1730,(R u124 Z3033 124),(R (R Z5508 u62 62) u126 126)⟩,⟨Z615,(R (R Z2078 u100 100) u103 103),Z3498,Z6256⟩,⟨(R Z1145 u88 88),(R u109 Z2328 109),Z4740,Z6769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6849 u44 44),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1328,(R u109 Z2411 109),(R (R Z4815 u23 23) u87 87)⟩,⟨⟨Z289,(R (R Z7453 u16 16) u80 80),Z289,Z289⟩,(R u93 Z1498 93),Z2753,(R (R Z5146 u62 62) u126 126)⟩,⟨Z508,(R u36 Z1831 36),(R u109 (R u93 Z3147 93) 109),(R (R (R (R Z5575 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z767,Z2182,Z3680,(R (R Z6346 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7173 u16 16) u80 80),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1381,(R Z2484 u80 80),(R (R Z4874 u62 62) u126 126)⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R (R (R Z7475 u16 16) u80 80) u116 116),(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,Z1553,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R (R Z5229 u23 23) u87 87)⟩,⟨Z544,Z1966,(R u120 Z3299 120),Z5719⟩,⟨Z929,Z2233,Z3773,(R Z6508 u44 44)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z7296 u16 16) u80 80),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1440,(R u49 Z2529 49),(R (R Z4978 u23 23) u87 87)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z7770 u116 116),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R Z1630 u16 16),(R u124 Z2987 124),(R (R (R (R Z5429 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z568,(R u39 (R u36 Z2031 36) 39),Z3451,(R (R Z6174 u16 16) u80 80)⟩,⟨(R u93 Z1076 93),(R Z2290 u100 100),Z3868,(R Z6636 u44 44)⟩⟩,⟨⟨⟨Z261,(R (R Z7421 u16 16) u80 80),Z261,Z261⟩,(R u29 Z1475 29),(R u49 Z2588 49),(R (R Z5100 u62 62) u126 126)⟩,⟨Z483,(R (R Z1760 u97 97) u100 100),Z3051,(R (R (R (R Z5519 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 Z2121 109),Z3506,Z6288⟩,⟨(R (R (R Z1224 u20 20) u23 23) u56 56),(R u109 Z2360 109),Z4750,(R (R Z6782 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6886 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1353,(R u109 Z2424 109),(R (R Z4825 u23 23) u87 87)⟩,⟨⟨Z293,(R (R Z7459 u16 16) u80 80),Z293,Z293⟩,(R u29 Z1502 29),(R u120 Z2772 120),Z5172⟩,⟨Z512,(R u109 Z1905 109),Z3234,(R (R Z5596 u62 62) u126 126)⟩,⟨(R Z774 u80 80),Z2189,Z3719,Z6408⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7193 u16 16) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1406,(R u49 Z2495 49),(R (R Z4907 u23 23) u87 87)⟩,⟨⟨Z356,(R (R Z7481 u16 16) u80 80),Z356,Z356⟩,(R u29 Z1565 29),(R u49 Z2895 49),Z5249⟩,⟨Z548,Z1972,Z3325,Z5742⟩,⟨(R (R (R Z959 u17 17) u20 20) u23 23),Z2238,Z3800,Z6536⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1447 84),(R u113 Z2554 113),(R (R Z4989 u62 62) u126 126)⟩,⟨(R u1 Z408 1),(R Z1654 u88 88),Z3018,Z5442⟩,⟨(R (R Z590 u16 16) u44 44),(R u39 Z2039 39),Z3460,Z6196⟩,⟨Z1098,(R u109 Z2314 109),Z3883,Z6704⟩⟩,⟨⟨⟨Z270,(R (R Z7435 u16 16) u80 80),Z270,Z270⟩,(R u93 Z1486 93),(R u113 Z2613 113),(R (R Z5108 u23 23) u87 87)⟩,⟨Z491,(R (R (R Z1812 u97 97) u100 100) u103 103),(R u124 Z3085 124),(R (R (R (R Z5530 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u109 (R u93 Z664 93) 109),Z2156,Z3566,(R (R (R Z6304 u16 16) u80 80) u88 88)⟩,⟨(R u93 Z1281 93),Z2382,Z4755,(R (R (R Z6786 u16 16) u44 44) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6831,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1304 u81 81),(R u45 (R u39 Z2393 39) 45),Z4767⟩,⟨⟨Z282,(R (R Z7444 u16 16) u80 80),Z282,Z282⟩,(R u93 Z1491 93),(R (R (R Z2650 u20 20) u56 56) u60 60),Z5118⟩,⟨Z499,(R u36 Z1819 36),(R u124 (R Z3099 u116 116) 124),(R (R Z5541 u23 23) u87 87)⟩,⟨(R Z720 u80 80),Z2171,Z3613,(R (R Z6320 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7053 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1358,(R (R Z2459 u16 16) u46 46),Z4837⟩,⟨⟨Z300,(R (R Z7466 u16 16) u80 80),Z300,Z300⟩,(R u93 Z1527 93),(R u120 Z2815 120),Z5209⟩,⟨Z525,Z1951,Z3261,Z5618⟩,⟨(R u84 Z920 84),Z2217,Z3759,Z6444⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7240,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1411,(R u113 Z2511 113),(R (R Z4935 u62 62) u126 126)⟩,⟨⟨Z366,(R Z7706 u116 116),Z366,Z366⟩,(R u93 Z1583 93),(R u113 Z2934 113),Z5279⟩,⟨Z557,(R u39 Z1987 39),Z3373,(R (R Z5970 u16 16) u80 80)⟩,⟨(R u84 Z1018 84),Z2272,Z3847,Z6572⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7354,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u124 (R u84 Z1454 84) 124),(R Z2574 u116 116),(R (R Z5045 u62 62) u126 126)⟩,⟨(R u65 Z447 65),Z1712,(R u124 Z3030 124),Z5480⟩,⟨(R Z612 u80 80),(R u120 Z2070 120),Z3489,(R (R Z6236 u16 16) u80 80)⟩,⟨(R Z1142 u88 88),(R u109 Z2320 109),(R (R Z4737 u23 23) u87 87),Z6756⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z6841 u44 44),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1322,(R u45 (R u39 Z2397 39) 45),(R (R Z4782 u62 62) u126 126)⟩,⟨⟨Z286,(R (R Z7450 u16 16) u80 80),Z286,Z286⟩,(R u93 Z1495 93),(R u113 Z2719 113),Z5132⟩,⟨Z503,(R u36 Z1825 36),(R u124 (R Z3103 u116 116) 124),(R (R Z5566 u23 23) u87 87)⟩,⟨(R Z746 u16 16),Z2177,Z3619,(R (R Z6340 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1369,Z2475,Z4850⟩,⟨⟨Z331,(R (R (R Z7470 u16 16) u44 44) u80 80),Z331,Z331⟩,(R u93 Z1532 93),(R u120 Z2874 120),(R (R Z5222 u23 23) u87 87)⟩,⟨Z541,Z1962,(R u124 (R u120 Z3295 120) 124),(R (R Z5661 u62 62) u126 126)⟩,⟨Z926,Z2224,Z3763,(R Z6464 u88 88)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7259 u116 116),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1419,(R u49 Z2524 49),(R (R Z4968 u23 23) u87 87)⟩,⟨⟨Z380,(R Z7742 u116 116),Z380,Z380⟩,Z1624,(R u124 Z2975 124),Z5302⟩,⟨Z563,(R u39 Z1999 39),Z3427,Z6136⟩,⟨(R (R u84 Z1039 84) u116 116),(R u124 Z2280 124),Z3857,(R Z6604 u44 44)⟩⟩,⟨⟨⟨Z244,(R Z7371 u116 116),Z244,Z244⟩,(R u124 (R u84 Z1459 84) 124),(R u49 Z2578 49),Z5067⟩,⟨Z472,Z1755,(R u124 Z3034 124),(R (R Z5509 u23 23) u87 87)⟩,⟨(R Z616 u80 80),(R u45 Z2084 45),Z3500,Z6260⟩,⟨Z1146,(R u109 Z2356 109),Z4742,Z6770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6850 u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1341,(R u109 Z2412 109),(R (R Z4817 u23 23) u87 87)⟩,⟨⟨Z290,(R (R (R Z7454 u16 16) u44 44) u80 80),Z290,Z290⟩,(R u93 Z1499 93),(R Z2757 u56 56),Z5147⟩,⟨Z509,(R u36 Z1834 36),(R u109 (R u93 Z3150 93) 109),(R (R (R (R Z5579 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R Z771 u80 80),Z2183,Z3684,(R (R Z6348 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7180,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1382,(R Z2485 u80 80),Z4875⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R (R (R Z7476 u16 16) u80 80) u116 116),(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,(R u29 Z1554 29),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R (R (R (R Z5233 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z545,Z1967,(R u124 (R u120 Z3307 120) 124),(R (R Z5723 u62 62) u126 126)⟩,⟨(R Z934 u81 81),Z2235,Z3793,Z6520⟩⟩,⟨⟨⟨Z172,(R (R Z7297 u16 16) u80 80),Z172,Z172⟩,Z1442,(R u49 Z2531 49),Z4979⟩,⟨⟨(R Z401 u80 80),(R (R Z7776 u44 44) u116 116),(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1631 u16 16),(R u124 Z2988 124),Z5431⟩,⟨Z573,(R u39 Z2032 39),Z3452,(R (R Z6176 u16 16) u80 80)⟩,⟨(R u93 Z1077 93),(R u45 Z2306 45),Z3875,(R Z6648 u44 44)⟩⟩,⟨⟨⟨Z262,(R (R (R Z7426 u16 16) u80 80) u88 88),Z262,Z262⟩,(R u29 Z1483 29),(R u49 Z2590 49),Z5101⟩,⟨Z486,(R (R Z1761 u97 97) u100 100),(R u124 Z3079 124),(R (R Z5521 u23 23) u87 87)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u109 Z2122 109),Z3545,(R (R Z6294 u16 16) u80 80)⟩,⟨(R (R (R Z1226 u20 20) u23 23) u56 56),(R u109 Z2362 109),Z4751,(R (R Z6783 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1354,Z2435,Z4826⟩,⟨⟨Z295,(R (R Z7460 u16 16) u80 80),Z295,Z295⟩,(R u29 Z1503 29),(R u120 Z2773 120),(R (R Z5176 u62 62) u126 126)⟩,⟨Z513,(R u109 Z1906 109),Z3235,Z5597⟩,⟨Z883,Z2209,Z3733,Z6412⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7194 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1407,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z4910⟩,⟨⟨Z357,(R (R Z7484 u16 16) u80 80),Z357,Z357⟩,(R u29 Z1566 29),(R u49 Z2907 49),(R (R Z5256 u62 62) u126 126)⟩,⟨Z550,Z1973,Z3333,(R (R Z5752 u62 62) u126 126)⟩,⟨(R (R Z960 u17 17) u20 20),Z2239,Z3811,Z6540⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z7305 u16 16) u80 80),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u124 (R u84 Z1448 84) 124),(R u113 Z2555 113),Z4990⟩,⟨(R u65 Z434 65),(R Z1655 u80 80),(R Z3023 u60 60),Z5443⟩,⟨Z593,(R u36 Z2041 36),Z3462,Z6200⟩,⟨Z1107,(R u109 Z2315 109),Z3885,(R (R Z6716 u16 16) u80 80)⟩⟩,⟨⟨⟨Z275,(R (R Z7436 u16 16) u80 80),Z275,Z275⟩,(R u93 Z1487 93),(R u113 Z2614 113),(R (R Z5109 u23 23) u87 87)⟩,⟨Z492,(R (R (R Z1813 u97 97) u100 100) u103 103),(R u124 Z3088 124),(R (R Z5531 u23 23) u87 87)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z2159 u44 44) u46 46),Z3572,(R (R Z6306 u16 16) u80 80)⟩,⟨(R u93 Z1286 93),(R u45 Z2383 45),Z4756,(R (R (R Z6787 u16 16) u80 80) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14780 ok14780)
