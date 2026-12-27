import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s36282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 1130537657895387172) (lf 57349)) (node (lf 97318390292645) (lf 8321728528) (lf 1098992670099800112) (lf 97318390292645)) (node (lf 12322920488879339945998) (lf 963869286907691038) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1080994218402152620) (lf 1080973873812209736) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13624254603) (lf 139646432993296) (lf 127557308735592) (lf 13624254603)) (node (lf 12148170899) (lf 12886392848) (lf 12148170899) (lf 12148170899)) (node (lf 1108003719927611542) (lf 12080971900) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9224480056519836713138) (lf 1080973874617516104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14228299922) (lf 109964250382408) (lf 8560181037701221892104) (lf 14228299922)) (node (lf 8523341855) (lf 12215189532) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 98967590240300) (lf 8523604047) (lf 8523604047)) (node (lf 16107962560) (lf 1008923972597448790) (lf 16107962560) (lf 16107962560))) (node (node (lf 1466531) (lf 117660629778499) (lf 1098992667818098702) (lf 1466531)) (node (lf 48933166948361) (lf 109956397858844) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 918834391219273774) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 1130538755796418572) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 1130537658029604902) (lf 4630585349)) (node (lf 1433647) (lf 94569274638352) (lf 1044942872669519940) (lf 1433647)) (node (lf 14430150867) (lf 954868684722700318) (lf 14430150867) (lf 14430150867)) (node (lf 69826438094895) (lf 1080980470881976404) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 81000834017446539126980612) (lf 13087719452) (lf 138005084799064) (lf 81000834017446539126980612)) (node (lf 1098977826827436180) (lf 131954281152528) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288969) (lf 131954281611376) (lf 6510288969) (lf 6510288969)) (node (lf 140204310421719) (lf 1080980471687282772) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963857191810515078) (lf 94568939372588) (lf 6493920523659648335884) (lf 963857191810515078)) (node (lf 581699) (lf 94563234840604) (lf 581699) (lf 581699)) (node (lf 15101321425) (lf 1080969475228827692) (lf 15101321425) (lf 15101321425)) (node (lf 3178761) (lf 738675560167014408) (lf 3178761) (lf 3178761))) (node (node (lf 10847144907794593103878) (lf 1144024264971190339) (lf 1098959680724205588) (lf 10847144907794593103878)) (node (lf 128107132035209) (lf 963886874261880860) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 900815588220796974) (lf 15503777959) (lf 15503777959)) (node (lf 3342663) (lf 1130531059349127182) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617434119) (lf 10938974224) (lf 1107982275759226928) (lf 2617434119)) (node (lf 131404458746023) (lf 105564659351568) (lf 134154378182744) (lf 131404458746023)) (node (lf 134704470319301) (lf 8855392005370522796062) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856913457) (lf 116561118937172) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81605370723237347941498886) (lf 131954482479132) (lf 1130537662861443182) (lf 81605370723237347941498886)) (node (lf 499755) (lf 131948912164880) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 963886879764824148) (lf 1827019) (lf 1827019)) (node (lf 7986815065) (lf 9371954905720602493000) (lf 7986815065) (lf 7986815065))) (node (node (lf 237595) (lf 1008901980485607470) (lf 1044949472155336716) (lf 237595)) (node (lf 125908377247941) (lf 1080959575597105180) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 1008900880974069804) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 1062934733338279944) (lf 3424537) (lf 3424537))) (node (node (lf 92919941079177) (lf 1080980471888609364) (lf 1062931982679998486) (lf 92919941079177)) (node (lf 42336231399437) (lf 783718704742776862) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461608) (lf 7896161322331974303790) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162451) (lf 1130494776001740822) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4899020807) (lf 109964249595920) (lf 114362498113606) (lf 4899020807)) (node (lf 1369155862660497424) (lf 963865983540641808) (lf 9003074085033454960744) (lf 1369155862660497424)) (node (lf 65426781003799) (lf 1080958479844114476) (lf 65426781003799) (lf 65426781003799)) (node (lf 16175177905) (lf 12214829134) (lf 16175177905) (lf 16175177905))) (node (node (lf 1225005488064806920) (lf 918821190502998046) (lf 7305586267904576503816) (lf 1225005488064806920)) (node (lf 1466539) (lf 139646433460240) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 7527055302971760164908) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050138345532) (lf 1144026463994871884) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12819095695) (lf 12886392995) (lf 8781325797102559870990) (lf 12819095695)) (node (lf 127008023060679) (lf 112162400469020) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 1080958476891324460) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 1130500272888872972) (lf 3309861) (lf 3309861))) (node (node (lf 3154485291) (lf 139646433460291) (lf 114360350081062) (lf 3154485291)) (node (lf 130306960629957) (lf 7822194193255813709854) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478765) (lf 123157517598816) (lf 68726792478765) (lf 68726792478765)) (node (lf 3539291) (lf 1130537656955863062) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 891803996086911014) (lf 1138823)) (node (lf 130303739125925) (lf 783713199668314128) (lf 1071953475720118320) (lf 130303739125925)) (node (lf 132506252353741) (lf 1144013272002838558) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080994217999302828) (lf 1008918478797406284) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7453250302387237781643) (lf 107212987154460) (lf 130855843618926) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 116560447045648) (lf 16308920467) (lf 16308920467)) (node (lf 5973401685) (lf 12215189582) (lf 5973401685) (lf 5973401685)) (node (lf 8389566549) (lf 954875284074168396) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080563219) (lf 123158389915744) (lf 1071971069651173384) (lf 2080563219)) (node (lf 17114341567) (lf 11274928156) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 918834391085056044) (lf 17114603743) (lf 17114603743)) (node (lf 3219847) (lf 1080987064193646688) (lf 3219847) (lf 3219847))) (node (node (lf 1315106069256880132) (lf 12886237308) (lf 1071934784022446094) (lf 1315106069256880132)) (node (lf 12101460469257547055112) (lf 112155421147164) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986798663) (lf 1008906383766847534) (lf 7986798663) (lf 7986798663)) (node (lf 3506491) (lf 747682759824424974) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 891809493645049904) (lf 2483200005)) (node (lf 61026049777679) (lf 12886278160) (lf 114362497564742) (lf 61026049777679)) (node (lf 14430134419) (lf 7822320294045380313118) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735727) (lf 1080981570393604182) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112161729912970) (lf 109964249595932) (lf 1130533264412213352) (lf 112161729912970)) (node (lf 135801968418983) (lf 963880277192015888) (lf 135801968418983) (lf 135801968418983)) (node (lf 778333) (lf 954873083440300104) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 117660630089814) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1543675913) (lf 1080971124496269356) (lf 6493929530858903093260) (lf 1543675913)) (node (lf 1630403) (lf 1080958476085461020) (lf 1630403) (lf 1630403)) (node (lf 1843421) (lf 7896107278036934131756) (lf 1843421) (lf 1843421)) (node (lf 3326217) (lf 792718755695558664) (lf 3326217) (lf 3326217))) (node (node (lf 127005338443943) (lf 954875284275494988) (lf 7305658333195195957270) (lf 127005338443943)) (node (lf 1044945627757707400) (lf 1144030862041055260) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584161893) (lf 9371846805035894243374) (lf 7584161893) (lf 7584161893)) (node (lf 3457353) (lf 1130537656418992142) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134560903) (lf 11275624464) (lf 114362363895876) (lf 10134560903)) (node (lf 8781442908838841073806) (lf 963864884028997648) (lf 1099005866386817128) (lf 8781442908838841073806)) (node (lf 134704470204565) (lf 8855446048566051340318) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662138928) (lf 139650863120510) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 86871016292486) (lf 139648916504604) (lf 1130538762775740532) (lf 86871016292486)) (node (lf 516123) (lf 1080980466318344208) (lf 516123) (lf 516123)) (node (lf 2056403) (lf 1008923975550238806) (lf 2056403) (lf 2056403)) (node (lf 958569) (lf 963882476215320652) (lf 958569) (lf 958569))) (node (node (lf 1269907) (lf 107214061666350) (lf 1044912086343942156) (lf 1269907)) (node (lf 1026937276696404162) (lf 12886376476) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1990851) (lf 7896161321232462676012) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 1098963530357309448) (lf 3473693) (lf 3473693))) (node (node (lf 128104447402121) (lf 1144031961552699459) (lf 7305703376888051138596) (lf 128104447402121)) (node (lf 12249052438445024641036) (lf 918826693564137502) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1080992018976014504) (lf 8265105211006091182126) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3391829) (lf 882787998591647766) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740205138888510980100) (lf 5235040272) (lf 1044943975603830854) (lf 9740205138888510980100)) (node (lf 106114751783081) (lf 1144009971319816208) (lf 106114751783081) (lf 106114751783081)) (node (lf 103367511432038939215151126) (lf 900815594260594734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132506789224625) (lf 117659959001174) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10134659219) (lf 107212987547678) (lf 936838891573641224) (lf 10134659219)) (node (lf 2056363) (lf 100066161573916) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 8264925065921484406828) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902398014) (lf 1144030862041055310) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1573022) (lf 123158390030432) (lf 7231916388498450808846) (lf 1573022)) (node (lf 963880284776317062) (lf 123157516910620) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241477) (lf 105565197287470) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 114359612309516) (lf 3227943) (lf 3227943))) (node (node (lf 11745452171) (lf 94560953008144) (lf 1107999868683468838) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 774706005648179230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792429613) (lf 112163072409676) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440993) (lf 792723704772952100) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204363) (lf 3244399) (lf 91269867700262) (lf 1204363)) (node (lf 130304812884133) (lf 900806791724777488) (lf 891820484265033796) (lf 130304812884133)) (node (lf 131955422757064) (lf 954863187164561438) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826572574767) (lf 116560312827982) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 42333143932939) (lf 107213926793244) (lf 135253890130038) (lf 42333143932939)) (node (lf 134702322573461) (lf 12214829072) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401673) (lf 12215189628) (lf 5973401673) (lf 5973401673)) (node (lf 134706416615604) (lf 112163071950924) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 100615985488019) (lf 783720904101576748) (lf 1062924286098604040) (lf 100615985488019)) (node (lf 12819226783) (lf 131952670539804) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 1008906383632629804) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 85221547401228) (lf 3350935) (lf 3350935))) (node (node (lf 125906229469349) (lf 918844288233209928) (lf 9002749779680795328532) (lf 125906229469349)) (node (lf 128106595147973) (lf 1080976068271767580) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 900825490267897902) (lf 16577798375) (lf 16577798375)) (node (lf 3195205) (lf 1130511268139532302) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3473789) (lf 96767425839152) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 117659019165712) (lf 1098992671576195142) (lf 91277957943850287122137102)) (node (lf 46734814781461) (lf 9371846796239801221150) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372026984762366017710) (lf 123157382922336) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 43431850270727) (lf 116553870237724) (lf 1130537662458789992) (lf 43431850270727)) (node (lf 135801968320663) (lf 112155421147152) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 954875282463555660) (lf 778315) (lf 778315)) (node (lf 1144050111280365750) (lf 139650862661756) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 5972877321) (lf 98967723819043) (lf 8707610877302113878028) (lf 5972877321)) (node (lf 46734412161093) (lf 100067235446812) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 7822338316140471222316) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 891797947497889800) (lf 3244301) (lf 3244301))) (node (node (lf 100617059360903) (lf 116553870327875) (lf 792716003695263766) (lf 100617059360903)) (node (lf 5302231115) (lf 1144031961552699420) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404873) (lf 918829989817319470) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391821) (lf 1130512368053829652) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 95668450738192) (lf 1044942876092203076) (lf 11208351879)) (node (lf 1450033) (lf 1144008871808172048) (lf 1108016364176457838) (lf 1450033)) (node (lf 1098995421161226388) (lf 783720904437121068) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507192107217) (lf 1144024268729729096) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 783713206178758790) (lf 774706001822973982) (lf 639585919782993928) (lf 783713206178758790)) (node (lf 1548467) (lf 1080981565829988368) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 123156577615968) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 954875279510765644) (lf 1024123) (lf 1024123))) (node (node (lf 10478164998020038606868) (lf 116560312827939) (lf 9076842996352382992396) (lf 10478164998020038606868)) (node (lf 43435608825863) (lf 116560312827932) (lf 43435608825863) (lf 43435608825863)) (node (lf 7315726437) (lf 9371900847131911159852) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 698136016963354636) (lf 3408159) (lf 3408159))) (node (node (lf 128104984289417) (lf 123158389555296) (lf 1044949473765949476) (lf 128104984289417)) (node (lf 130305886871749) (lf 92369580949534) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 8855446057362144362542) (lf 15906726059) (lf 15906726059)) (node (lf 3408215) (lf 138002669158422) (lf 3408215) (lf 3408215)))) (node (node (node (lf 109962438189190) (lf 117653516083216) (lf 1071965573368102982) (lf 109962438189190)) (node (lf 132503030833321) (lf 112162266251280) (lf 132503030833321) (lf 132503030833321)) (node (lf 118211661586583) (lf 1080959579355742254) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896979) (lf 1144037462869262432) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161207443) (lf 89620801880094) (lf 792708307113869320) (lf 14161207443)) (node (lf 8389107757) (lf 954849988058529820) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 100067639132204) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 123153624596558) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1835200) (lf 139651064447102) (lf 8781442890692871716878) (lf 1835200)) (node (lf 1646665) (lf 109964048269340) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 954862088726675502) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 1044920335097200652) (lf 3391789) (lf 3391789))) (node (node (lf 1417261) (lf 12885131280) (lf 936856486444302384) (lf 1417261)) (node (lf 8707854107422429315212) (lf 7379481342685233922078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 123158188687456) (lf 132507057873101) (lf 132507057873101)) (node (lf 3539297) (lf 891802896575283236) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1062940781927301158) (lf 1597587)) (node (lf 8707655931444491223180) (lf 963857187447488528) (lf 1062963874422947908) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 1144014371514466334) (lf 5839167571) (lf 5839167571)) (node (lf 61030076637231) (lf 12080611406) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 42334217707533) (lf 12080930844) (lf 129752774836312) (lf 42334217707533)) (node (lf 134702322458773) (lf 12885540880) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288981) (lf 12886278222) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 131954281152590) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532423) (lf 900827139401121836) (lf 936826797213990924) (lf 118208171532423)) (node (lf 1581245) (lf 98967589584924) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348696) (lf 918839888643194924) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3482023) (lf 698136016694919176) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631049378) (lf 1008916280780783688) (lf 9002893894868871446548) (lf 1026919682631049378)) (node (lf 128106595147913) (lf 123151745400860) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 963875885051199534) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 138002669092878) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 1062946279485440048) (lf 4764803079)) (node (lf 96218744414351) (lf 139649252048912) (lf 9076861042636729712710) (lf 96218744414351)) (node (lf 102762974726248130400632900) (lf 963857187447881758) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144045712696983726) (lf 139650057355388) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 43432789794827) (lf 123151745310748) (lf 1130534364192292972) (lf 43432789794827)) (node (lf 1107986125593821334) (lf 1144026463994478608) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 116559507521614) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 954873080487510088) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 729109) (lf 918841538044854318) (lf 8707655913298387664908) (lf 729109)) (node (lf 97926681115943859833552900) (lf 95662746484764) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 918828890305691692) (lf 1876131) (lf 1876131)) (node (lf 3408145) (lf 85221278679048) (lf 3408145) (lf 3408145))) (node (node (lf 8486285992611741450374) (lf 13087244366) (lf 936857584211116054) (lf 8486285992611741450374)) (node (lf 15772246155) (lf 131949717749788) (lf 15772246155) (lf 15772246155)) (node (lf 132506789388457) (lf 1008901980485697582) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359055) (lf 1130533258775068692) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 12886237200) (lf 1071964473856475204) (lf 13356032135)) (node (lf 62125695672337) (lf 900815587817930768) (lf 1108013059601662040) (lf 62125695672337)) (node (lf 65426915254343) (lf 900814494748966956) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175177961) (lf 1144026467752984652) (lf 16175177961) (lf 16175177961))) (node (node (lf 26939175837705) (lf 98966650249246) (lf 666607517547266056) (lf 26939175837705)) (node (lf 1564851) (lf 123153624596496) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 810743601981407276) (lf 8389402717) (lf 8389402717)) (node (lf 2056427) (lf 9371909871923351961676) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399830) (lf 123158390014048) (lf 6124994650483552600078) (lf 10551960982613777399830)) (node (lf 47834057990151) (lf 12080611356) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852630117) (lf 9371909854331165917228) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 1130493675819008012) (lf 3522847) (lf 3522847))) (node (node (lf 1044928033423917192) (lf 131952335093872) (lf 936845490656772134) (lf 1044928033423917192)) (node (lf 114912724033677) (lf 819749700784979998) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 1144009971320455214) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359067) (lf 1130531059885998102) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006739467) (lf 131954482479120) (lf 13959364635) (lf 1006739467)) (node (lf 1080969475564880040) (lf 123157382692880) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 135804116066455) (lf 12886376616) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 109964048318536) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946329093) (lf 95668786282531) (lf 8560172030501967134728) (lf 1946329093)) (node (lf 12685058221) (lf 86869740339228) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 954862088592457772) (lf 6510338079) (lf 6510338079)) (node (lf 16175079617) (lf 1008922873085821012) (lf 16175079617) (lf 16175079617))) (node (node (lf 417827) (lf 12885540899) (lf 114358739468302) (lf 417827)) (node (lf 57730333745223) (lf 117660629778460) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 98967724458030) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457327) (lf 1071941932861472780) (lf 3457327) (lf 3457327))) (node (node (lf 59926403915789) (lf 116553869918224) (lf 114361021169712) (lf 59926403915789)) (node (lf 52232104501263) (lf 100067639017502) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057823917) (lf 109963243012168) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260771) (lf 1044925283906158628) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 792724804284579878) (lf 90119)) (node (lf 97318390292621) (lf 139646432673808) (lf 1107999869354557488) (lf 97318390292621)) (node (lf 12322920488879339913230) (lf 1008905283181477918) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855504637150434525356) (lf 109963243389000) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11476787339) (lf 139651063988240) (lf 138004280246376) (lf 11476787339)) (node (lf 16308936883) (lf 109963377180688) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553853078) (lf 12886393000) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007157) (lf 109964048695368) (lf 2007157) (lf 2007157))) (node (node (lf 116560313360530) (lf 112161460944931) (lf 114358336815112) (lf 116560313360530)) (node (lf 12953575607) (lf 12886278172) (lf 12953575607) (lf 12953575607)) (node (lf 6375989279) (lf 1144013272942362668) (lf 6375989279) (lf 6375989279)) (node (lf 3162371) (lf 1080981566635507798) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 123158188548192) (lf 1107999867072856078) (lf 1351717)) (node (lf 57729259970569) (lf 1008916274136809500) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 100067235708974) (lf 7986864231) (lf 7986864231)) (node (lf 3244337) (lf 698140415144149006) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1107976778201088038) (lf 1409392645)) (node (lf 26941189316623) (lf 95668786282512) (lf 1062957271447437380) (lf 26941189316623)) (node (lf 16309199059) (lf 1080969474289303582) (lf 16309199059) (lf 16309199059)) (node (lf 110620845065368920025317422) (lf 116560313155668) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552835723) (lf 12886237212) (lf 135250333057112) (lf 112711552835723)) (node (lf 9002857884217955877012) (lf 12885917712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288969) (lf 12886278268) (lf 6510288969) (lf 6510288969)) (node (lf 140204310421687) (lf 116561118462036) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870386419851410) (lf 107213927071788) (lf 936830095748923404) (lf 963870386419851410)) (node (lf 614467) (lf 954857684640038940) (lf 614467) (lf 614467)) (node (lf 15101321425) (lf 105564660006956) (lf 15101321425) (lf 15101321425)) (node (lf 3211529) (lf 1130493675550572552) (lf 3211529) (lf 3211529))) (node (node (lf 1324114368157466630) (lf 1144024269602144328) (lf 8707908119275567382548) (lf 1324114368157466630)) (node (lf 1044949476249747652) (lf 1008922871206674460) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266164902) (lf 7822320302841473335342) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375433) (lf 1062934733740933134) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4764917767) (lf 13086457872) (lf 1130538758212337712) (lf 4764917767)) (node (lf 131403384938639) (lf 918828887084204048) (lf 135253889826904) (lf 131403384938639)) (node (lf 117112149942421) (lf 954849990743326750) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129722695729) (lf 117660630564950) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 96217938911371) (lf 10939760668) (lf 1108016360619688046) (lf 96217938911371)) (node (lf 499739) (lf 8322138128) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 1008922876038611028) (lf 2056415) (lf 2056415)) (node (lf 974953) (lf 1080973870054113352) (lf 974953) (lf 974953))) (node (node (lf 253979) (lf 1008913530592428078) (lf 1062963870664851468) (lf 253979)) (node (lf 8412670172896167502018) (lf 95665833492508) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 1080958476085739564) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 1130533257969762312) (lf 3375389) (lf 3375389))) (node (node (lf 128104447402149) (lf 116556554731587) (lf 8707908120375079010326) (lf 128104447402149)) (node (lf 59928551710733) (lf 100066833711134) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855486620552901755048) (lf 8265096203806836424750) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277139) (lf 792718756635082774) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1140924421) (lf 112163272884240) (lf 138002669551686) (lf 1140924421)) (node (lf 97318524526761) (lf 1008901980485435408) (lf 9076861061328427384936) (lf 97318524526761)) (node (lf 65426780905495) (lf 94569275293740) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507057660081) (lf 1008922876978135124) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1225005488064790536) (lf 918841536971112478) (lf 936831194992132104) (lf 1225005488064790536)) (node (lf 1466523) (lf 92369580179484) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 783720898397323308) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 963886874261880910) (lf 2089087) (lf 2089087))) (node (node (lf 14966579343) (lf 12886392899) (lf 6493992582353198022670) (lf 14966579343)) (node (lf 118210990497927) (lf 12214452252) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 9372026947921477763116) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 882790748511567884) (lf 3326245) (lf 3326245))) (node (node (lf 11745468587) (lf 139651063988348) (lf 1062963872409681958) (lf 11745468587)) (node (lf 121509793800333) (lf 7895981169550786134046) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 131953610621040) (lf 68727060930637) (lf 68727060930637)) (node (lf 3318163) (lf 1130538756467507222) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1130512369261789222) (lf 1204359)) (node (lf 97318390243469) (lf 98966649946128) (lf 1107982273275953200) (lf 97318390243469)) (node (lf 132506252353737) (lf 105565331374110) (lf 132506252353737) (lf 132506252353737)) (node (lf 1957999) (lf 1080976072835465292) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 11275624476) (lf 138004682899566) (lf 1155085)) (node (lf 8929043885775664726162) (lf 117659958689808) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401685) (lf 116560447733844) (lf 5973401685) (lf 5973401685)) (node (lf 134706483601589) (lf 963882483328925772) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5838659603) (lf 131954482937968) (lf 1098992667415445512) (lf 5838659603)) (node (lf 12819292335) (lf 116559507521564) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 100067101491244) (lf 15101321375) (lf 15101321375)) (node (lf 3227907) (lf 9372026976508780085344) (lf 3227907) (lf 3227907))) (node (node (lf 10773348923200854310916) (lf 12885917763) (lf 6493929535256949604372) (lf 10773348923200854310916)) (node (lf 12101532535098123534344) (lf 954875276826345500) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7986798631) (lf 1080963977804906542) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 1130494775464869902) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 1130512369932877872) (lf 4630683653)) (node (lf 91276186993368266130636814) (lf 109962437656592) (lf 1044949476047650886) (lf 91276186993368266130636814)) (node (lf 16309182611) (lf 7896107270340352737310) (lf 16309182611) (lf 16309182611)) (node (lf 140203773485231) (lf 117659824783446) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112161729912970) (lf 112163272884252) (lf 1071984265065775208) (lf 112161729912970)) (node (lf 135801968418967) (lf 1008916274136809488) (lf 135801968418967) (lf 135801968418967)) (node (lf 761939) (lf 1080973873006903368) (lf 761939) (lf 761939)) (node (lf 140204310192311) (lf 1144031965982212182) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 188437) (lf 94568939749420) (lf 936831195260567564) (lf 188437)) (node (lf 1663171) (lf 94566321848348) (lf 1663171) (lf 1663171)) (node (lf 1843409) (lf 900814491796176940) (lf 1843409) (lf 1843409)) (node (lf 3522827) (lf 1130500272620437512) (lf 3522827) (lf 3522827))) (node (node (lf 100616656707719) (lf 112158508154947) (lf 936839992024809494) (lf 100616656707719)) (node (lf 1044949476249747592) (lf 1008923970718318620) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047258185) (lf 918829986730311726) (lf 7047258185) (lf 7047258185)) (node (lf 3162443) (lf 1130485979774369812) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 13087604752) (lf 138002669535300) (lf 11208302727)) (node (lf 8781505959783715651726) (lf 1008900880973791248) (lf 1108013065641574504) (lf 8781505959783715651726)) (node (lf 1098999269653364932) (lf 1008893186271871006) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1657386792527921200) (lf 109963377229896) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 95667109314694) (lf 139646432993308) (lf 936825697433911304) (lf 95667109314694)) (node (lf 1007679) (lf 116556554731536) (lf 1007679) (lf 1007679)) (node (lf 1728667) (lf 117659019477078) (lf 1728667) (lf 1728667)) (node (lf 958553) (lf 1080976068271784012) (lf 958553) (lf 958553))) (node (node (lf 1269899) (lf 1144021519413788718) (lf 1062926485121859596) (lf 1269899)) (node (lf 1026937276964839618) (lf 109963242962972) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1990819) (lf 8265096202707324796972) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 1130537656016338952) (lf 3490077) (lf 3490077))) (node (node (lf 97318121808009) (lf 1080987066810892384) (lf 792723700276658212) (lf 97318121808009)) (node (lf 12249124504285601153036) (lf 92369580572702) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449976939) (lf 8855401021365870575662) (lf 7449976939) (lf 7449976939)) (node (lf 3424597) (lf 891797948437413910) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110512261111943) (lf 13086867472) (lf 1130531063107223622) (lf 110512261111943)) (node (lf 132503030849705) (lf 12215287824) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511405016791359471638) (lf 95668786544686) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16174948529) (lf 1144031965311123542) (lf 16174948529) (lf 16174948529))) (node (node (lf 12013707411) (lf 954849988058832926) (lf 7305658325498614562824) (lf 12013707411)) (node (lf 2056347) (lf 105563719712796) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 8855220876281263800364) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 1080981565829988430) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1835166) (lf 12214829123) (lf 936845489046159374) (lf 1835166)) (node (lf 1035937878814244998) (lf 131953610063900) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241445) (lf 900818893198131246) (lf 15638241445) (lf 15638241445)) (node (lf 3309863) (lf 138002669076492) (lf 3309863) (lf 3309863))) (node (node (lf 15772016811) (lf 95660598853648) (lf 1062940778773020710) (lf 15772016811)) (node (lf 8117504253868195217548) (lf 810743601041883166) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 12886376526) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473761) (lf 1130500274499485732) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 137999850078246) (lf 1335435)) (node (lf 130303739076749) (lf 918821190502694928) (lf 8560181070686570725444) (lf 130303739076749)) (node (lf 131956429430988) (lf 963870386419318814) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856700463) (lf 117659824472142) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 15944059559941) (lf 95668450738204) (lf 138005219770486) (lf 15944059559941)) (node (lf 103915996881045) (lf 139650191573008) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401673) (lf 139650191917182) (lf 5973401673) (lf 5973401673)) (node (lf 134706416484532) (lf 1144026468424073292) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 118208171532435) (lf 878297596391964716) (lf 8707908112678497615880) (lf 118208171532435)) (node (lf 17114325167) (lf 11275304988) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 1080963977670688812) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 129752774959212) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 109956397858883) (lf 936845489448812564) (lf 125906229502117)) (node (lf 110514274869385) (lf 112158508154908) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 918839888777412654) (lf 15638257863) (lf 15638257863)) (node (lf 3227973) (lf 891797947900542990) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 138000521166896) (lf 1006706695)) (node (lf 91277957943849737030778894) (lf 123156577386512) (lf 1107999870830952518) (lf 91277957943849737030778894)) (node (lf 64327403610181) (lf 7896125284738862252062) (lf 64327403610181) (lf 64327403610181)) (node (lf 1080995317913796782) (lf 1144037462735044704) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 25840603766799) (lf 116561319460892) (lf 1108013062084804712) (lf 25840603766799)) (node (lf 855784546461073558) (lf 1008918473160097808) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608356753915930) (lf 1008918477992099916) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280234678) (lf 1080973869248528456) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 729111) (lf 107214598946862) (lf 7305703363693911605260) (lf 729111)) (node (lf 97926681115943860034904130) (lf 105564793585692) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 7896125292435443646508) (lf 1925349) (lf 1925349)) (node (lf 3162383) (lf 1130512367248523272) (lf 3162383) (lf 3162383))) (node (node (lf 127005875364007) (lf 116561319460942) (lf 8781442895090918227990) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 1080987063388209180) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404841) (lf 9371864819434403758126) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457357) (lf 138002669142036) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 107214061027344) (lf 1130531062973005892) (lf 13355835527)) (node (lf 26941189365777) (lf 98967723819024) (lf 1062977062656868440) (lf 26941189365777)) (node (lf 9003002017000365523092) (lf 98967590600748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194345) (lf 963882482657837132) (lf 16175194345) (lf 16175194345))) (node (node (lf 9346855575561) (lf 878296495940796446) (lf 5534689829625983565832) (lf 9346855575561)) (node (lf 1548459) (lf 117656066375696) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1144037461929738336) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 9371900864724097204300) (lf 1040507) (lf 1040507))) (node (node (lf 10478164998020038606860) (lf 116560313475156) (lf 5534689832924518449166) (lf 10478164998020038606860)) (node (lf 56630687899719) (lf 117659824472092) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852597349) (lf 8265105209906579554348) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 698139315498287116) (lf 3440927) (lf 3440927))) (node (node (lf 792726454291169416) (lf 1144037461594194016) (lf 1062939679261392932) (lf 792726454291169416)) (node (lf 112713566560397) (lf 1144006674933071902) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1008901982364893230) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 85222218203158) (lf 3424599) (lf 3424599)))) (node (node (node (lf 109962438189190) (lf 123151745310736) (lf 1130534361642156102) (lf 109962438189190)) (node (lf 132504104607917) (lf 12080234512) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804116164759) (lf 95668786921518) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986896947) (lf 131953610162288) (lf 7986896947) (lf 7986896947))) (node (node (lf 7748434236364146507923) (lf 86869740642334) (lf 7305793433487435923464) (lf 7748434236364146507923)) (node (lf 8389107741) (lf 963857187447488540) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 900818893063913516) (lf 6510338135) (lf 6510338135)) (node (lf 17114734817) (lf 131949717749838) (lf 17114734817) (lf 17114734817))) (node (node (lf 303139) (lf 109964049014856) (lf 936856484162600974) (lf 303139)) (node (lf 48933166964805) (lf 112163071557660) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 963869287981432878) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 1130531059214909452) (lf 3457325) (lf 3457325))) (node (node (lf 26941055082509) (lf 109955994845200) (lf 882802289893998640) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 7527055295275178770462) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873069) (lf 131954281709680) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162467) (lf 1130512369127571492) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 873787397950750854) (lf 3482023) (lf 1130533259983028262) (lf 873787397950750854)) (node (lf 8707709976289488486540) (lf 1080950779503951888) (lf 1071971073677705284) (lf 8707709976289488486540)) (node (lf 7718232147) (lf 900825489194156062) (lf 7718232147) (lf 7718232147)) (node (lf 69826438291535) (lf 139650057355342) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42333143932933) (lf 12080144412) (lf 138004547862616) (lf 42333143932933)) (node (lf 846776247694688404) (lf 116561118134288) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510288981) (lf 116561118822484) (lf 6510288981) (lf 6510288981)) (node (lf 8523800691) (lf 12885917774) (lf 8523800691) (lf 8523800691))) (node (node (lf 118209782210711) (lf 918828887084204067) (lf 639588118806249484) (lf 118209782210711)) (node (lf 1581233) (lf 100067101212700) (lf 1581233) (lf 1581233)) (node (lf 193520556818524) (lf 105564659630124) (lf 193520556818524) (lf 193520556818524)) (node (lf 3514795) (lf 1130481580922486792) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 1080973869248479299) (lf 114359142121492) (lf 1368103)) (node (lf 128107132035269) (lf 131948912164892) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1080969475363045422) (lf 16040911015) (lf 16040911015)) (node (lf 3211591) (lf 85221681332238) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1130533260654116912) (lf 1543626759)) (node (lf 131403384971431) (lf 783720896249823248) (lf 127557308317784) (lf 131403384971431)) (node (lf 102762089264516544363790356) (lf 1144001175227056158) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974385) (lf 109964049170504) (lf 1974385) (lf 1974385))) (node (node (lf 43432789794823) (lf 123158389325852) (lf 1130537662727225452) (lf 43432789794823)) (node (lf 1107989974220062870) (lf 116553870327824) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056413) (lf 131952670539854) (lf 2056413) (lf 2056413)) (node (lf 7986913385) (lf 9371900862525073948744) (lf 7986913385) (lf 7986913385))) (node (node (lf 729097) (lf 95668451000366) (lf 936856484028383244) (lf 729097)) (node (lf 117111747322053) (lf 954858784151683100) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 9371864818334892130348) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 137997836812296) (lf 3440913) (lf 3440913))) (node (node (lf 8486322021408760414342) (lf 139646433083459) (lf 114359276339222) (lf 8486322021408760414342)) (node (lf 1053954476615417994) (lf 1144046255204073500) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 128108474212521) (lf 1080959575597367342) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408207) (lf 1130534358286712852) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7305658333200028598407) (lf 12885450768) (lf 1130534361507938372) (lf 7305658333200028598407)) (node (lf 1369121227842879504) (lf 918829986595848208) (lf 1071986461069115480) (lf 1369121227842879504)) (node (lf 48934106488855) (lf 94569274916908) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856721) (lf 116560447045710) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035244958226898321416) (lf 105564056305694) (lf 8707529810309797806088) (lf 10035244958226898321416)) (node (lf 1564843) (lf 1144037459110920208) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 819750801236148268) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347548) (lf 8855446073854818779212) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960982613777399822) (lf 12080930940) (lf 6493929531958414721038) (lf 10551960982613777399822)) (node (lf 98531217785703672605851654) (lf 139650057355292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 8855446056262632734764) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 747682759690207244) (lf 3178789) (lf 3178789))) (node (node (lf 1044931881915957384) (lf 131949717749827) (lf 792724799788285990) (lf 1044931881915957384)) (node (lf 130306960662733) (lf 864785697058684958) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 12886393012) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 1062934734277804054) (lf 3391835) (lf 3391835)))) (node (node (node (lf 80396297311661228071944203) (lf 10939760656) (lf 13959913560) (lf 80396297311661228071944203)) (node (lf 1080969475564863656) (lf 131953475846160) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1108007568553951430) (lf 112162267005004) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880275) (lf 954873085050912840) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704491029) (lf 107214062026798) (lf 8707745983091911983112) (lf 5704491029)) (node (lf 1564735) (lf 94569274638364) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 963869287847215148) (lf 6376054863) (lf 6376054863)) (node (lf 17047617760) (lf 1080980467123880020) (lf 17047617760) (lf 17047617760))) (node (node (lf 1351843) (lf 12886237262) (lf 1044949472289554446) (lf 1351843)) (node (lf 48933166964745) (lf 131954281152540) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1144013273076580398) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 1130534357749841932) (lf 3506479) (lf 3506479))) (node (node (lf 90671650296583557193433100) (lf 117653515763728) (lf 1044949474571255856) (lf 90671650296583557193433100)) (node (lf 61028197523471) (lf 900818892124389406) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057627309) (lf 954873084245606472) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309923) (lf 1062939682415673380) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 548871) (lf 3342697) (lf 882796796832153638) (lf 548871)) (node (lf 130304007577771) (lf 92369580179472) (lf 1044931877553242160) (lf 130304007577771)) (node (lf 123709085556937) (lf 1080962877219536926) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080994218401956012) (lf 1144024268595511368) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13624270987) (lf 89620801110044) (lf 129756331991148) (lf 13624270987)) (node (lf 12282388627) (lf 112162400469008) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 109963377967176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566579) (lf 1144024269400817736) (lf 8389566579) (lf 8389566579))) (node (node (lf 14228553877) (lf 112163273637964) (lf 1044949471886901256) (lf 14228553877)) (node (lf 12953575599) (lf 109962437656604) (lf 12953575599) (lf 12953575599)) (node (lf 8523603999) (lf 105565331488812) (lf 8523603999) (lf 8523603999)) (node (lf 3187075) (lf 9372026971011221946454) (lf 3187075) (lf 3187075))) (node (node (lf 1315106069726666786) (lf 131954281570416) (lf 1044913185855569934) (lf 1315106069726666786)) (node (lf 57730333745161) (lf 1080973869248479260) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 954863188238303278) (lf 7449927751) (lf 7449927751)) (node (lf 3359035) (lf 1130485979371716622) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 1130538757541249062) (lf 2483134469)) (node (lf 61026184060967) (lf 12080971792) (lf 8707908145663846449220) (lf 61026184060967)) (node (lf 14295916691) (lf 105563720482846) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 1144030865665278036) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11543879818) (lf 12885450780) (lf 138005219033176) (lf 11543879818)) (node (lf 1098981675319459988) (lf 139650862661648) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 794713) (lf 139650863005822) (lf 794713) (lf 794713)) (node (lf 135805995245751) (lf 1144030866470584404) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963870385950048390) (lf 954870334929666092) (lf 666609716570521612) (lf 963870385950048390)) (node (lf 680003) (lf 963864884028997660) (lf 680003) (lf 680003)) (node (lf 1843423) (lf 1144019870012129324) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 747682759421771784) (lf 3227913) (lf 3227913))) (node (node (lf 100617059377319) (lf 112155421147203) (lf 936838892513165334) (lf 100617059377319)) (node (lf 936859236700815496) (lf 1080980466318344220) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1908841) (lf 8855337970971087274030) (lf 1908841) (lf 1908841)) (node (lf 3408201) (lf 1071941932995690510) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4765048839) (lf 89620801110032) (lf 891820488761327684) (lf 4765048839)) (node (lf 7010555477762724118670) (lf 94563234840592) (lf 1062977069367787624) (lf 7010555477762724118670)) (node (lf 134705007206597) (lf 8855401012569777553438) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657386792662171752) (lf 131954281726064) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 96217938911367) (lf 8322048028) (lf 1130538762373087342) (lf 96217938911367)) (node (lf 1007677) (lf 139646433083408) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 1080980470076670036) (lf 1826971) (lf 1826971)) (node (lf 974937) (lf 9372026963314640552008) (lf 974937) (lf 974937))) (node (node (lf 221195) (lf 1080971124630487086) (lf 1071971069919608844) (lf 221195)) (node (lf 954875284611965122) (lf 1144009971319816220) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1925315) (lf 94566322126892) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 1071941932593037320) (lf 3391773) (lf 3391773))) (node (node (lf 97318121824393) (lf 116561319788628) (lf 9076861016248450646038) (lf 97318121824393)) (node (lf 59928551661581) (lf 105564391850014) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 954858786836348974) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342675) (lf 1130500273559961622) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4899020805) (lf 5234778128) (lf 108862053744710) (lf 4899020805)) (node (lf 106114751783085) (lf 1080959575597105168) (lf 9076897090125446414440) (lf 106114751783085)) (node (lf 103367511432038939215151174) (lf 100067236446254) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175145169) (lf 1008923976489762902) (lf 16175145169) (lf 16175145169))) (node (node (lf 1543675923) (lf 89620801503262) (lf 675614716802023432) (lf 1543675923)) (node (lf 2056371) (lf 774706000279355420) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 7822203208151649861676) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902529118) (lf 1080980466318344270) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140077751713934) (lf 109964250497096) (lf 936839991487938574) (lf 8191210140077751713934)) (node (lf 127008023044231) (lf 116560447045660) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906709733) (lf 1144008871808827436) (lf 15906709733) (lf 15906709733)) (node (lf 3162407) (lf 891797947766325260) (lf 3162407) (lf 3162407))) (node (node (lf 11611234443) (lf 86863432089616) (lf 1071971071664439334) (lf 11611234443)) (node (lf 130305886822541) (lf 8264916051025648255006) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 12215287932) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375457) (lf 747687708499165220) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 114360350629926) (lf 1335431)) (node (lf 130304007577765) (lf 100066161573904) (lf 9076843016143592292400) (lf 130304007577765)) (node (lf 1080987069898653896) (lf 900819991636017182) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856897071) (lf 112162266644556) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 15944059559947) (lf 13087604764) (lf 134154378502260) (lf 15944059559947)) (node (lf 99517816152213) (lf 123157516910608) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288983) (lf 117659959361622) (lf 6510288983) (lf 6510288983)) (node (lf 134705544077493) (lf 1008918479602712652) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5838725143) (lf 11275624572) (lf 1107999866670202888) (lf 5838725143)) (node (lf 12819292319) (lf 117659019165724) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 954863188104085548) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 1144037459111149664) (lf 3293443) (lf 3293443))) (node (node (lf 99517413531813) (lf 139650862964862) (lf 936831195797438484) (lf 99517413531813)) (node (lf 12101532535098123517960) (lf 963882476215304220) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 6912794663) (lf 100067236085806) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 792718756098211854) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 114361021718576) (lf 4630814725)) (node (lf 91277957880799342247591950) (lf 11274928144) (lf 1062963874557165638) (lf 91277957880799342247591950)) (node (lf 1744981) (lf 8855337962174994251806) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 1144031965176905814) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13691617421) (lf 5235040284) (lf 1130534363923857512) (lf 13691617421)) (node (lf 105015642742935) (lf 109959484866576) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 109962438082632) (lf 761931) (lf 761931)) (node (lf 135805189939383) (lf 123158188228704) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5972877333) (lf 107213927448620) (lf 738667310608580620) (lf 5972877333)) (node (lf 1728707) (lf 1144008871808172060) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 9371846803936382615596) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 882790748243132424) (lf 3178765) (lf 3178765))) (node (node (lf 127005875314855) (lf 112163273277516) (lf 8781397859094644441110) (lf 127005875314855)) (node (lf 1044949476249731208) (lf 1080981565829988380) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7584161865) (lf 7896125293534955274286) (lf 7584161865) (lf 7584161865)) (node (lf 3244363) (lf 1130494775867523092) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355786375) (lf 94568939094032) (lf 107762542116932) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 1080958476085461008) (lf 1071986467645800556) (lf 8781505959783715618958)) (node (lf 990909030104334484) (lf 9371954882630858309662) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192107241) (lf 1008916279908368456) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95668115988618) (lf 139651063988252) (lf 630578720528236552) (lf 95668115988618)) (node (lf 94905178124558540946620442) (lf 1144030862041055248) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 1144031964371599446) (lf 2056395) (lf 2056395)) (node (lf 860249) (lf 112158508171340) (lf 860249) (lf 860249))) (node (node (lf 10478020865789331144716) (lf 12886376611) (lf 1098955282677694476) (lf 10478020865789331144716)) (node (lf 1630279) (lf 112162266251292) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 8855392013067104190508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 1107970729612066824) (lf 3522845) (lf 3522845))) (node (node (lf 128104984289445) (lf 1080987068958376032) (lf 936857585150640164) (lf 128104984289445)) (node (lf 114912724082885) (lf 954855490583167006) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 963865986091106350) (lf 16040960235) (lf 16040960235)) (node (lf 3539285) (lf 1130512368188047382) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11275411590) (lf 116553870237712) (lf 1062958374113345606) (lf 11275411590)) (node (lf 132504104607919) (lf 12886376464) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215052822) (lf 954858789789138990) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8892402629997261095088) (lf 1080987068085960800) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161191059) (lf 963857187447791646) (lf 936839991085285384) (lf 14161191059)) (node (lf 9224227824150015983770) (lf 900806791724777500) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 783720901484331052) (lf 14832804045) (lf 14832804045)) (node (lf 115457101795695841518534718) (lf 117656066375758) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15033958558) (lf 13087719548) (lf 792711605648752654) (lf 15033958558)) (node (lf 8486466154191170060422) (lf 12214829084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 918833291707645998) (lf 16443613413) (lf 16443613413)) (node (lf 3326247) (lf 85221547114508) (lf 3326247) (lf 3326247))) (node (node (lf 15771984011) (lf 12079824912) (lf 1071947978161979430) (lf 15771984011)) (node (lf 8707800064226900869260) (lf 819750800296624158) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824881924623630630988) (lf 116561118920788) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3490145) (lf 882795697320525860) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597579) (lf 3375473) (lf 1044926383417786406) (lf 1597579)) (node (lf 6936768500368374268044) (lf 86866653331472) (lf 114362363347012) (lf 6936768500368374268044)) (node (lf 131956429430984) (lf 1080963976731164702) (lf 131956429430984) (lf 131956429430984)) (node (lf 69826438324303) (lf 123157382692942) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 24740957921293) (lf 107214061027356) (lf 127553751547992) (lf 24740957921293)) (node (lf 134702859460773) (lf 109964048269328) (lf 134702859460773) (lf 134702859460773)) (node (lf 729175) (lf 109964049055816) (lf 729175) (lf 729175)) (node (lf 1103514964915290292) (lf 116561118134350) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782145171) (lf 98967590559788) (lf 9003074032256896827400) (lf 118209782145171)) (node (lf 17114325151) (lf 139649252048924) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 100067101868076) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424517) (lf 698134917183275016) (lf 3424517) (lf 3424517))) (node (node (lf 1026915284316102818) (lf 954873085252239432) (lf 792714904183635988) (lf 1026915284316102818)) (node (lf 128107132035271) (lf 1144026463994478620) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 105564793847854) (lf 15638257831) (lf 15638257831)) (node (lf 3293509) (lf 1130512367651176462) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1044931880975925296) (lf 1543577607)) (node (lf 97318524477583) (lf 131952670539792) (lf 1044943972181147718) (lf 97318524477583)) (node (lf 48933972254741) (lf 8855355976573503766558) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144046262788374702) (lf 131953475944560) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 43432789811215) (lf 117653516083228) (lf 1130538761970434152) (lf 43432789811215)) (node (lf 1107989974220161190) (lf 1080976068271767568) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 112161461338188) (lf 1827037) (lf 1827037)) (node (lf 1112522164304265398) (lf 109959484915784) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 172041) (lf 105564794544174) (lf 936845488911941644) (lf 172041)) (node (lf 97926681079912863791333380) (lf 900815587817930780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 8265060173910305767468) (lf 1990885) (lf 1990885)) (node (lf 3244303) (lf 114359612276744) (lf 3244303) (lf 3244303))) (node (node (lf 127005338427527) (lf 117653516173379) (lf 936856484699471894) (lf 127005338427527)) (node (lf 15772262603) (lf 123153624596508) (lf 15772262603) (lf 15772262603)) (node (lf 128108608430249) (lf 954858784151945262) (lf 128108608430249) (lf 128108608430249)) (node (lf 3490125) (lf 137998642118676) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208417415) (lf 12080930832) (lf 1062957274601717828) (lf 11208417415)) (node (lf 62125695688749) (lf 100067235446800) (lf 1071984262045827160) (lf 62125695688749)) (node (lf 1098999269653250196) (lf 100067102228524) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 132507192074449) (lf 1080976072969683020) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 26939175854093) (lf 783715955963707422) (lf 6493920521460625080328) (lf 26939175854093)) (node (lf 1548443) (lf 1144031961552699408) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 131952670638192) (lf 6510321749) (lf 6510321749)) (node (lf 2089211) (lf 8855401037858544992332) (lf 2089211) (lf 2089211))) (node (node (lf 1302559) (lf 116561320247380) (lf 936830095883141134) (lf 1302559)) (node (lf 47833655336967) (lf 123157382692892) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258181) (lf 8855401020266358947884) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 698140415009931276) (lf 3473695) (lf 3473695))) (node (node (lf 1044931881915957412) (lf 1144037463741677664) (lf 1107975676206186532) (lf 1044931881915957412)) (node (lf 130305886871693) (lf 6420241643651337650206) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 9371954891426951331886) (lf 16040943787) (lf 16040943787)) (node (lf 3473751) (lf 137998776336406) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13423149193) (lf 123158389325840) (lf 1130537660177088582) (lf 13423149193)) (node (lf 1080961229026328744) (lf 116560312827920) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 135804653068487) (lf 1144009974139043886) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 139650191573116) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 1144001175226966046) (lf 936856483759947784) (lf 1220629)) (node (lf 12953559221) (lf 1008893184392282140) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 918833291573428268) (lf 6510338127) (lf 6510338127)) (node (lf 17114734785) (lf 1144046255204073550) (lf 17114734785) (lf 17114734785))) (node (node (lf 319523) (lf 109964048269379) (lf 936857583674245134) (lf 319523)) (node (lf 57729259987013) (lf 12885540892) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 1008905284255219758) (lf 16443547813) (lf 16443547813)) (node (lf 3359023) (lf 1062934733606715404) (lf 3359023) (lf 3359023))) (node (node (lf 59926672416805) (lf 112155286536208) (lf 936857585955946544) (lf 59926672416805)) (node (lf 43435743043599) (lf 783713201815928862) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307900154029) (lf 12886376572) (lf 130307900154029) (lf 130307900154029)) (node (lf 3195235) (lf 90170356072484) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 872488965) (lf 3539313) (lf 1071947981182058534) (lf 872488965)) (node (lf 8707709974640019669132) (lf 86869740339216) (lf 1098992671441977412) (lf 8707709974640019669132)) (node (lf 5839151123) (lf 918839887703670814) (lf 5839151123) (lf 5839151123)) (node (lf 69826438291503) (lf 963886880570130516) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42334217805837) (lf 13087703068) (lf 130852286480472) (lf 42334217805837)) (node (lf 1098981675319574692) (lf 117660629778448) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5973385289) (lf 117660630450262) (lf 5973385289) (lf 5973385289)) (node (lf 8523800663) (lf 139650862661710) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782145159) (lf 918828892922937388) (lf 8559928838321111941132) (lf 118209782145159)) (node (lf 1597507) (lf 105564659351580) (lf 1597507) (lf 1597507)) (node (lf 193520556818520) (lf 954868685662224428) (lf 193520556818520) (lf 193520556818520)) (node (lf 3547567) (lf 1130484879457419272) (lf 3547567) (lf 3547567))) (node (node (lf 1324083581831888902) (lf 109959484866627) (lf 1044949472692207636) (lf 1324083581831888902)) (node (lf 114912455598217) (lf 8322138140) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 105564794224686) (lf 16577781959) (lf 16577781959)) (node (lf 3227975) (lf 137998239465486) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617368583) (lf 3473791) (lf 1071953478740197424) (lf 2617368583)) (node (lf 131403384971407) (lf 98967589584912) (lf 129756331606104) (lf 131403384971407)) (node (lf 102762974726248130400632852) (lf 7896161313535881281566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 112163072426060) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43433863667727) (lf 131952334995484) (lf 1108015261108060268) (lf 43433863667727)) (node (lf 9076653868811560468630) (lf 117653516173328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 11275305038) (lf 1810587) (lf 1810587)) (node (lf 7986913369) (lf 8265105225299742343240) (lf 7986913369) (lf 7986913369))) (node (node (lf 1261056275651919880) (lf 1008901980485435427) (lf 936857583540027404) (lf 1261056275651919880)) (node (lf 125907840344261) (lf 963865983540641820) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 954857684640317484) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 1044920334828765192) (lf 3457297) (lf 3457297))) (node (node (lf 8486322024707295297670) (lf 1008922877850550356) (lf 1062963871335940118) (lf 8486322024707295297670)) (node (lf 1679437) (lf 139646433460252) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 95665833754670) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457359) (lf 738675561106538518) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 109962102112272) (lf 1107993270875504708) (lf 1122313)) (node (lf 1369155862660497452) (lf 95662746484752) (lf 1108015258624950360) (lf 1369155862660497452)) (node (lf 65426915254295) (lf 954857690277511212) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057856689) (lf 123157516910670) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1224988445433233416) (lf 105563720015902) (lf 6124994647185017716744) (lf 1224988445433233416)) (node (lf 1564827) (lf 131949717749776) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 864786797509853228) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675347516) (lf 1080976069077368908) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10671546511) (lf 13087703164) (lf 936831195394785294) (lf 10671546511)) (node (lf 98531217821732469624815622) (lf 12886392860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1008900882853265452) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 1130494775330652172) (lf 3195173) (lf 3195173))) (node (node (lf 1044931881915941000) (lf 131954482577520) (lf 936856485773213734) (lf 1044931881915941000)) (node (lf 121510062301325) (lf 7379472335485979164702) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727060930667) (lf 112162401321036) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440987) (lf 1071941933532561430) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9597722763) (lf 8322048016) (lf 13959651416) (lf 9597722763)) (node (lf 1466419) (lf 12080611344) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 123157383282784) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880243) (lf 963880284305670216) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283283) (lf 12215189539) (lf 936857583271591944) (lf 117110136283283)) (node (lf 4228243487) (lf 95668786282524) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 1008905284121002028) (lf 8523604055) (lf 8523604055)) (node (lf 17047617728) (lf 9372026969911710318676) (lf 17047617728) (lf 17047617728))) (node (node (lf 1368227) (lf 12885540931) (lf 1062963870799069198) (lf 1368227)) (node (lf 57729259986953) (lf 12885917724) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 105565331505198) (lf 7449944167) (lf 7449944167)) (node (lf 3522863) (lf 1130537656284774412) (lf 3522863) (lf 3522863))) (node (node (lf 90673421238059478307651620) (lf 123151744991248) (lf 1062963873080770608) (lf 90673421238059478307651620)) (node (lf 12322920488879339946054) (lf 918833290633904158) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 130307497500845) (lf 963880283500363848) (lf 130307497500845) (lf 130307497500845)) (node (lf 3342691) (lf 1130533259848810532) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 1130511269750145062) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 774706000279355408) (lf 1062946276331159600) (lf 95119232770189)) (node (lf 132505178579145) (lf 98966650716190) (lf 132505178579145) (lf 132505178579145)) (node (lf 1067481769849749676) (lf 963882482523619404) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13624500363) (lf 86865915133980) (lf 138004548681836) (lf 13624500363)) (node (lf 16308953267) (lf 12214452240) (lf 16308953267) (lf 16308953267)) (node (lf 53332287348821) (lf 112162401222732) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566565) (lf 112163071574092) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 116561320149076) (lf 1062963870396416008) (lf 1237015)) (node (lf 12953575583) (lf 112161460944924) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 900819992575541292) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 1144031961553010774) (lf 3195139) (lf 3195139))) (node (node (lf 10773348923200854310916) (lf 131954281152579) (lf 1062927584633487374) (lf 10773348923200854310916)) (node (lf 12101532535098123534404) (lf 1144024264971190300) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449927719) (lf 963870387493060654) (lf 7449927719) (lf 7449927719)) (node (lf 3391803) (lf 738675560569667598) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 882802294390292528) (lf 4630618117)) (node (lf 61026184060943) (lf 12215189520) (lf 9076861041537218084932) (lf 61026184060943)) (node (lf 16309215443) (lf 900806792127774750) (lf 16309215443) (lf 16309215443)) (node (lf 132507192058031) (lf 1008923976355545174) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13691363466) (lf 109955995164700) (lf 1062977065811017832) (lf 13691363466)) (node (lf 100617327796375) (lf 109956397858832) (lf 100617327796375) (lf 100617327796375)) (node (lf 729161) (lf 109962437705800) (lf 729161) (lf 729161)) (node (lf 140204310323415) (lf 1080981571198910550) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870386419851398) (lf 1008913530458210348) (lf 8707529812508821061644) (lf 963870386419851398)) (node (lf 1614019) (lf 1008900880973791260) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 900814488709169196) (lf 15101305041) (lf 15101305041)) (node (lf 3293449) (lf 1130494775062216712) (lf 3293449) (lf 3293449))) (node (node (lf 96218610196615) (lf 112163272900684) (lf 6494001593950499291158) (lf 96218610196615)) (node (lf 8560226109437932765320) (lf 116556554731548) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584161895) (lf 900815591307804718) (lf 7584161895) (lf 7584161895)) (node (lf 3424585) (lf 1130534357884059662) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597689991) (lf 86865915133968) (lf 1130512371275055172) (lf 9597689991)) (node (lf 8781505959783715651750) (lf 954857684640038928) (lf 1071984268622545000) (lf 8781505959783715651750)) (node (lf 121510330671253) (lf 963857189998084126) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792662171696) (lf 12886392956) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 783713206178758790) (lf 13087244316) (lf 1108019659154571380) (lf 783713206178758790)) (node (lf 516139) (lf 1008922871206674448) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 116559507849300) (lf 1728715) (lf 1728715)) (node (lf 7852597337) (lf 1144024264971616328) (lf 7852597337) (lf 7852597337))) (node (node (lf 1302683) (lf 95668451377198) (lf 1107999866938638348) (lf 1302683)) (node (lf 1026932878649893058) (lf 12215287836) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925283) (lf 1144008871808450604) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 1130534357481406472) (lf 3440925) (lf 3440925))) (node (node (lf 128104984289447) (lf 117656066375747) (lf 936839992964333604) (lf 128104984289447)) (node (lf 12249124504285601153092) (lf 900812295054622750) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1080992019110232232) (lf 9371900848231422787630) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3375445) (lf 882790749182656534) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4899086345) (lf 10939383824) (lf 138001997561926) (lf 4899086345)) (node (lf 132503030849709) (lf 95665833492496) (lf 132503030849709) (lf 132503030849709)) (node (lf 103366625961301253300994070) (lf 105564794585134) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175145137) (lf 1080981570527821910) (lf 16175145137) (lf 16175145137))) (node (node (lf 5570207763) (lf 86866653634590) (lf 8707538817509052563464) (lf 5570207763)) (node (lf 1400987) (lf 98966649946140) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 7895990184446622285868) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902529086) (lf 116556554731598) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15101075615) (lf 117660831891542) (lf 747675609374965774) (lf 15101075615)) (node (lf 1035945575462789314) (lf 117659958689820) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443580645) (lf 100067639148590) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 1130512367516958732) (lf 3211559) (lf 3211559))) (node (node (lf 15772000427) (lf 11274518544) (lf 1098992669428711462) (lf 15772000427)) (node (lf 130306960629901) (lf 8855211861385427648542) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722466349) (lf 109964049154120) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408225) (lf 1130494776941264932) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 138002669289510) (lf 1597575)) (node (lf 103915728511117) (lf 105563719712784) (lf 936857587298123844) (lf 103915728511117)) (node (lf 123159329734856) (lf 918834390145531934) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826572574799) (lf 1144026467618766924) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 24740957888523) (lf 94568939094044) (lf 138005085552756) (lf 24740957888523)) (node (lf 134702322573477) (lf 131953610063888) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288983) (lf 123157517500512) (lf 6510288983) (lf 6510288983)) (node (lf 134706416615636) (lf 1080976073640771660) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 47830836371475) (lf 13087604860) (lf 1044909887320686600) (lf 47830836371475)) (node (lf 17114325175) (lf 123156577386524) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 963870387358842924) (lf 14967038111) (lf 14967038111)) (node (lf 3326211) (lf 1144046255204171888) (lf 3326211) (lf 3326211))) (node (node (lf 125905692598437) (lf 139650862661699) (lf 675621313871790100) (lf 125905692598437)) (node (lf 114912455614661) (lf 1008918473160097820) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 1144014372588208174) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 882790748645785614) (lf 3178821) (lf 3178821)))) (node (node (node (lf 78582687194285503361908741) (lf 3441021) (lf 138002669371440) (lf 78582687194285503361908741)) (node (lf 91277957943850287122169870) (lf 116559507521552) (lf 1071971073811923014) (lf 91277957943850287122169870)) (node (lf 64327135158341) (lf 900806795214782494) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144046262788374758) (lf 1080987067951743072) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1171471) (lf 13086867484) (lf 1099005862830047336) (lf 1171471)) (node (lf 135802505322663) (lf 1144024264971190288) (lf 135802505322663) (lf 135802505322663)) (node (lf 778323) (lf 1144024267790205000) (lf 778323) (lf 778323)) (node (lf 1144050111280365782) (lf 131954281250928) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 188425) (lf 1144008871808172067) (lf 9076536751577721241612) (lf 188425)) (node (lf 1613893) (lf 98967723819036) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 918828887218683948) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 1130511267736879112) (lf 3195149) (lf 3195149))) (node (node (lf 127004935774343) (lf 1144026468625399884) (lf 936845489583030294) (lf 127004935774343)) (node (lf 1663051) (lf 117656066375708) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 8265060175009817395246) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375437) (lf 792718756500865044) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10134610055) (lf 107213926793232) (lf 138001863344196) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 94566321848336) (lf 1099008065410072684) (lf 8781505959233624260750)) (node (lf 1098999269653364884) (lf 1080950780309930014) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175194349) (lf 109963377606728) (lf 16175194349) (lf 16175194349))) (node (node (lf 95668115988614) (lf 774708756708950046) (lf 936826796945555464) (lf 95668115988614)) (node (lf 1564861) (lf 1008923970718318608) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1080987067146436704) (lf 1663131) (lf 1663131)) (node (lf 1693418338862825560) (lf 1144026463994495052) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10478164980977407000588) (lf 112163273736268) (lf 9003056020057410568204) (lf 10478164980977407000588)) (node (lf 47834058006599) (lf 12080234524) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 954857687324721196) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 1130538755527983112) (lf 3359007) (lf 3359007))) (node (node (lf 128104447385737) (lf 123156242071648) (lf 114360215863332) (lf 128104447385737)) (node (lf 114912724082829) (lf 963862689837924382) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 9371909855430677545006) (lf 15906726091) (lf 15906726091)) (node (lf 3359063) (lf 114359612391446) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13422895238) (lf 116561319460880) (lf 1130533262130511942) (lf 13422895238)) (node (lf 106114751766697) (lf 109963242962960) (lf 106114751766697) (lf 106114751766697)) (node (lf 135804116164807) (lf 1008901985317683246) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913395) (lf 123157517140064) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 1080950779504255006) (lf 936845488643506184) (lf 12013723795)) (node (lf 4094009373) (lf 918821190502694940) (lf 4094009373) (lf 4094009373)) (node (lf 123160135106764) (lf 9371729710346070769708) (lf 123160135106764) (lf 123160135106764)) (node (lf 17114783983) (lf 1144031961552699470) (lf 17114783983) (lf 17114783983))) (node (node (lf 15033958558) (lf 139650191573059) (lf 8560081961807954444302) (lf 15033958558)) (node (lf 1035945575395639430) (lf 139650191573020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 98967724081198) (lf 15906676933) (lf 15906676933)) (node (lf 3375405) (lf 137998105247756) (lf 3375405) (lf 3375405))) (node (node (lf 8633859947400709554314) (lf 12214042640) (lf 9076861025044543668262) (lf 8633859947400709554314)) (node (lf 8707854109071898132620) (lf 864786796570329118) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 117660630548566) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3514795) (lf 1130511269615927332) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1130531060959739942) (lf 1335443)) (node (lf 8707709976289488486564) (lf 954849988058529808) (lf 1044949475913433156) (lf 8707709976289488486564)) (node (lf 1728595) (lf 100066162343966) (lf 1728595) (lf 1728595)) (node (lf 69826438324271) (lf 131953475846222) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 42333143965709) (lf 12079882268) (lf 138004279394392) (lf 42333143965709)) (node (lf 134702859460757) (lf 112163071557648) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287332425) (lf 112163072311372) (lf 53332287332425) (lf 53332287332425)) (node (lf 134705476960436) (lf 117660629778510) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 100615985488007) (lf 105564660326444) (lf 9076861008551869251592) (lf 100615985488007)) (node (lf 1581247) (lf 783720896249823260) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348696) (lf 900825490133680172) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3449251) (lf 1130480481410842632) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682362613922) (lf 963880277192015939) (lf 936856484565254164) (lf 1026919682362613922)) (node (lf 114912455614601) (lf 117653516173340) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 954868685796442158) (lf 16577847527) (lf 16577847527)) (node (lf 3342661) (lf 114359612325902) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 1130531061630828592) (lf 2617319431)) (node (lf 131403519221927) (lf 11275304976) (lf 1107994367903858758) (lf 131403519221927)) (node (lf 64327135043605) (lf 918821193724297246) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788341934) (lf 1144046258828066928) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 43433863553039) (lf 123156241842204) (lf 1071986464089030764) (lf 43433863553039)) (node (lf 1107989974220161174) (lf 112158508154896) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810643) (lf 1144026466813460556) (lf 1810643) (lf 1810643)) (node (lf 1144050110474928310) (lf 1144024264971239496) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 5972860937) (lf 900827139535339566) (lf 792710506137124876) (lf 5972860937)) (node (lf 97926681115941660810297348) (lf 918829986595848220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 8855355984270085161004) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 138002669043720) (lf 3375377) (lf 3375377))) (node (node (lf 6715398561535624495238) (lf 8322138179) (lf 8560172038198548529174) (lf 6715398561535624495238)) (node (lf 13758980235) (lf 1144037459110920220) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 963865983540903982) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539277) (lf 1130531059751780372) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13355901063) (lf 13087703056) (lf 1130533261996294212) (lf 13355901063)) (node (lf 62125695688721) (lf 105564793585680) (lf 1099005860212703320) (lf 62125695688721)) (node (lf 1761367) (lf 105564660367404) (lf 1761367) (lf 1761367)) (node (lf 16175194321) (lf 112162400862284) (lf 16175194321) (lf 16175194321))) (node (node (lf 26939175854089) (lf 783713201077731358) (lf 936830095480487944) (lf 26939175854089)) (node (lf 2056381) (lf 1080987063388209168) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 139649252049020) (lf 6510321741) (lf 6510321741)) (node (lf 2056435) (lf 963882478765523020) (lf 2056435) (lf 2056435))) (node (node (lf 10551960965571011592206) (lf 123157382692931) (lf 666610816082149390) (lf 10551960965571011592206)) (node (lf 56630687948871) (lf 131953475846172) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258149) (lf 963864886579478572) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 738675560435449868) (lf 3490079) (lf 3490079))) (node (node (lf 8560081976655523119240) (lf 131949717749795) (lf 9076861023945032040484) (lf 8560081976655523119240)) (node (lf 130306155323589) (lf 810742501530239006) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 1080959576402952238) (lf 15772246187) (lf 15772246187)) (node (lf 3490135) (lf 1044920335768289302) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1138699) (lf 131948912074768) (lf 1130538759688732742) (lf 1138699)) (node (lf 1080969475564880044) (lf 117659824472080) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122609976533143) (lf 12215287976) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662547) (lf 918844288031883336) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946329107) (lf 94569275613228) (lf 882780299661443080) (lf 1946329107)) (node (lf 12953559213) (lf 1080950779503951900) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 98967589863468) (lf 8523620447) (lf 8523620447)) (node (lf 17114603713) (lf 139646433460302) (lf 17114603713) (lf 17114603713))) (node (node (lf 352291) (lf 112163071557699) (lf 891790797451083790) (lf 352291)) (node (lf 40136939708425) (lf 116561118134300) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 1080962878293278766) (lf 15369543845) (lf 15369543845)) (node (lf 3408175) (lf 1130533258238197772) (lf 3408175) (lf 3408175))) (node (node (lf 59926672416781) (lf 5234720784) (lf 8707755012281399296048) (lf 59926672416781)) (node (lf 61028197556239) (lf 7895990176750040891422) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057823949) (lf 139650863104126) (lf 132507057823949) (lf 132507057823949)) (node (lf 3228003) (lf 137999715860516) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 1130534359494672422) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 1144001175226662928) (lf 1107999870696734788) (lf 8707709976289488437388)) (node (lf 102158438002440724053245970) (lf 105563720106014) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 61029808201775) (lf 1008922876843917396) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 80999653353768227677749252) (lf 12214362140) (lf 138004682096728) (lf 80999653353768227677749252)) (node (lf 1098981675319574676) (lf 123158187999248) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 729173) (lf 123158188589152) (lf 729173) (lf 729173)) (node (lf 69826975260759) (lf 963886881375436884) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 819742003734659206) (lf 918841537910636588) (lf 5534689831825006821388) (lf 819742003734659206)) (node (lf 565315) (lf 918828887084204060) (lf 565315) (lf 565315)) (node (lf 193520556802136) (lf 963875884916981804) (lf 193520556802136) (lf 193520556802136)) (node (lf 3383707) (lf 698140414741495816) (lf 3383707) (lf 3383707))) (node (node (lf 1324114368627269666) (lf 109964250021960) (lf 1062930883168370708) (lf 1324114368627269666)) (node (lf 128106595131529) (lf 139646433083420) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1144019870146347054) (lf 16577781927) (lf 16577781927)) (node (lf 3293511) (lf 1044920335231418382) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 3506559) (lf 1098975076504469552) (lf 4764852231)) (node (lf 105015105872015) (lf 100067101212688) (lf 130855843250264) (lf 105015105872015)) (node (lf 102762974726246480931749908) (lf 8265096195010743402526) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946225) (lf 12886392910) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 81604190059559036492267526) (lf 131948912074780) (lf 1099009161364930670) (lf 81604190059559036492267526)) (node (lf 516157) (lf 123151745400848) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 139649252048974) (lf 1827027) (lf 1827027)) (node (lf 974965) (lf 9371909869724328706120) (lf 974965) (lf 974965))) (node (node (lf 1269787) (lf 1008901984982138926) (lf 114358605250572) (lf 1269787)) (node (lf 125908377215173) (lf 1008901980485435420) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 963864884029276204) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 1130531058946473992) (lf 3522833) (lf 3522833))) (node (node (lf 97318121824421) (lf 1080980466318344227) (lf 1107999867609726998) (lf 97318121824421)) (node (lf 59928551710789) (lf 774711505488019486) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992019110461640) (lf 1144009971320078382) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3539279) (lf 747682760361295894) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1140924423) (lf 109955995164688) (lf 1130538759554515012) (lf 1140924423)) (node (lf 11216124826914795126800) (lf 954858784151683088) (lf 1108019656671527000) (lf 11216124826914795126800)) (node (lf 65426781003847) (lf 1008900885806055468) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175177937) (lf 131953610063950) (lf 16175177937) (lf 16175177937))) (node (node (lf 1225005488064806924) (lf 900806791725080606) (lf 6493929528659879837704) (lf 1225005488064806924)) (node (lf 2056383) (lf 1144046255204073488) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 7379481350381815316524) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675216444) (lf 9372026965513663807564) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14966579351) (lf 139650057355331) (lf 675618015336906766) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 109963377180700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 9371954890327439704108) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 792718755963994124) (lf 3227941) (lf 3227941))) (node (node (lf 1400875) (lf 139648916504700) (lf 936857585284857894) (lf 1400875)) (node (lf 130306155323533) (lf 7527046288075924013086) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478797) (lf 12215287886) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473755) (lf 1130534358420930582) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11476770955) (lf 13087244304) (lf 16846028888) (lf 11476770955)) (node (lf 12282405043) (lf 139650057355280) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951382) (lf 131953476305008) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16309182643) (lf 1008916280579457096) (lf 16309182643) (lf 16309182643))) (node (node (lf 12080816274) (lf 12886278307) (lf 891787498916200456) (lf 12080816274)) (node (lf 8523341871) (lf 12080971804) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 1080962878159061036) (lf 6376054815) (lf 6376054815)) (node (lf 17047486656) (lf 1144030862041382996) (lf 17047486656) (lf 17047486656))) (node (node (lf 1400995) (lf 116561118134339) (lf 1071971070053826574) (lf 1400995)) (node (lf 57730333745221) (lf 139650862661660) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 900819992709759022) (lf 7047274567) (lf 7047274567)) (node (lf 3178801) (lf 1107970729880502284) (lf 3178801) (lf 3178801))) (node (node (lf 90673421238059478307651596) (lf 131948911755280) (lf 1071971072335527984) (lf 90673421238059478307651596)) (node (lf 12322848423038629232654) (lf 954862087652933662) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1080994218402152652) (lf 1008916279774150728) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3178857) (lf 1071946881670430756) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p36282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46929e9c6f70d654f463f1876aa79f165c37793910a8618c29e6c5430c714f2e11281a0a793150c34753c7863e157c2198336890704ec8e74481890212fc24152f780b24bda9e2c42108fd4f0e33a85730a994f0621a83368fe70c9c3f947278b12118c1ae42bb8fc61c9a15cc2b905b20aea96fc17525bd4efe05f93bd8ed21cd640f8734a5bf160402081a286cf0ca41b342a580a60daa150c2a505a20a8234bc05925bd049e1cd85690b7d048e093800b02451a4e07480fe8c131a5c29a86928c0b18242998604a777101427583f2a7731b442718099268a17ac0ff88310ee7206c3b953b78aee06629dac44309a14ece12c871ea76301f405253af8cea1a429d6c6750ae61a429d5c30b05654e9e9cf93a724754ea60748120a74f1b2c92453a5816e184c8bf53a3a47e48ec31e923ca51708bc369928aa7431e2c402514f852203fa8a6d14f229a1b248a4514f8d9a1b2c8a7418782e600940fc8186a73f1b343649240a73b19d49c8539b81d2040a35bc07d018d02a603e80a88d671acc29e86b6a73347f48ff863d23f54e5e0be81bd8b3e06f29a1c30526854e5606581e500fa08729c9c32709d213ac1a553918b2e1bbc358538f842e087c9c6c1e5014d4e2e35886af056211f29c4c07d014d4e1e0a580a6a70b108c340533980fa0322906d33924194e0e0bf81e500354dae01c936aa70300342a6537f8b1a0d6e190835aa4bf1b24366925ea6fb0c84022835ca6f709fc176537985aa0b9c10a537782fa166c2a653758c6e1c829b9ca7d0d1229d23aec0690eba4dc641387228f07207c3c1536f8b5e06849b6c6370ffd1dfe412877ea6d70c841ad879980d21e644128720906f20dc41c87c6a657002c995536983c60912940c439105e1f2e41187ca90571b44940467b8a9a1b5c33d84d09043163c2e0418b82e64b540c5471390561c4c3f385188e2f1c5c410536789b21b6a19ac31f06694d964128798a6c712f426783eaa6c305cc0c346dd8da21b729afc04900dd4d760ea81dd034e01ba9adc2450c654d662c785bea6a71b5c9a953578e621d7a9aac63303c60bb29a9c67709a14d460f18083018d4d3e0748100a69b0ec426b83c8a69713b419d83eaa693050c17e80bd02b54d1e369869d0dc94d1617885eb0dc14d0e0f1826504954d0627185e325011c2623492d70ea51c1e00387090e0d4cfe23984d086df015c1b7533d8a361bac99dd2750fc91d06411874086df0ca423c859d06dd483690286c524194ce636693378d86482a99ac56906854cce2ab8186a663110422284d0a65f020c11c80c6a65b0574090932b80220322994c28705d94c9e13f82b4a64b057499280c6a4974c9c91d86c524954c9e36686c324854c960088120a64703a409251858d8a1b0c8c246f18daa1bc2990c327263f05ec00d531d8842134298dc39126192036412880c9f4b3e9c7d284d0a63315dc1a347958fc61e5298bc15d023e00440635315904e1d72989c15d01994c4633a86b4a61f0e54986c59326114a2607582ec8ec7057494447118e221d8a044c14b01114c2e04280c886d30ca41b4530986520daa980c5a1048d4bde19493008e9f4bdc3a753078c16092a982c3ff0e321d5236dc6d10db54a260648011023d1ef694487bca6071b540de859b0b3e1bc2980c5a106d54bfe2cf81baa5fb05f40de52fb81de047a97cc0e9023d4bde41c87e4a5eb078c12552f389da1132978c59d25df0ca41b752eda5b6146a975c3290b420dba974c17d0b4206f2973c4eb080a0faa398c81f0e613a3674686f70de63a3a746cedb0dea3a323dcc8390f71202640f8808a5cb19d434752e389d60faa970c8270f214b7e2d081ba8f9f20e43e752dd8e8a1f9a38cc7190f791dc64168770a5b749fc3f352d98f9e20e441447d78fde1f5a96bc7170fa54b563ca87e30ec14b4e17b92a8a5a31e444138800a59f051c0a580c8a59b0bfc6c852cb8b9a180295bd2b70c8d4b262cb862ea58f078c12352c58b2216fa961c1e30bfa063c10b45c98a621ac22e3c5c70a621722960c53d0a8618ba95fc5310a6618ba95ec71b10654aee04585db25514ae62cb86b0a56f20dc41c8814a56b0c0460652b3a5261794418864710331c6440c529385de4a4a958d27510514abe36985010c1e1b92956c2e1049d4aae0bf818105d94aa60f1821aa54f1d94412878ea54b0edc26852798da249e2951c04f01911d164168744a543063494fc2f904294a76195832d09a12176430885d00354a6e244841908794a6620c8468a52f03d4341844ea52b17940ff529389ce1794370529184fe4a3e0f182f905d9205e0a084e702a11c7e36882f10bca191c40a88170e3e1c4c3dc882b0dc249c62549270a51b2a9c05e8a10a4f3139c36f47f38ae60d223bec75b0c6f20943b246358c6a14ec31b40cf816a49e2066c0cd0012033a38ec71d0ef91c1638287f30a5d4a2e94386eaa513206c41e5287907a1de640d8778a50b08bc40a877590721dd2941c421089d4a0632386e1102e49fe416882aa4fb011c06452798da649e293dc8390e9d49e628181430c1e0c04375815b24ef20fc3abc7ef0ead49d641c8836a4e7022c10d5271895a1002937c2f9042d1c6e38d874aa4db050404a815324d7037c934c745105a1ce28a2d143226a18fc8a2526789ea146a28fc3b507d1147628f84a90a39) (ReplayFast.packedGroup 6 0x3fcc26853c1a7161554015880125c20cda9dec03d28894ee62c081a0a71715542d7536fa7a24f7a9a3c67528994c96992937ea68b0c2c15a53418ca6171a99ed2c128994cce06093bd03414c963d0876d8eda068211bc237262f166c0dc436d8b420db2981c59306d94b0e2cf938aa5671b449a052958da24aca936c2ef24d94a4e2c0936ea38f154499e514f8b0a4f6a41cc045238d20b617893b8904f013c98b4825809e4c923b1c04f0ec5208e0be9302903f0bc494a481b864e51a2409c05528ad1ff601994448ff718fca1b47f9806e4f823fbc32727851fbe02293e28e4f0c8439347ed81d6453a3f1c17326651f8636893448fbf13f49a34151828205420adc14302b506160b98184831305cc0c441538282054a0a6c1410299053e0a0814e86670c7c1994339863e0ce20acc14302b1055e0a18156833b05d40ce435d86420d720d0c1750341067e0ba819e8dcf1b4c37346ed8da61bb2374c6d30dd11b9636986e48fbb098c96147db8da24a4a36fc6d10dbd0d7e190835e8dc31b4437046eb8da61baa3c6c37f278101ee3c6807a8eb31e343ac474d8f1a1d3239fc78d0e7d1ed63f787ec8f171fbc3da470f8f161c3a394c78b0e511c363f1870c8f3f1f8c3cf47b390361eca3d4c81b0f511cf640d873c805f208c01747a790461e9a3c3c82d0f0d0b3641682cc8f6320b43d847ab90721eaa38ac8130e290ece40f83b28e5f209c397472b904a1caa385c8250e151c0e41287028a5f1ff429747d98ff614ba3e2c7f90a5d1f0e3fb852e89671f8425947c18fba12ca3d6c7df09651eae3ec84b28f0f1f6c259441f8f8a107a395c7c1083d1c563e1841e87671eb41d9470b8f560eca166c787059901ee395807a805f1c5401740078e16001a381c703000d1c3638680068e1f1c3c003546b8b320d9aa14c03f28514f7e02293de855f0dec15742a586520a929dbc17b276d4e1636b9384830f15740c3537f808a4dfa9a4c50326914cd61939334a65f014499740f3829203ca340c6d70d0107be0bf81ee837305f40dc43bb86560eea0ccc17b0331065e0bd8196832b05ec0ca41b782fa06da1a2c32706890d2e193834a8bb31b642ec436d86520db2145c181051505960a38164a4f30bcc93c4347864e0d1a1a1c32706854bfe02a92fe901f167440752e980b24ba298cc327263151a61ec8346a8cf0b8416d82b4a8cb046c0d280cca8c7108423d54618c7618ba10fc29105d9086610c82d3043d517e1c99308a8bb013498453c180564f02a2dc0ff002202928e7c59926110dae8e786cd06d5514e0259452a81715bca055459809201b23c4c30b25211d2e3a582cd0fde1e22a2bc0e928ad1db63c5876ca8af0ac40925455876e0fbaa29c1c500d95146023806ea89b165ca26536f82ea0894320936ea6db4db42d752ff82fa0ac497f532d80924cb2a23c08301951f2641687c8a7830c7c2aa93c0a76b0c84a234447888e4ed2a27c1750452068219bc31f066d4f6e0ba942904524f6aa26c6ef0d5d512e0698068837b01540be82b1037951262b692e4a88f116c1ae53cb82ea4f2a3e9c46509661f4c41187dca88b16049f0544381021342a20c05325dd50fe2aa857d0c8216baa1ec5cd0dde18baa19c5cf09a14bae02c92eaa81317342ff53a18e524e842d753d5a7421ca299ec6430b5d11d623a9408a3a31db4297878b0ff946962c990e986524cf2407c32900ae11e41b647f58c4614bc40788270fe91a5e276844e86d746948e885930d2e0dc419490e9009a0daa99ec37106d543a687491a527aa469434b8371261a47428e6c4f7267946968e690e9239e50cc0248133234950ee32985bea8731bbc95f51cd8d2e47341bd91ce8e6720943994811903e2042a1bc1f70ab60f14a0954358eca097aa19d1cd0d2e473c1bd90e90d2e50c61b8806e84c305d4130540383a2500aa13c15d02411e1641c878505994ff62c993fc8d2f509c34b53e182ea4f82a17c6750d5d509ea168049284e46928e3c45b238d50b624190e8a85715942e6864d0c0550a62c283fb06b5508e2a18632a38f0c842c694228d2f120c87491d1238e0ca42c9839906d511560be869688a3114425b8454a82b0114a0a54278266473aa12c2f70429471e24190e9238e47421a4c3270691471e8e6806d0392471c8e7858d008a0c8424a9423a7be4f441ae542181821e7639a879ca83f14cc319541d8ace16442e0541b898e130423d541984fe1dfe17a829a84c3068413087658efe1d92a0bc5350d5d502e193940aa82b4f649e893e8a827172c2f741a382ea068aa08c15d0191503e29f854100354f8e19093e30e4d4f469e8879ea7c74f8c3cf540d865215941c8940b87ca0d1a1f1c3e307a613429fec56927f9502623784d0a80f057435b42af80724f62154c2a9055e0bb2a02c64d27f106ee0be81baa807199c2e3540180fa032a9f3c175006e4f9a9ffc5cd0c054ff61c885bea7f70c7c0108336a7f3173431953f78c9a163c31953f58c9a18ca9f9c6590b814fc69e485fea7df1bbc31a53ed8e8a1d429b8c1eb05d91e469b88790a7d700849e353e982ea4f9e2c581a2a7cb16540e386670b814f8e3f1876b27bd4f8611181a0a7bf05d42c681a2a7bb088406853db8f3e4f440d053d98642162422c835c841f09c43804203841e080c17653d7a5c21e6a9eac057025e)) (q (ReplayFast.packedGroup 6 0x24a42f1892cabab07d4321865712513d4e29b8329064e3d4c0fb95d3923e574644895cf812e213a7a9c1491ec63d947ab855b032a07040e18f151ee200841c186430afe16bc40092e1066e10b409a81011ea557267ba8f792b924a4e7bc8f750aa20b54173821b1ebe052416e814b1eb6091c11295cd03ea3d5c0bd932100363d8c1948f65008a0dd494955cd8292052c4898911003557262be85510c7605240a5817d00360c9c1948f631eca0dd42d787ff26ca5722ae5c1f51ead57261948f6506ea50a49678f50ab8f04340ab54f58b420164a7a55c5813a054aae1c5f10bee1532ae0c4d7013a054ca8c95b2ab7f15bc2b6844aab7b1b642e984d0ab7705fc0be8244ab73044c08c801aab6f07a412555b5864e0cac1f455b389ae0f2aad7c1e1016e56baad8c3ad074a164c97755af84a60bfc310928aab5b136cac955ab89b6564cad4d2dd0a31569e27a95a589b6564cad1d2dd0a35568628e80df2b3f1cfc3f8559d8b62566e1b083a2ab33131c260847eab2f056cacac74f0a31563e135958eab270bbc04a8152ab23485c882837724554ffe32893feab1f0694124424d8b9e0eea124c24d05b609223f0c4d70e261f82ac6c1a50571562e0d29589a8ce091aac3c621045d56160f082531059560e21480f2836f01440db5581901e0db415a557f86021414375557d8ae2065238ec22f0e3a1002a9ec0f52a7955ee27186e0aa0b19f4a825307815e4c1a3bdc22f0eae1deaabcc1a5048d55de37782b4aaeb135424c8514aae7138c3f043cb87620f2aab8c419091211a295bc501256d55be30586eaaadb06c49d5556b8e1a1f62ab4c5f90be61532aa3c4fd2a8d559e2f186e0aa931404aa45565906a549241bc41909121a7421e88370dd1558e28183012a915586197844aaabf063414d555d8b2a16faaadc6110dd5556613f829eaaaf13041f755558ade0d22aa9c1ab0565554626383eeaa9f1e2c1e3554d87620f1aaa5d2750dd51f363a687ccaa93183c37555478d3a1ba2aa2c2150ae2065aaa1c2f309ce176c3705541831a0a72a9fc42108f954f6341829eaa770ec4200553980a2006a95bd2b70dd554de17f830117e154d6246851caa670c043749531a4ee056aa97c5970d5d54b62ce8366aa57188437547bd8dd61ef4200552985c2085aa93c4df0d121b7aa92c68924f1548e2f58bb8aa431f2c21c551f860a092aa8ec34f08d9546ea8c83c88e3b1c743df55198f661d223ebc7d7107d545e2ce945c8f171e2c419551587761342a89c8310f660f2aa88c21503ce17faa87c1070d320adaa86c1a5048946a602b8368a1d7037c870c73d0ea943768d490e1008a010c86e50e1a35243ac02090e0a35300d401b80392351542e2b194cca6070e6498155098b1a068221fc7ab0f8e10faa83d4cd01b21d72a82c0eb0515529e02894a6a84f013ca135503803e03643ae94ecaa03163c32985c0a9ff014c8e754778caa170aa11c43728ed030622b80c08f5b1c643d6531780a24c5a9ebc53d28454dfe9eb937ea9fb15dc1a454fb8386065aa7cc2ed29ef19e414554f58aee530aa79c1b90f1206eaa78c5750532065aa77c47725dd53b62ab94cca9d715dc1a553a18afe0df400f8557274153a62ab857d0c82475ca66544b803a00cca2553a1a74201a2a59d34f085a52cc19b5411809e5042a73c5690736206aa72c337066a137420c83cb0f661eb2a62c1c329894f2e2c393caa9c7159c2df54e180ae4c32a6fc5630669534e2c3801d01a6534a0c4c56103115376334839b0b85536e1da85d8a9b309fc15b54d782ba53560279338a9a708a492ec069222f4dd40d043f387e6445c09d925ca9a316840dc54b1a9621d9aa67c6650b8d533601281f326c1532e0158188a99301040d154b7809601ba931c531261148e617c92a8a3df15ac0ca51d7a62a20042d751c5805a158ca6543f3a4ba47141f99239296e1b3493191d7009247bc2b194c8a99752cc91351ef8d9a498c8f791d6a44f10d419b51ef809201b403781c9073e47bc913802d031252ac3ad54c9a44e0e7c03754b7a4ba52dc8e281cf28b150ee2c7943aa98f158c9b092d5066d53162ca856b298706ec0dc81970f120652a60caa9021a28428e2d25d02664712a5fc04b00d952f62bb8194a9770e5c03a54b984160652a5bc6cd24c50fce026806f07320fcaa5ac04700d90fce1f99262a9671e5c3888188a9634c540c454af8a5610521f9c6cd24b90fb61f684b907e552b6377933ca95718dc9ef54a98bf619b2a53c243294b166c97e531784864c5aa51c30d056d5286215867d01e54ed602193b4a93f14643c387e6a84300fca1482272841527613f829aa937167c0dc549983d61532a4bc4490695525629d85fea92718dc96f549182121c1aa47c44b020552362c785650c9a1702a45c30f05d95226289816a84f70c6c13d54878ade0d2a9d4c049275152162cc92eea90713a4226548189d21342a3fc2e1275551f627583e8a8f717343fb547981fa03caa3bc55f066d03060d193d106b9001e00380c0a8eb15a41a3547384fe0a72999c223266551c63cf810d06bd51be026806ea8db07240258070a8d31644a1747358a5a0cd2003c735000d515e9eb835ca88b113426383ea846f07140258236a86f11243f953e3809a0da2981c04d26054f6e2888164a7870edc0444ff39fe2) (q (ReplayFast.packedGroup 6 0xea449455ed9ec6574e2b795d2abd30094aee86cd1eda57a47fa55eb8d9a41eaaf0c6cd2bc241eaaf4d50329d200dc019909d202224dc7cd55e78a86181aaf1c0d91ed1578631d95dd0d9a00941ad86512bc2578aaf2cf571eca4e8601c93a0abc705240a58f6d213a419400e80d90afa53a401c8ff500d24c8415d904d10064e2aaf0c35b0ca20094366814902960ca47b6909d29d24c7c7fa55df81ae03647a855dd8d9a3ce2a10c07901aa0feca1055d78c9e57562cb943ca95705ec0a4814b2956006aae9c3d727fd430e861859b0b2e408a861d0c30b3e4072ae8c03906b9431ea1e8f4ca17f574485f943d218d57462b694492812430aae4c5cd26ed009601290350d9a40c2acbc52b02d552ae193832907512466813902d109315bc2e1c3d7068d00968168f5f02960524012801b064e409c1949029281e0d6c2b282e705aa196c81883730b860854ae4814902960e844548919012a21722e1d0310b860e84ae445c38b86073cae440259ebe05ec7f4802505aa0b9c10a8547281e0d6c2b288492b2e16f430183bd205a0dc40bd8fe907360e5481390290ac652ac3c78334ab9f196c2df55978aca565aa55c17d2956400a424cf5f02f60b54173821511ee222c04a8848a81f05240a5940eab9b15949f955cb8a76181a81fc03907021c8c39092e126ca4fac9ec903f0cea4102ae4c13b1e51565e32c85bea7ab4f7c801418b83160cd2949c37321313d4e9678fa29e2701e406a80a0927341841bd907a926f052c0a3824301a124a6295840c9017202c3ca833492470324125491da62a1e02469d2cf0495233e27c9596909b089c06a825e86b70b54173821b099e052416e84bd02960d6c467817b03064c844268f1300360fc419488d3123a07dc7a98f791ec63d947ad9293048e18fc1128f71128a073c2de8f1506ee24da48ec329097a133c1f882e705ba3dd485b905520da24741239019044a24e404e8894923b161401381c103863d0485380d906ee00e4034864127aa4e2a469c2d505ce086c467814b029205ec00d84bd099e4c841f8891d1122573c16a82e7043612f4267814b0292233c99083f102f6006c789818306b60b747a9824711a5233e1ad82d505ce086c0a482dd0296233c49195cb123a5734123817d00360c9cae995d52ba23de431f89292b9219947b855d3ab962244ae7d5cf1ee95736ae5814b028e573446990b7044e031c7d148d3ab9a052c0a380d10292052c85e817d00360c9c46955cbaba6572c7ba4923919e0d6c16a82e70436133c0a482dd097a052c1f88327003605f41238921217a5734ae989231ee9574e0f981f71ff542f685e82270446407285ec4cf098a12f42658f89044a3e92490c14b028e0342467c35b05aa0b9c10d84cf02920b7425e814b028e40e47af903d1fd242f40fc83f1064e006c0be82472006573411480d11f190d6e16a82e70436133c0a484bd0296051c1ad90391ebe3c4c7f481f9217a0fc4193801b02fa1504467900311ee574c0c390290eb616340228637034208840688921017a3e3285ecfe903f205240a5891d078a40b48138327003605f429c95d7068d3c4e7af903905aa0b9c10d84cf029212f40a5817b2642006c1f89027078a247c455809510c5248e7ad8f511eae088c0fa95cc909b05240a5892286b70d6c16a82e7043642f40a4814b109a07d40fb8f5702f6006c7b492cf0a8a14fc17382dd048a3c4aaedd37500d1248e0ca817b0a6e006a426c2d505ce086c85e835b109a12f426783f1259e248a48ec1490296247448f801aabab3da41e2904892470b9c0a482dd0296051c12295cd11a6006c49088cf2baa2472469c1471246247c46995d5817a3e3c1e28f50909b0b54173821b217a133c0a484bd02960c9c990801b111e5754aeb83ef123a213404b8f68abaf0e6c1ce81d711ed57560a58149064e006c29c84cf097a0d1c1f7814b02920c9c00d85470a820b7496795bb1e27195c31949138c661376967824486b70b54173821b217a133c0a484bd02963dd480c835b003605ec29c85411ff607cc47b8f1320aa574c8368913068e0fbc26e8767262a53b485386550b7d244e0bd8f7505aa0b9c10d84cf097a244c48e83ef07360e740eb49139226223aae9d30927bb0e4c1c881d69e270b54173821b02f63fec7ba81f3111e133c25e832f07e22474489c097109913760a581470b1a011426e435b85aa0b9c10d90bd20323dd4305814b028e0c9c194905520da009c2c6804506b63fec0f9856326c2244c3ad435ba0320ca483680450b1a0c9c82a80270a6e052c0a3819506b6429c0e78f4101b20ddc0348721122718dc26ed3e127b90d6e80c832920da01142c6832720aa009c78982e7027e0b741ba85552ba61e543cf8337066a0d6c1ae84dd0782106427d87870f7610040578223048a225404e8912aba701142c6814b028e1dac9de93dd83424f747d150bd899e052425e814b02fa166c00d8327065214dc2a283f12baa3dd482a906d004e574c7fd81950382070c7a090a701b20e0c01c857f0aaa01a415d88030b5e18ec361862f0dde42f2ae9c1f32ba5575625e84cf064e0fc41948f5303ea157448f95d51ec63d9401695d71ee2190c2bf837523af475c3f155d7897a133c19383f103ea247caea95d71ed1576609d8f6cabab07d419383c52092575482895d78caa) (ReplayFast.packedGroup 6 0x3db406a8f9a8c07009401882e7098a0b7426581471ebe180c7c680d31e520124025804d1f86400c1229029206211f40ba858d08b6212c5fb80b71871212e1908079016a02cc1af8b3d0f36042404987068c07011c0278f290b873f0c0989030804b00940a3959681a3170c068837506fe41922e1d04520a20de482640d181a241a226ec56f073a170a068c37321290096068835b09ba2484012908103925232012c4dd02fa212c824814902961694012801b065241841ba832907462402012c0d109ba05f442590490aaa3da41ad89210b9a133c25e83eb004a0b9c0a482d50296070410a836b299a4c54400801b065214dc830860306ea15fc31d938a924313740be8149029641744909081211213740be884b20923da4012814b028e41841ba942101923e5a491cf7103e63fe2490c0d109ba0b9c16e814b028e07242ca892303711d863b08f6291a7133c26284bd09963d940f98ff290a717349fb484b8292052c193801a900b193c319476183e63fb226ecf69004a137406a92cf1f2d1376967900d004a0b9c0a482dd029609147cb822310a6214400d40d1804a0b9c16e814b028e1d844698f3520c2578c26e9089100a091c80680d1044a3e5c1fd8a5c900b1d8479a88d320c200e487480251ed205240a5817d100a0dac00d832720920ddcaf548058ec22014840859506b615940e193f289bb0d6c2e688050ec24204326858f0c660b9c16e84dd06b60094402876121023cd4af182e705aa248410a81c3109631c2490d42b12424d8a874c14902962474990955c9f4b15943269358925316542e04921864e31c2469c8050ec242042678761097a4c6c1f5835b0aca234c2d082e705aa19642e081c3042a1812469c76111a63cd247dc06926ea4f2a469c8d30ec23da2469c8d3234a00943b095e311a60d6c2b28329099e0b9c0a482d5097a052c47d83eb124217343268603263e0852490d4ab201a007401b80690e461c8498a863727963ffca85905891f74c6c469c761100a42023b0c805004a1d8447d8f7121563cf400e80d911a63e9480a803727961dac15d806906e224a47cf940f12413e961948c718292052c0be801a924343a4a2548d3900a23ec3b082e705ba41a4469880511f63cf43b090ab004a3dc40a58147212a0deca1080d11f3d23ee3b0802506b60b9c16a82dd0aca196c9ab821511f63c547a2940f29563cc42e081c3048e5754a1089211e3123eeaee8025259e577c173876105ba092c0a5814905aa4d5c10a93212aba0d6c32d84cf098a12f426588fb0af616542c98591217a57d4af486f12bc231d46388c6b0c1e3e9247dc025259e0b9c3b082dd0496052c0a482d526ae08540bd95e9037223ec00d55f59eb6407480494211f1123ee85e88faabd31d8496780252bbe0b9c16e824b0296052416a9357042a05ec0e1801b217a214aaeec37106b6196c2b2940f0b7d557600e80211ec54d5e1ad80250296051caee93572aba0324aef555d8ec20b9c16e88d30ec20d6caee93572bd257d432d8565004a2484aae90bd14b24c3449b55f586b6577426792e72be157ce52b8a4104aa2a82af8c14702d557be7ab8fff1fe203642c2936aabd7158ca8355e986b6196c30255e180661fe43b582bb261e24dc03455dd8cb615941eb86030a76049a9abc7611e8a3c5401282e705ba4d5c79282470b0e248478c807901aa00f499983fb261e3cc29abc0250ec20d6c2b2865b1e2a1814300853b1e5a0b9c16e88d3077a009c0dc892103863c64790807901aa07cc2b194cd26ae0282426c77d03411d861ad85cd0ca221343b085650c0157561b885be926f24dc1bd8377209924de822838120c9247600f801d1ead1d861ad884d2ba620140128f711e7a414400e89131ff2542c2b1876105762474a83944b006e3e7c49b9014923b0dc41bb91cf20d1244e2b885cd0ca21802426c35b100a009417382d5042a24744898f710ca215c442680d9003a575484a814b029205ec859879920ba41a23ccc0390f320abaa76c65127f13fd62c7862e9227163c1ad865105aa0b9c10a85710b82070c32885cd0b1e0b9c16e8912923b20141ad865105aa0b9c10a8571109a3cf4987858f0ae2194448e8f250386170248ecf311e725054aeb8f4c909b052c0a4932106e2473c42693591e7921361b8884d06ee4d64834484d86e24d64828480586b60b9c0a482d502962014426891d1fea4c8410a95d29feb0dc48e78ff526030e141c1904c9feb3cc41ba8f2c909b213448ec8051e6a0e1483d484d900a0dc4012835b260257741c2838306fa3db4832884d10924162426c9290c823fd47cd81f329da247442655dda60220141b880251e2a3d14790864103e653b43af8783109a3c644948f3106f23ce2980c8050292052c99093011e5a0dd479894ab829605240bd905ca603052c0a4932102f60e0c1be904520bb0ca400d492985ce0b740a5814701a24c0415248059252577401286cd2bd23db40a58149264252ac4028729259e4172a55d09d287e413282ed44b1f353f1e1de85fe92531b34af489290b4a4194a5591ce9253577401286cd2bd23db406c801d0296052499095e10afe00e4034872126ca574422b89290292051ca56905d0e4e04847e34929abba009436695eb2bd23db406c801d007201a439192e1069a052c0a493212bc216942aa8335077a)))) (q (q (ReplayFast.packedGroup 6 0x18ca12dc25b210a19547a083a1214e1b3484c435b8442213213ac039004201a49b587230e420fe41fa92e126ca5394ae8425b84b609d41ad8fdb0092015c7a0931b20d90d6e099909884b709d412d80511f461db47a0835b20aa42147a68f7501a628ac0d58a8284b71db47a082750f423e8c027825a909b18dc0d047a1a0321db47a0835b20aa09d40189085028e3d347ba80d328961c849468f488edb051c13a8031098a132c3b6435b828e0d6c13a8031098a132c32a8f410edb011c025804d00923e8c80c906d1fb6426423e858d08b64ed45548c2b0f4202cc3b64655827642621adc27506b63d041bb906d00ae096a1adc275009a4a4c8364275a59e213482a835b1eea09d485382e702920b540a58fa30caa0dd48368329239e006c7aa821d122119561ad8f750292052c42e80d30ca924467d1817d20320b9c16e90b7049e08a44288893012a2442426c6551ea6052c0a48327003605f480c835b1eea09d485382e705ba02bc069885d06fa41b48e790b7049e08a4428435b84ea429c842835b20da473c85b857d06523d3482a85550292052ca0780a520ba006c15281f1203205ec7d18ffb007a08a4016884c86b709d485390851e9a41542aa814b06b640e49c383bd014a07c41058ffb031700b40c55039a10a0dd482a8f4d87b24e1a1adc275214e42149c383d920aa0dd4842938707b241541de903904ea429c1ad865580de3d021adc55500420cd401080390f2e1ca403480d71ea509d68428149029609d498790c720da3d048d2835b29ce41541bb8021259e3e8c1fd90b70caa10441de8f4d2072035c42e4f4da10a539c82a81cd1ff6537c96a911686b7469484290c71e824c3c8368039028e3dd41ad81c7203216349678fa321d2034c9468f4ca34b421413a930f20da4b3c7d183fb268242da88bc56302964d840f880a4a1d34c6c8638f4084eb421417382d5261e41b48638f4104ea43a40e381cd20323fec2c6801f222e3dd410e91a526370dec84c51a597024dac04a8d26a22f007c842866929ce104482a83bd06ee4dfca6f50e9a10a431c7a0930f20da009481c94e720aa0ddc9678aa701ae3e8a13ad085218e3d04987906d04ea43a40124275a10a19a48638f41261e41b4967841104ea43a6a73905506ee329a13ac669099e0b9c0a482d505ba12f40a583f1264215a4a6e821d0b1e16541278274a18f01c417382d50296073c0e88025042e029282ec149029605f402c801a8ebb158c016875d26c121364269360a09b085c7e9c14b01493d8e01b80689eab05240a5931e9e9b445ca254f498c6e06727a2c50502b53cf6816908927964032794c4e705e61b82792d03506fa40a2790c05929a13c7e27386e09e33124c0868fd29e2b051c0b44d298e9a20d43704921828e281417382dd049628b43b4ca23017a3e5a396d5e51ee1096e0978fda824f00940938f1900a2013c78a8f2904b63d040fb82d505ce086c17182dd0566180c51f425b84b600940938f1900a63cc40288f250b1a013c78f8f2900620b9c16e85650ed218ec4908f45048e089439685910b7e0dc479c93cb27a24ed2490c25b0b1e1da431d8565004a049c78c804f1e3e014479280531e6216fc1b887ef218d1da612d8025024e3c640298f3100a2013c78f84c505ba0b8c26582b30ed2193479c847d08b6399a3b4cf251e520b9c16e8f45048e089432c8d8a84c30894a1a93ca84b700940938f190c063c5412d822104c1096e78c80511e523cf40ed825a8e5b3c7c79884c505ba0b8c2658f4d057a12142318d8684b70144792803100a63cc42c681a10ed21e0c4908f410e5a096a130c1470199049e7948025024e3cc402c8f2504460b7405782e7048a3c5430182d504c2086c7a081f7147509861308d290cb63cd2694c1271e62098469483951e6934a61308565024e3cc42c985be84c300940938f311e520164792822305ba02bc17382451e2a180c0188f3d0b024ef43b4878312423d04130863b0c823d142cc93f8924307dc321825e90972efc05e8c5a87830f043d5472d83e234a2093cf391e6a00940938f2500aa3c7c22d84c509960d3423e8f151e520b9c16a81470e5a08841138f451096086c7a081f717c602f469f484b8b3653b2396c025024e3c9402a8f1f098a132c1a6847d109606c4396845b1e2a3ca417382d504363d040fb8d0e8e5b0b9c05782dd049600940d380551e2a3ca401889210e5a34a60f9957d1e411cb6ae98f2d06e63c7c22d84c509960d3423e8d290e5a50ac1d4492185ce02bc16e824b0ca2173401280551e3e116c78a8f2900620b540f882150ae217fc396c3bd07ae3cb401383731e261cb439893650f261cd41ae484b804a015478f845b098a132c1a6847d0c062982093c0af004a066c16e82e7048a3ca42c68f1500f2180c01893e126661dac1fd879f1e6a3d14093835d27b2115c7a6884b1e7a1b1c9a38f48909719549f7412786f20dcc79e8f2d0caa163c09346038c06212c49080d501ae3c52490c84b004a248478a8f51009e31c66388f5490730dec41c4c7182623db2490c84b0c06051c06c95971e69240611080cc9097180c0128049009a011c480884b1eca03547c949019eaa03547c1484b8c060094023884b00921314265804d08fa051c0b5816905ba0b9c025824505c6116c15986f90dee18d485e8d869097) (q (ReplayFast.packedGroup 6 0x196c42490270eda40c401090290072131426580250c0601a43cc8721207e410431b859127be170480181ab00aa11f435a48498736212247ec37106ee24622e1d0310b86015c48e45c38652016c2c9825b0292052c012801b0b86503447e9031120224760988fc2920340c4813817b1fd2158c8e294b31f5d23f62b283712b9e40b247dc58d2649212e01b819b01ae01a439088058c6e3cf23fec56329951fe607d89ec8e0f0e542df405b84b6016c383837128164c043fc4735877a1cd2383c7070ff3016c12d876d21011f8e1f293868f071db412d476981ae3e5a396c32920b91c960a393388e0f016c39280210e0e096a392c05d04b6052c053876d014a1cb40f882130f2e1c94a16472d877a1cb23b0c21301491cb609f810e8b87052c2e147258e221f8a383c10f270d170e010801f204e3fa41f2835b842602aa087c3df07ca412202dc0250c0600c43b0805b00a2013c087876906b6170c7ad90091f7e00742bf80690e424d949da90108b87009402d8051021e1d843b4835b009e170c00e8c708b87009402780310c0601a4390863727721c1c11285c28e0f0094027852d825e3f721adc0250062180c81a8f71202a42ac00e88fa821f1d843b4805b021e096c2e68025009e01443b080310c060d6c2968f6520123f2c00e8f4100d114b6301802500621d8402d8051009e096c2e6810f06b631c40a3801d00d21c8431b93650a5a3efc48093b88a5b1c9c9ef860b04b6430ca1e902286b741a47b890151fae00742c687ef00d242cc390835b07f1043e327825a814304bc7e7405b8ec2016c83486cd20c9016e0878761004a00c4301805b06fa15fc296805518e20074034936b0e461c8415d92e10e5e4d9440180a11f064ed47cd40a1804a015412d85710c0601e41fd87071f9e3f742e6859b0ca218cc0d3819503e23f1c05047078afe00c40cd825b001a1c9c9da90c30e0e1cb484e872521451cb60cd90c304b6412484490910b9a1fdc364908c8e4b1944a1e4707833615fc2aa938b066a0cdc31d83bd085a430c12d86c9217d14b62bf837d004a00c412d82e705ba0914296801d1ebe3d447ad87fd229e1dac7bc8f690f3e1734328835d07f23db422c8f7e8a5b00941be80310c0601a439086370a5a4f7c7c442758b2e09d2296c37d004a00c430180690e424d9431b82dd05ce0914a1493d506fa096c9de95f5201a1734328863321861e64808413f8aaa0cd202dc0250062180c81a8f711f3e007449080690e4218dc02d8fd700aa40542c687f880b7096c81a8f9f1ee2009449094212156180c018801d00d21c849b2810f0ec20174083872700b642cc2cd813f044209d62e686ef0c9e18c209fc25b12425084855859b0b9a00c42b8813f03e242040ca865104bf069c319413f84b6007403487210e4a4d943c1872704be42cc31d943c821f1d8401280310c060b9c16e814726f224743b480690e461c8498a9365100a0c843968221048a06c41258055034e04fc81a8ff91ee23e7c7eb81732a0e07cc03c87070a5a2efc087835c827f0c8430180250062247403487210e664d949bc857f06ba04fc7c38f571f7a01e405f810f11fa1c0a09fc603004a00c4034872126ca15fc1ae83210e661c8c0b9813f1f1a3d7c7e180790e0e043c05f413f8aae15fc12d813f2a063c447a882752bda3da2402d0692052234c3f18ff08e5b0094396805d03ae06bc3018031123a1d843b480690e424d944258a2112464e8440295030c823de2510c05d04b61734319863b0ca24e84a16484b804a01740eb81af00aa180c018891d04b61d843b480690e424d943919315001a40d47fc8f711f3e3f5ca85950728421c9c8288561215642cca3d90ae8ed32484834838520c91cb648e93790ec2180c0a38769100a1cb449088d31f26212c628492186fa0dec84a472d8c061d8448e8769100a133c2629379004a00c425e84cb00d21c849b2892114461cb44918ff28e5b180c0128031123a01a43919315100a1cb430982550fc642aa396d379004a00c430181470e5a540c0f9884b1f3d248e7c394291ffd248648e8c5b18d657bc0f982550e59201679290291f1a40d481e857d07f64daa3b4c7610ed224749bc80250062180c12d85cd0ca2574c4028f25206a409c03485550e464b8419a8633077a14c49ff48058ed2096c328860314464de430189228ed3180c0a38a2d0ed228123b0c603004a017412d82e705ba01640298245100a4de40eb8761205a2484511864f1247288412a8a348ec301740128059100a075c16e805305ce0914018825b1e9a3d243b090151fca400c7ad892320093d261c788488ec300940188761207a42ac7ff8f7920b2248e1c195028ec324749bc80250062180c7ba876b057601a47a4822918a23e3c3b0838312453e3e81a8383204d3dd62c393cb034208a47c64805804a016402e81db10093d4e1c789109e9b17342cc86510c653d267cf83831f1d3d06a498720900b009402986031e8240d47a4880512413d267af802500a63e3402c90030062096c7a494d3100a40f27a4c371070624448134f41804a0b7402982e700b209143018805217a288a515d2ed0dc124461eb9318900b0b74012805305ce0164122825b0b9a1664402485da01a088c7cb484dabea400a3d0c571042606523b6c3df270d19560a4814b0a8a151c00d43f98b2e) (ReplayFast.packedGroup 6 0x536a7dfd27901ea1a0c2284fbd8c5216f4135866c9f5f13fc0ad4fa58c56536a7d1c30d05d93e7e138818d0f060a6a7cdc1e70bb13e5e26383e89f27178cabd4f8f832207727c6c0a5276207a43f14f8989ce564a7c3c33d0af13e0e3ed84e7257a564a7bfc2e104393de604c81fe9eeb09fca514f71831a07727b6c2f904ce064c0f182169ecb1894313854c9ebf1b4c8e6452d86ea14b27adc2ef2b813d5e17f955a91fb099c47e480589e620127a8c5012b5d3d3627f95c69e931414a994f4185f25502395c02d298d00ae01592268e2b0c94395441f864a1c520a2c325083d01ee0a2807a87670c8c1d9470b86461c2a510c263144128261778a0892471414491476185e61d8279ec02d29bd3c9602295089e330e049f54f118056508a75ec59929dd31c62b594fa98b70fec31f8585044e172c3114c518d86497a25ec29109792fd62b99496977f073c8f74aa9873e51d21b6c05906d928d6180927b24ea141449181590d32041c23f4a21862618b40d492c694131394ae2492386021ba2490c2f309ce1d1493f81512a7a49e248ec4df01f60bcc0a84919834a4eaa399c4e50e65240647e854d0dae0a0c94748fd8352189c96348fb89e6136c28c48f99ede3db426847098e120562469c15b21c2038242ec4ff021a0562426c25924d9212e27c86d30a3647343f2860b24f64d0c057815a9093146499d86e8900b121c94c47e3861654323c1c2e105a2063410b476d848e092c03e95388ed30be4a94829c8ec3139c0a9475d96e2025c73b473580a24e5a399c09702a51c9618a93da8e470f441f084d08b8715b4ae4452d8afe00842aa849f092a515c19b44cf8a064c140ab44bd81d653da241c03727710b76024932284bf129c25284951d79049e2b693f0821f4db40d040a18aca17fa00ec01d0142049c12d876d003a028479a40d1a0c241241b9907a81430344012825b090602841b8938707ca052c05281f1077a1db4824818b06d50346050837104b61314265804d009601ac023804908fa0344301810f270e120c1f2852d06d5034616e82e7048a051c5118a05146204342678fc28143096c17384c505ba132c05080250c06013402580470092091423e825f097a170c8148fc32062034422d8aa88b870284012860305ba012c1738047048a12f412f804d098a132c024847d04b6051c06894c1099f3efc1118f8281a3034426e85c2897b013426284cb009211f40a38a5914c23c64504425f8142009402684c50996012423e82dd00960b9c02382450c06096c7d2825f217a12f40e78a2284bf0b7402582e7008e091402690292006240412f44bd804a013402382dd00960b9c1228603217a133c52c8a6114ba0d3c46940a184b6052c3b680a50906502c0f880a1281e00c4026804b06d614b4068858f097914b60a580a503e24e1c1de818b2091028612d940b014201ba0c5c563031502869c3825b029602942fa81f101421db4018804b008e14b425e4707808a23ea32ac045229d170e42e902c899f180c17382d51476288c0e78214897b096c0a580a504260dac824835b100a1d6a1adc02d0ac64d8212fd029008a40f40a3804700923e347ba8fc307f608a43b5947117e902860a580a500b717ec053401d84b60074050805b126e212449c410f8eda180a050c5c300b6096c17382dd06524174050802500ae014c122875d217a0b7417382450c060b8c1598a54814300741b8805b29c21e0c050401d84b6016c2b2810f0cb600742c98706803b096c02d810f06b6212432d801d0b8615948228783004a180c01880690e461c84970863704be014480493cb20e217342c78633044217fc39a81a084bf131400e84bd099e132c12d805b021e212482287831eca170c1ad8603004a00c40348723262a542c7f987210e6618dc18f82e705ba3e4c12f807920e2092c7ba8227201202fc0e1805511f252447e5410f803a043c830452d85ce0b749ad410f821e1d84392832920ba14b401b80331f1114b616e832920ba0b9c12285c30ec21954087805b04b650342c993f50a591d86087805b04b65034194905d0b860b9c16e803100a60914296875d8b265012296c76920923cf401095da821f0074012906100ae028200ec10f003a576412d810f003e008429687e31fd914b612d848382961d821adc01f0042052c424955d1fda0f7c1ad410f84b614b43b6810f0a5a00e42e184830eba1da4034872126ca3e5ca1490888ebb051c028933889070b9c16e8147048e03347cb884b2019043e29685c304b6016c2b285cd0c9a17fc30083df03e2084c241825b07ca0f7c2c7864d0b9a18cc110810f04861da43ae410f84b60f7c1de8039201a043ca8492a729bd1d7601c875d20911c9e00793808a5b009412d805b0a5a097c02780510b1e173432680390c0601a439093650c6e18cc31782212a123efc39386ef2045097e2c785cd0c9a0b9c16e935b291a163c32685cd04be0092296c0390c0601a43908637004a170c47e884d00aa24642c2852c923300e4034872126ca4dac1ae89191fba116c84e491987f63e0c22d8f9a91fb00e430180690e424d9431b802500a2013c480835d11fa4f2c7df845b202123f601c860300d21c84012805111f924062c2858d203923f631b93df203921361a6884d217a54223ccc1a70489170e816825b0b8640a447e805b0aca))) (q (ReplayFast.packedGroup 6 0x274c77c500383c60be437186fb0c9e085c0bd89691df13fb60248fec916f0bcc82042b18116503a119c3a9081d083e17984e7254d06e6870876080b7016c10a40db82e205ac756820f05f206e4967818d116e05f40a388bb167e2da413f81ad1e824a4c14d80db03ba0ac4a0240db85f24b3c0be81471176063413f8f41035a06ac0cd805d039201bc06d823304ae2ecc37a93f12706044415b81650cea143c357423384661b9e05b8b98846745bc366916c81b70be40a3827f252622ec057815d056e1a6433a854d0ada405410c8217271e2e8c04581df01b6095c5d986f521862edc30582ff04664a1c37340db81b61cdc39c877524fe08ac15f9526837306e40b542b185f2515a0dccc6f116e0be47568c8f04fe0ac415b859f0372014439281650a1e400a158c8b71d5a0be4647827f00aa0ac408d81b90b363f6c801cb0f19a63324490883b284522de17c820f1d5a47340c681d502d6051c96788bb116e2cfc801827f056a3d0494985910cea159c2a652cf831a0be417992cf1e820a6c34180f524f24af440b52cf89ce0bcc17087832542176c96754918092047a801c20f239a06340e981d505f2051ca4894931e820a6c94985672006003c005800d008e0404392868b0df6525e2d9854ca0070be40a3820f292601bc2de86fb0daa400c3925493828e060417082e505021e0c95086590df61444392804700fa4e2400d83e725395246107818d03a60754024815d00de0e842de949104ae39b2a48d16b016e39728e6cc6f191e3ab40b5827f0566051c088811b022e0be413f8909161e3324490883b2846334c36a91cca91b20842e0947b8b221bc235bd3510d6e086aa38c50f0d65515e0c98567053950ae273891d01f650aaa25c59f00a206e2a1ec5910d6150d617988170e9a5592a16c3a10b8d4f8617e93e0a8571f3494d542385fe551a802c6bf08d132ce1799005257a32caa10c28d05d9083e18d820ea83f20cc38d891ca81f1c6c3b0420f841e327aa06d375103b0124092420f84de083a39fc0e10c921cfc40e53db83c6091496380af0c164f6c7a24ead9d5a33429fbc04b03753be67b686250c4e3be47b24ead9d5a05aa77cc6d720a93ab60c68ead04de27444e782f9028e0c1c737827f1e820a6c94993f70df63be40e981dd035a16e4a02c54d0cea501277ccf0d139e27440a386fb0c9a374c17f818d05f209fc14d80f527aa3d045da806f0b7a07540cd81ad27e2077c9c1811101fa0adc77c8675289213843579357271e143c04590c302ca053c30580af0e861dd411953f7939e27440a3830705f209fc949818d05363d0413786d50dea1e247848dd304ae4fdc0e981dd035a159c7e7854d280b0adc345934ea7ff44dc87880d322d94fde0a382f904fe1b5417689d127aa063414d8f412706044407e82b3056e3be40e486ef2892127c9fad209240a18f490353f38012029a9f8c21705da1b5cab453ef83ba07540259396a7db012ca5253eb805a52ca9f0c61120324f6e93b957ea7ab045caa9462d862618b29dcc4fd1ead4ed6188928e9edb17e47b653a1862218a484a9038a703041c0b2537f816e3bc29bcc11b056d193618581e305f206340d28217258e19340ea5041902e49e407a9040a11b144418a908ca6eb0a04074829aa6db1aac378536b964e4d8e7a88b98a6b714046dc53598a021ba29abc18d04e20862316c62d0c564152875cfdd016a43aa7d7c7511f5d4cce9f68732a64b4fb47ee5095862618b4123859f1fb5423684a908d1fb54c8e280952a98932f946248f8315e94c867368f8316d14c7e1b18480a637248c987d27702b14c1e491950f02b14c1625b84c707e14c060c0905c9967333c7c98cb2a5db55fc9838f44a59f022c953c6e1257a1d8294cc4b52aad4a4e36c81e705d940662829018a51b011c038525f8bca07840fe522795ea02cc59f51cd85f24e0c17651c58d063d028d2cce91f122cfa8a7c14905024a3a88bc4e705e643840a85065818a4192874c6ab056d3f1e33382488f1755cc3c58fc69f5f02cc17e8faea1c34af493c50c78ee61d22861c407295142fe10e8661042942f60c9821ca16f1a3c14f50b381961c92857c4df253542ae04b87b30795429e1708246a1470cec1f64fc789c617ac7e3509d8b9a085a84cc2f905c20a3410a5095837a208c0288724a12314c4a0f508da94e208c02a8164a10b077c17650718c6e067a836c2e105a60b9c814506985c20b4c14e50658186006a830c19505394176140801aa0b318ac31683130daa051c288929d20ab0be494792ab05061532828c4ed06763e5c225477ba6920bf43bd4d2985e2139c6948f88a08b0bb481a84d0a0831a0c1514fcf8d523f3a81fc1e9003540f60d380c5049140e61239027049540d61da83b703dd05be18a816ea06307a4127502d86261b5435486a320534aaca4c82eca04f01440dd5023802a032a80ec28305d94066059815aa02b0cfc3468578a02314d429886b49eff3dfc151500d85da4aac0f3854ca0130154411500599661ccc587500385da3ffe0f280ca9ff74a749c14ff9a72a3fe402983aa9ff3011c9ca4ff3802204927f8c3df08253fb602387249fd30eb41d1804d25dd3f9619d83e89fbb02d4281815a9fb7144418a86f09faf18b42a64fcf8d4615327e5d4c504313f1e04c83ca9ef317ac7bc4fc383ce) (q (ReplayFast.packedGroup 6 0x92c12495b705c20ba4834829f191e40f40d4819112d2006c81480e901da0594a3886809b73180c17a802f060a350412381a90d6234a40fa912f038636be364915099871a246614d89812a2da2688c6871cde313634190e116d106e606d80ad05ea00bc18281b92762029462695bb002a052c0f495b71a82352c6888d5b84b239b26a5c6530c9e3d940c88f8726b9350636b901c8373022c06d868319d206e269ac1e9014933a65b490e11cdd333e78490e1176506e66ae81b9164d250e4a18cd098df317c12c8cce989331241254c4da762029400481e92b6e3126122859b03752f96276931c976f00240524ba3a1de45ac0699134971f02bc9c04af59fda01ba4a1d0e1161d250633a85c90d1d24fe18a811b21d124f621484d0909b1414180927b24ea4c1a416c29b0aea0a7a40fc0570249205e18693d4902b09fc7d1477bab7205923bbd27b1e991c2627f848b0e111dbe17895268ddb20fc37646e783aa077402592fc89a740d41764063a10a018a117c83f0eae21720ffc31b227107be86381fe805f00bc0b8407783360ad2017c02f176a036c59382f1167e078412986e705ea01dc5d985e5045e1b54184877b028e14444168b8f0eee09fc14e829f05da060c81a925f0ede1dcc3e788310dc21b74a9384d3095212ac5d19045088e10845d58495102a020c9d881ef0ba20fc240ac725020e40123cac57125951dde0178b68845f2c9c5da8bb30bca0bc40f08253176e2f9417f8611060e1e5411787770ef249fc41e94cd0dc11e563088253015e1e5493a93b916d2532c5d547958bca2054323477b805e01dc5d98b3f01b62c9c0f0825315ea489c3bd40778dea00bc06d8077164d042e08d89d480ef2cfc9b18bb6805f05c437380db05ea00bc08594b300ee3574a51881e80ef036c017810b29660bd43738795012a078403b827f00c51e5627382f3021600bc17a86e701b6356c49e827f06060a7c07a8795102e50d46af874d1a961b5441a8f930dc234d42ed84ed02d6051c28882ed208a40d4221884c927b036c0859320909b0fc403f80a4821700bc17a86e701b6042c6ae94a304a6207e0f094d300c70bbc14e829f030603d4031410b805e0bd40a086e70da20bcc085809504a607847c487430e921dcc0fd8183053a09f413f87850dea3132085c02f05ea1b9c06d868704fe0a7c085879585e603d440b874324ea036c17f8d408d0f036c688410b8dea357a03bc1e1012a036ca598f890e921dcc40f8e6c80c752ac0a6402f85ea1b9c06d8dd319d2469417880950e861d243a3874d24ea1f3c3b987a9106a21340b583070dea529469495272ae6375434386850bb617846c4827f053a060c01781fb058e4d6c624402f9b861b9c13f829f01fa0a7407a81831b5e13b43a08943127e036c63793d500360edc0178db900c64ec41f786652299018e2808077128224f4a658dc9092a1a743ef861b0a5e042c083813d08d2018c02f841d0e1d042e13f814702ca0adc4ea84c30552531403f86c9223900be4a1893f003601dc3a08941127a02bc06b8db90162532c6e484950fbe04f430d83fb0d92042c29787d907161c3c3ca8333005d3126aa386e91b921a649bc4b998a1e0592426cdd319d23e0c6e846e78dce05c238fc2ff016e561a38dc27f26f11b9e06d94a726d652cc38d8bb5164e2ecc3738b990c261c7a38dc0db294e4daca59871b012a3c2c784937f18921ee4778861324e22132a6dc4ed07d1534e13f8e6ea9831d1c3a0813c9e17529c9b594c10e37036ca5986831aba0bcc7859279106220cc39e871b01c204d440b54d181f650d29b5c6f526d5530634190e0a6d7529ca608bb701b64daaa66c4a90dd5532e287811b02c95306a5394c10d0643847868f511de1531e2ce86b0a983036c6ae8d5f05fe036c3419279105249d46a0d3231a813c2e06d80b71a81313617f8e708ef72e64309877a98931cdc06f4be597ca3134a598c491e162edc9f08bb29e17078404a8f890e861d2493d87732032207c7854be59abe2f949f08d5aa967095c1298d5aa1c343847c454aba18e07eaa53c68301b65292990d3211a2131266248c4aa94b374c59f90e12349313617e82ff1899528e6ae80951769526626484bb0899524e3a182ff24f64062637cc6f04a6317aa3dc5112539515e2c7947aa81f02dc06f540583c6098c10b53a189c24e829f8d3f300d93fee0af811702223fea9edc5b10cd91ef628087bca74303ec0a8531b808e012c122530f85c20a3c10b52cf81f64a6a953c53f0a8a18ba943c06d239b002c080516f8a0a0c0413f82b513aa416634c81072635410604b814ea007137c36d416f85e61cca06dc0db20060c240b750278d3a3d2280ac2f3102d400e37f831701b7036c0b8470988321c22756c3010a0a4c3cabf4e65874201d206dc0db02d5274e34e8e6481b7036c13289d31d5a400c96781a516d1400e06d814705f209944e9817d20061bec7b68c8f04fe06cc3c492930dae24242a65003828e078c36a90950f1253cc81380550e493be61ba90fc93a7274c0b54cb386024f6a4e9c0db04ca4b1c0f182f913a606340ea92a1042e194c2b285cd0bfe1bec1f3905893a7036c0f18265048a05744e989d584fe0aca4e9c0db04ca078c0a392c71d5a400c4e993a10daa078c17c8909161e18b465981930bfa085a4e9c6fb13aa) (ReplayFast.packedGroup 6 0x51c462b51ed844e088c8f654a784524822a52c53d0a621a3a8e5d13703f2472aa51c51b0e9e056aa4bc2fd119d51c61298a28a7ab136426b84d51da14ee6878813523294e0614f8675216f20b485b537f8f6a14729bcc4a326e3019c1c4536d89e611927f9c0091fe54dae17e885ca6b7051c9ad8164a29b015423e4f1f85e61d1493f87611e3e022c8a653639eae4ac47c9535da5621b828b8c61322e14cbe2ba86908c1b4cbc15440c78c1a031c2a6535b85da448e155935a826f432c89f81372245031e3938015018d4d6e07793338cfa0a2a82cc501016e4162469c0b311a5406617f9018a643143c9e242c786160b1a98ec42709a119ee2ce867aa08b14c482250598c4254ea3bcc5310ae21b9a13ec53d279908be180822f2a8d08ae18581a50602141448c9059056901de3a88755059a1de413e807704554c1e9998fdca5db063c10c51a589da0fc48d283eea57716e4a4b52b7842a1734938c5710bfd1836009800d018d169e30685a70c91497e04283baa44f004400580caa34b0cec20a516fa1de1bbc77851518a661a428a6c5db043119e633c86909b930bcc6e4467f8cfe10a4145423184ca0c1417b8230a25f0a1c15a511d84c606941858cb2a1df098c0d2830b258d43a62158680a18f1b5c14482eca15715042a3862ea14f00440534dd1a4f649d46e850a384ae037a842c17b02fa0752822c5330c7140fe14282b6a05b49d4aa350298cea1ac280ec4e507954016187936c9faf164c2a64fd38c2610027d1c30d29953d160d287e304922c3e1708b0e9e7b0c2c0d282691e7a1d5c41f89232afe1a6430595889e7b09a418085051992056405781071e033c043f14f0b82ae041cac689190dde429a780c2e112313bc613481a528ce56340ae87e29ce306c41224e6f854e0912426d0ab10610b1e93d9275109a0b846e8423183c636e441d87511ba108b611882c7045939b62b385c10a7a1a42731c4070676176c1f64dd5880e428a6e9c3410af136e617984e70e8a49fc6dc4dd186024bb26e4c16f257a3e4a6e1c5310d2136e63b092bb0dc136be2b386909b13002c0364d5f872e11f26aec013014d356e19683270895274e4e98e709aa718ac7eb4d4b8b9a34d62cd862e9a234ce40298047074d33a68bc913f01a6440a669d34f0329334600a80a4999f1414180815899930c047a24cc389da0fc4263845298df0dc479e40638a7e165c818801a805f00bc6378063198609ac3804cc398de327a647c361075531be18d806298bf15ac2b382a0989b15b4303453b8a8614ec35a4c4b88422ed619d92f297670ebc1f84bab822e55b25b4c56d0c012c3e3778b6893a305fc0be82469287143437848bbaafe0c042829530832b0a6c41681948ef7011c99c46878ae218020dcc1a90491018e031817081b7182c3724063837200bc06d82f5060a1a1c3bd827f02d6051c45d94a3176a27444a18cd100c6069448c86d7056a046ca2649438d06250c6c481a52aee1bea4e8c02f05ea0c143bd827f02d6051c45d8bb513a21a1c0dc80db161e2eac78486fb127e3f6c780902d092a15b42b393f4975722ec01783050ef60bd413f816b028e036c0dc8687176a362458749cf8db24dc245dc16b028e1dec13f802f060a0bd44e788bb0df61b5437782ed16d308ec15a48bb939e05ac0a3877b04fe1a1c017830505ea06e406d86fb127e3f6c5b4829d161e22ec5d98bab205a179424a8571240d2da613f802f0d06333c87085e511762eac81684950ada481a587c09500c60ba47b093b10495273e3bd8b0f0d0d25a611c93aa8ef739bc3bd80db2641249e30792b68ef739bc17a86f5005e0c140b581470d0e036c4938653191e31343bd896916d2025468890e092d334d44b449278d0e05ac0dc89cf16d200bc62580af124d312e37a81471b85273e6268686939b1084276833b089525a618282f5015a4ec40528fd32b7600546a08d4a924f139c9364687805e036c3438969124e317a4e5c1170222006a4b4c02f05ea036c5938d5d0d0e09fc490883b0dea354c6af41b982e200bc06d82f5037209fc4e78c6f1232249c12c8ccf139a272c341829f01d24d3caf8816b20ca205c3f182e912d1249e182827f034a0ad448c82f5124e1bec36a86ef0d461aa43558247049241b40ae8191105a4ea40e949cf837209fc01783050dea356c58789cf13a2334478681a5123245bc625881702ba044481f87e2961f0bd401783050dea09fcaf8816b1b120a7c14e817b1b5e33a43058627161e205c0d28919056a057408d934f0fc61abc174854912d12c3e13f8cd312122c3c661892101fa20ec83287df29963322674c27f19d2242466180fd20ca0924adb81b1003536be17a827f053a05ec14f816b2be200bc87089431176205c48c8ce903224d3c7b286d712d136263418943034a246467482b502364d1a6adc27f005e0bd406d8d5d1abe2c9c490883b1aa705ac6ad891919d2046c30587df1aa5356e06d8c5e99d324640ae958e837306e46ad868692d30c1417a92ab053e0bb407e903e837306e430182f5005e0c1437a86871b1225a4329816b19d234443bdc6b32722143c2a48d4103d2152c11e877a9a231afc6d749698d0e344437a81b902d633a4737802f0c06370c17a8c8f1b720b840bf829f0d1225a473180fd20c936e635f8db916d1370e18282f52b76))))) (q (q (q (ReplayFast.packedGroup 6 0x5914805803f1f1559169de80451f29590617282df2c81590e17282df0382590615a87629f4f0b9416f81c1056a072c16e96370c6e1b6417486d52c820914b229647277a0894b218fa6ac8f1b6436a8f8b044e590c80f5645833e403c6bf564185ca0b7c0e082b503960b7431b82e92c82067c413824729fe403e1cb900eac87166431c564184420b9416f81c1056a209ab1fc6c320850b760e581cf05ba40dcb1bc6cd20650b763ff878f0382073c13a901705ba41acb1b9415212d58de0e781c103961ffc13a90170f1e0b74835858d008a42d4b1b81a10ed61e7c9be84572c82165cb1f5641a02e163402281a10ed61e7c9be82e905be091c85686551f4203340ae8fd908b6425ab1fc6d70daa1abab1ed32d048958ee29886aeac6f073c85a81c1202e1b6436a8221044a42b4a30c5970c710cce36c86d702f60c9c2bb854c85bb073c0e0901703961b6417484cd05d6130c16f84bb099205ec194946120a60b7485a867b0a9e15d40c79097089642c421993c70666009c1de8f73210602a41cb82451f42088c6d142dd839e07040e583290db21b5c16f82e502f61a6415a82dd0a9a15d435f90b0aa5f088431c42dda02e0ba416f8599048e42b41128d7f06c2361c84b845d02723f6416e8fb6a8c30ca480b86d905d2133436b82eb09860b7c25d82e502f615dc1c9867b0a9a0ad42cc8247215a08946bf42758db2133417584c3097605ec13a8329238e15dc33d9632a38f0ca436c84cd0dae0bac26184bb02f6471c33d854d0b325184361905ea8c350fc36190c4a71742e4a1f9056a38f15c42ba91c70b021b2481051c7a38e137636490ba84eb1b6436a84dd2c6e18c413a82212a5e401cb1a938b0b2e5182a97c5510dae1b54792876b0f3e4df422b963b0d8654bc82f563b8daa4e2c36686c30c764cf485256398a561bea13ac2750c6315fc2c0900a84eb1b6436a91c72c66165c318863b271609d482b56378db21b5c0bd83270aee15342cb9632ac6b1b0c81256338d9a58c636190a489bb13742a8c6cd20cd137626e86cd213d13762bf8641287e16bc2a884dd0d9a413a26ec6cd2136137483f4707844a1c1aa14d3650c6e4ef480f9429201544b60fa912cac5f012c0e08070ac5b15cc941562b8bc628aab14d62915ba17ac55a56298bce179455b56278b1e166c0eb40438086118c1af410f8b02043a376c50505fe4d2431087570dd939be1708e6eac4b18447af54a385e21794515462d8daa18b29b0c4f909b2528a2b0c2f71b71121e07d901525ba121a014c0290ac24d82b11c1c100d9588617c928f252618ca3b2c045044a4f2c3b2825cac3f0ed41f7561d841647ba9bec58d26f9202e1e2802710161fea243c48711f5586e27683f0ac3313a422544b9898e12e422556178a0e54fab0ac4ed089556a6ad4814ea50713a49414f7f85f206347bf543389ce145496d9278887356fc2ff86d928650efe24c868909c61b4420c84f32aea1f943f387c924fe10e436f86db05860efc3d556138c8e20643f556118f6a583e252851cac1b164c1b3560ba6761472b04c3012a8d581e279848d0a314c8e17f8848a0831394820464d84ce1932296c0390a593e960f58fa4a1d30bfc9914289851243a275ec0571d795816173801d0bb60b5410d5603803e0daa425c30110951db64e8876c906f13f441b4a2b89b228aaac0c0572b01431e0a490c6aa9713dcaa58518a94f0a74a1b829aa3db476c8b39189044a45b28edd1ed294e476ab00c2f10dbd57fe0088100abfb136426d88c6abf70bbc0a955f989ee13e45e955f7859e0adaae7c2ef2b9d22ce4598689118d57d63a2891cabdf15cc1a554978166525aaf6d2bd2ae557ae3a2876101160be410d82e1124149ce490876105c249caaf4c2830d161a02af3d573148157966b2816f1659578ea8385c4abc32e8c06b80d521954ffe2d0854ca1a352ac8fc50cda7fe433486880d92235577e1f29486abbb07b42ec54aba95645e2aedd2112b7743dcadd910ea19b035406b90ccabb3131c25c844eaa97552c3f255d584a63492076c0ed020157160bd95c4836f01440db55d389b2136c50055cf85e6348a0cac28101fa0652a3cc42528f14e161419384ab970e0c90a4815828e2052936c4db24d9571e08082a0a46b24843f35211a42248841bb9234ab8b05fc10b55c1a42243dcaddc37521fd48461be8383242156be2ed801ca5a34e2c968813ea9372c741298b32836f06dca4d94d8ab2b07d40f99142ab0f314435f9256a79315b49e48606aaf7159c2b5829caaef15a41a4556da5b61b7aab2c921143955764908b309617136c26a8b0aa61f0be4987555ba9a22b32424c4f71091555e29a95e6aaa7279c51b94d1145d55060de847aaa0f05eca83553d812e2b923bbc7770fc951e61409478aa7314e42a38606aa6714c4ae55531a5fe0922a95c68d053954a626c84db09ae2e4a9c2c68b2709543e26c84d7156d5436adf8606aa1715bc336500d85f240325d3c4d909b613545d355098e8a054aa83c17d03a5540e914923b06fa440aa7dc30f0de10a8e16c82cf054553ce18786a3225d53b60268072a9cb13e4aca815895df026404a8aeea9171b5413f948aa9bf15cc34754dd8a2605c2a69c04f00a22752a66c0971639532e26c84d7186d52ce0979102a0bb4aac82e82eca957035c881547198ce) (ReplayFast.packedGroup 6 0x14b44b88043037e40ac06c8f6701ae4ec47ca483982f6010c7ae81910aea36944b88f851f16010c0e1897102f63d742ba8da503223e1441c4f8b8d9204bc7f04f8589761324225939b1f41259e6d2896712e136964b8852d008605ec2bb8da51ebb1b6436b832927fd25c629680430386000436c86d702f63cfc79983290b4225c42a64f2b8cae18ba735c2e905be02a4125452d8086070c000852d1eba3cfa6c5c6d90d0e17fc10983bd1e2e009c09f49718aea3e2a296c52d0086070c383452d808614b4199859f2c6514b636489670a5a42844b882990a5a3e724b8c6d7265d259e09d904e92cb1b5c36a894b8b3e1aba4a2c6d70daa531a1afc55507064fea130c63f04c1010e1af8f8500861c1a499d32b284d1c1e09d9096839b42d436b86bf21624cbc14c81351f6d010e02184c305be0b94264817b0ad6198c0e685b30b220ad423d86d50df61bf40b381228aa314ac83f41cd82f615ac33181cd06be000436c86d7066615346d282df05ca15441bb8933056a1c1c17282df056a1b544a286c5202525164b8869d0d711c1e17482df0daa410c81289650b7a259c12390c5044a1c1c4a5860f128924ce2a883770dae1b5435784571cd61ae69b7937c8aa31b5c36a90070b1a154482f86af08ae03249ef93d12ba1154680393e70ed61e7c157904e86bf3e14000817b1e7e07342b586631e660d7c19986b886bf3c9c2c680451e560ba416f86d505ca16cc2c8858f056a3d3c1238f4727d208943b58d8b0aa2363c3cf84570c1e0d7a35cc6631e663c9c36c86d70a9a1ae47a780c90183163402286d70daa030435746b99e563c9c36c82df0daa0b9434c82b51fae259449985bd0d713f5e1b88f370cca16fa331c6d90dae0ca47eb420d8cc608327e8c6d9099a0bac26184bb20be411c194867a9f0b3e147e2c6cd0d923f068508fad8dae4cbc14c85751f4f52643474f859f0a3e9c7d4c6cd0d9242827d3cfa1089215dc36b869505323e8609d8f9d826a3ed27c8c6c9211d3e2e3648f4a9f0b00047aec6cd1e753c4609c8f1c9cd704ec8094da58276419a5f6cda90c1e36924b3c6d5254d24ce17482df0c160894123893284eb0f1419a40438086073413a896710721b0c13a420d8db208324b3c1cd00021b0c79f48258db218ec31e8f43041b083434346b98c5e3d1a13ac043039a0b9416f82b300021b5c36a82750d72531c7a746b98d72167441246b986521b6436b86d502f615342ba883917da259c35c4bed8d9243224b3c6d709861b5426486b108fd20e60978fd884eb0b9416f82b3000209d436b86d510721ac47a74839825e1b5c36a86b11fc509d600082750b2e3d3c412c12f1fc509d602181cd05ca0b7c15982750b450b7684b837d1e75010e17282df0566000426184c903b6010416e857b0b66163c2c9848500863d3c8128fe320ee20e48524043a1ba0b7c17282b3008618c617482df048e1b54815900b20e608942a8404385d20b7c12386d500863f0480f84630aa239ac3088e6680871b549f4876b0f3e010c7ef8551044a3f122a8cd870d3a363a021c6d508c6010c7358e670d8a183c84f42dd82f60b9416f82b30002076c2b580410db21b5c199854d05ca0b7c15984c309920ca424282dd2016404c812845912cd0b7619480c90986132424282dd1fc63f54a0a8fcc85bb1b544b889670d3a3d3c09890a48193032479d906706ee413a064c0c91e5e0dec82340c986e60e0479940418dae1b54a1e4001838200041b880c90082545c17282df056609d626186d50992067e23e86b280830104000819f0aa20de4b184041800201040e781c1202e3f6416f82e9039600041b882e50566514412286d5206e3e841118d8f098605945f685050602363416b827521621afc6b386e92aba20ea13ac6d7265e0a640958fb6833f0004026943081930004020c37126bd00060e780010192010483540c98002073c16e863703824f7c80b40418002073c16e86370382405c0e5903700823e84111803d033901060e781c10396000481b82dd0c6e405c0208fd906de590a020c6d90daa0104a6493cb0af60674a9790ac80030b7431b81cb03820b7c172963700020acc0648581277a532436b84c30daa13247c28047033e3f8c13a8fcd08fa011435c93cb0b2e3f7a13ac59d1fa20e5c152419f9faa130c2648699282a11fc0cf8fcd044a52147ef40c9800207047e08133202500060e081cb2c6e09d440092e1000215ec2c088250c61000616e86370002068c00081c103960b74b1b93650192402c1ae84571eba3c4436c82e905be1b542cb963d0c713d76a14932d1f153c460e0900b05ba4d9481293d9202503260e080c92c6920960e083290db21b5c25d84c902f60ccc2a690070aea06448108f111f5a03a4a4740c9a01e203a000c1c103960b74b1b827510024b8431b86d9099a0bac26184bb02f600047d380c90652167423c867b066615d44129013200e4f1c8104825a77a067c11088251f3a3e449e38fa881933e9c0e582dd2c6e18dc36c86d5019201147ae819f044a51848394f5d8442067a064c1c11f4e00040e5963704ea200497082e905be590412385970666401c09f85970666401c805803f1f16012436c86d70daa05ec0ae9339019218bc7ae80151eca0f142b8901aac83402c01f93131f153e9e0e081cb05ba58dc31b8fa72c82)) (q (ReplayFast.packedGroup 6 0x1b5401b8f630e4218dc9e58ff520e50cd6000942c8043001400086d90dae05ec19480430042414c85487a10ae208347b98f5d0a9a40dc01390170af616648568225066a52ec79f433581b200dc92e40218db21b5401085991e550086010820d21361b1c7d690ba80431154010833500020d7cabe90b886bf0014a1f880125c20d7c241c0012af91156015817b20ae15c43618fd0804300140bd8021066a4e2c2b88f5d238d0cd619486d9099a0bac26184bb02f640ec2b8867b2c7d0086002800110024b84010903b0f423d8401382af827e0ef432f81cc8043200497080050002008485c87a11ef6009c84f878d278e244a010c80125c2155400280010c820abc655839706be15c40e68d8b077a008419a435f8002426c3c686c710710abe19486d9099a1b5c17584c3097605ec157859d0cf655a42ba84dc855f1ffc31b82af0652000417486d705ae130c16f84c902f63c842d0845500b255a4977821b0eda045423f42af8002197c80d94bb044a120c7a142758056418c02190831f2200ac831804321060ca436c84cd05d6130c25d817b0aea19ec36190928417012cb1141cd8db249c2015c02b2096082c2b58967039a03d4015835f000a00040bd827529321b5c347427581ea1b6436b84bb0992114c8478275086e0abc66389070bc61e6c2a6420b92ce073407a802b06be001400084bb0992082c2ba8453210615fc8478437198e32c42f193c0841700ac841857f12ce156c015835f0642001400086d90dae1b540bd8825297216bc7b5863d078a082c8458cb5120a240c65b878f0bba153438285970d36424a412c57f12ce073401580050dae40bc32188248b5f156c2bf85af10024b841058f6a92cf0734015835f000a1b6436b90870ae217fc31d8659210615fc412d3c1085a10dc347908e8e530c6c37e427599521a2465641cd84ea0732157ccb50d1232c213ac02b000253c484786cb20fd082e0138274839b3ecc015c02b0d9a0732015c1cd00560d340028001098612ec2649053055e112c858843319520ea4105847d1fb2116c66042af8056414c0e6834d000a0004a7894991f6e10d465483a928b204cc7ec420b800251620e6cfc10d9200ac84b40c1856a3212015c56b0056073406086bf21410306362802b855e082c2b580050002073406080210056209482183f3214a43243d0865b1e323e04494879701b240943948f6281830d3436b84c30daa132482f859125860304803402b8ad60abc000802b104b16444b3402b8bb6209426484bb0ad60734225820b0002410c85290c90866259c2c7879b0c7e00aa4b3c6650b811e6e2d88cc48cd342ec84d86bd07e50abe33486d52c7100ae002800120b6427c85c90c50042156c157879b25c24f1c0158913a18253c47dd48399f7253c485d48258002533a34fc69f0c261884762469f9d6e18447594631844a31a2105c0011cca15ac000866504163d2c2e085911e761af47a7420b8ad6073600086d729e23e9a002c371000a07341059319019116ae2c7947686cb0d7c00084cd09760834b0e83f086bf000426684bb07d61e841f442dd8b56418a105c2dd06e200042e3835f23de082c1b294e705ba0dc4000856b0b8a163c2c88595039a001426182df05ca132415a847b0b5618c483b45ab9e6e0dec83f436585ba00041b885c706be1e8426684bb0cca0fa21afc001099a12ec1af94bd07d6196c1f8435f85d2133416b84bb0bf60fbc334821a85bb0d7c0e680051e7e41ac1bd82dc86bf00140e6835f1e660de479d435f800a0df41af41cd86e2000403a4033a09641fc1b99062800b0dc40198005000253b2019c365008600cc82984c3065205ec25d86d9099a0bac2bb867b03990d960198385209e1b0c261832902f612ec36c84cd05d615dc33d90a4800b010c79f85ab1e6e1a7c0198f2f066605ec2bb8f5d1e4e0dc42bd8365100e18dc00281a28d3f05ec0198f2f0aee3d747938175066616647a384c3065212ec36c84cd05d619ec7a7857b00020dc479b8f5306ca3d0c40485cb0f8619bc7a594f11e3a04e479d4365866616647a39319077a0004a5e81f10aee010c79f82e905ae3d4c40d821b1e862094a09403386521b6417484cd0dae0bac26182df09761b54172817b063e00cc2aa838310723d7433d854d0af61664489803100ae014c0268365057a093c78d8f271e9e3d1c11481751b0e360c6c781a10c2a1a7c8e8491380660e0c1b8837f0a5a3cea41cc03306fe0e0c1b89263009a3cea296c00100e500ce000804300663cfc1b894ec808705ec2b5866280670e0484b4001808600cc1b892f7006614b402181c300023ccc835835f870a419a019c52d0086070c41c906b006606447c540339f0a259c02181c30a5a20e4835855520c606fc8158971004236941af89131f3a3f5c839943f1002200c97082bb027e01a409783bd006200cc7e68e6b280e3e527ebc6d90daa166c7954f9da0de1b6426686d709763d9c1f8880b03ee0f14839891f26ed244e02181bf0a5a20e40e1906b00023e721afc043038614b441c906b12e2259c01081bf00021b64489880125c20d7c09f812f085a0ef409a8fcd0c0e3ec47b8939a922714b441c9063008606fc81581c320d6259ca1f8f8b20e606344894f85907214b402181bf038641ac0008f851f3b3dc47c5c6d70d924cbc83a4f859072) (q (ReplayFast.packedGroup 6 0x22c2af85db07da0cd43cb8711030e0dac4a7818d123e3e24431403981ce026c1b8853f0a6e0ca40078327241e412c824839b21ea00e41be92170b7e50ec3338659243647c490c84dd0a3a1f9c3a287610116036410681f723ba3f2c427407381360dc4007807301ce026c29084968aa343d4296c37321f9125e1b8853f0a6e0ca419390f521fa0dd424b452181ce026c48485210fce147419bc381066d1486193874524fe14843b08f290116176c1f689048a43026c1b8853f0a6e0ca419382bb241e0df424bc5c52b21039e07384dc88ab115480a444584fe0be4aaf443186e20e6a1ebd5ed1411039e073832707ae10c43f3874524fe40543b092791e5203d404586830bb6330c4378f890c7910c604d840d894214721ebc09b06e2103a0b9c17302dd0e6e007806e859b05dc0bc82cc81cf026c26e849701ce14721b2c26724710d0e273954f1e51026e04d8015081a14b2014c4310f550056294801507360d9405380290ac211141a187510a4215ec43185510b1a4a741eb850b135e269c47185df816a33222c6c52b20f515ee01483c5283e3ca22b0c01507360d94053840d135221bc2b0809708163da47b5852525391486195832d11f2148489f456190de37244e044358652003c193840b074a0e8c2de806c881b103421a445381fe114221ac09b09b90f0e17a831d84fe248204dd60f063a026c014839b064e1f9c3a2927f088a40543b092791e5203d404586830bb6330c1f6840710de27047c186830ca10c76014960f0fce0aee3a2927f0ec20f14794409bac1e00a419387e7088a026a0b9c0972a35039eafa87e6805315ec26e869b0116114c1cd853706561524193802901ce269c9a5868f0ac226ca073c57b09ba114c0458029064e0bcc27384f50a361f9c93f8f292a4e176c1f6809b886a26a2014c57b09ba583c2bd84dd0122027404d80970116114c17984e702821b443f287e70e8a49fc80a92791e52549c07a86830ab21a142ed83c30bbe21ac42788571efe0ca4193920f2092412c2a2853f0a6e0c742a484f50f56039c014836b057647740ba80450b1a55aa014c0e702e600a43ad870306b21c52229c4530af6137434dc7610cf71d1432dc7e72c1d114e2bd84dd05e6139c193845310d613d428d87e70e8a49fc80a92792a4e03d4341845110dd16ae344943288a7022c2bd84dd0b56025c04a84528b57139c2a285370bb6197c79485ff0df620cc1ed86d50f6a146c27884f909ea4a740a388e888a715ec26e85370a92114c2d584ed0d1e194627386510a3a146c24c84f51365194617987e70e8a49fc80a952701ea18f649289551efe241a2d7c4990d1213d4a1945ab8af61374229832709de583c21a87e688a70cac19383f108a603d4a1a901513521d3441a92790d06356a229c327065a114c41987b50a3a126422689a888a70bcc193832d24f2549c3418453135115ee29583272096412424145618d1248721b2c40506c914b6a6889bc86cb13ac1b244dd90ea00bc4ac44838a4a14a494e44358e8a49fc7df9014873710d44cc960f05e60c9c3f3874524fe405493c80f50d0611441cd4455a57a3ca2222c74524fe405421b9278881b0c9c19684e9081a11042264435886a2644275852b06c9110634180f5222d10d643082f30e661d3441a92790d061034a938994881b0c9c196961887af1b54284929c87374e844ca436586560c9cada83eb0bb60d7e045820e868710cc21a9116866f0ca4193837b241d0cd621b83388667029c056801103e20404216872a85771c9ca6142af85e2179426c86e084eb09942b042618ada4eba106c1f704c107361eb856d06861114220865f08721484206413f8b3a1fda001c0010e5a53d2000c00120fe000c19980c18d8a1b348498591210500060e6813f00020304a78820c849f00bc519420d9f423c420e6c00100060e7403a413f8a56000400194bd039a000406094f1000604fc98c41cd85d20b5c1ec83d704361b5433586fa827f0e747d08f3a8183000c060839b073a3ea403840c18002000c16b8577297a0ba4488881b04361b5404fc66b2c7101c684b813b1e7d010e366909a806b0d8423d402b8a261bea010c6d50e51001636a86fa800700ac13a8fc50006001483580211e7d0016000856b00863ccc1d085ab000a41ca001cfc504ea00ac01a906b0056419c00185910d8a41da001c02b0ad6000c00086d90dae1b540bd854d00e240ac332890b0c7e18bc83940718ad600ac823800106ca52e448283c51ecd01a616f82e50b22165406040359f8a010c38340058c16001400082e909860b7cb17928d00e2402c7ca824f009208a46d08a5902ca02d45f84021809a0e5c296400380560084823906f00021e847b38027066a41ac106902b000641cc002943f10024b8415740038002000c799957d03e21e847b38027066a41ac106902b000a1b5432881cd077a04fc3c987311e263e5494684050df5000e00087a11ece009c19a906b041a40ac00286d90daa0364001943f20e619440e68035077a402c09f87911ec500d63288d348007155400087a11ece009c002880110064b8439782bb09060cdc03481f1085a000c01a809f1f9a03ec9a78fb0866b083481580010f423d9c2b880050db21b5c36a817b0cb60cd479980d906be402c2ca854d254e21ac43c88830c1e41ca1afc0d90db2) (ReplayFast.packedGroup 6 0x62c34f905a906f20dc09581331f6920de7d581391fa901c641b8071000221e4a5b81d490f301d403848378daa027c8414825982a179460b47a19e6e0e1483f46318db21b542cd82430c7107ce00081f30c623ff20f9c1f503e63dda3cdc00105d20b5c10a940b0f191e4e321855b005a07d48eb463183ee3d62219c2e905be091c00082d7042e412c845843320fe0e0479b443398b210cc0fa8631203510ce26484bb089600047f38433044a368a3c8c7910f26372c3078dce8f2718843098f048f233bbc6db86111dd51a7e34f8bed1b411c9e36b86d50b221aba2a4c4210895151607d814e8a7f003c10d807d003514de007830b03c61e248a7814b0036534c73844dd8612250a1edc2e105a60a6a1e2c00f0ae25722194c00f1ea9083600794f31aa501ce91e913f078a485201cd0e924ee4d2200cc68909be20da007c00f0419005628986fe801f144c0b8879b002a003c26e86fa801f1e4c0f8807306521b541848825028e3f6c2888727001e1e8429b816506361e440de80b7003245fc8ba916b22ca4e943b24019802a13743c982f70032104c1ed83dd09da086c08082e12702257401c889c8a6f01cc41286d50612051c7ed8727001e21e21edc5450a6e0f6c2ff400f8f260bdc039853f0032003c2a482652686078c29382ed05520a2c0dd92a10f060f9c9c448a186065362446c4f71ead218e17f96248a4f0c1413292c689bb005426e878f0f2601cc45088630a4e129427b85190fca49d43c890e90f4243bc487879300e643bc01c888c91430054afe84dc912313dc28d4863914200e44b64793802a13743c988630072224446082af1113584441948638f36231c49695a713711e4e00a84dd0f1e334429384f70f26224446384d905e2146c3f3927f111255cc36f85db1156218c45948cd857e5522457c30110b922a626c960090870c6c0ee479389b600e4ad187928f371e6c42148898e8a49fc4448793118d225617793a091131b8479482f11121220e0fc81f323f921fe27a87e090f3003c8114875876220e617f8621016e1ef2219c0011fee3fbc21990008e271c4c370478d85d220e2328d08b07f63e621cdd2b12ae50cae16b82e900020852039c073041b005426e4073841a13dc43a832b00e6182c329878d0a361f9493a86e50d32492a193d611107d0836039832710ea0ca410686530745083643a80730f1e268c1cd80730ca608322c6c09707d7126c2c6432b80e61e3c305832b064e149c27b887510f2136c7af851b057e1f9c3a2815302a2022c1f584ed0ca121e643a80730f1e149c27b860b06560c9c46384d91ebe146c15f87e724fe1b7c37085db29b622ca43ac65700e521be9ae957e90d713d428b486386560c9cb0d43f1814a0fc2430c26f1ee1215eb09851c909f54243f348398002085a039c01500e605c23f7c2ef03ee054a039c073002a151429f87ef1072230431992a7109e1c9c0b5484f802a137445784f507ba0f6c46394a30af6224241cc7ef00e6005426e85450a7e00e443f8633254e26e4ad3892d05ee0994412872707ba0f6c9544825802a05aa3f7c015082601ca293c9e300722332196c00105d20b5c132821680e7151429f853706520c9c31992a70a4e0e941d185c10392005426e807306520064007832d02d605c428886ef08f63bc425281250fdd149e03985268fdf490c91491e10fde46ea401c5e71eb5200613284a08fff04d48c747a1912a00e44a4479b807221fa106c329064e0834ac8837506fa43d2106c329064e483c106922a8f2f123c08694e48f2721fcad6892c8e4f051c3934791915e00e44dc478f8dea53723c6c4d909ae26b23bec0b72a751cc617e88d28e5f0ec4a8947298002530a393c6d528f51c8617a95588e231e0c7a0470784fe0c0c159470394121a6e96e851c8ca300e407d89c48c7b54ec3dc87428b1b03ecad44551a676145221ac0b7223500562a884350029120e917923f24a250548f24015802a1b5437b8f15090515ee13292d2802b15ec039852b0a8a14fc31780151372278c307908b2112120a00ac0150dfa059c4448843119a033c457457b80e6277400a88c08ac300047fe90a921723ddca74903a8aa301cc2a888a88abf141c23d4551802a267a293c99f007222a2291c50708f914868fb91c903f244ca250c30526d110c62c394c881cf0c3c7a24073886201ca04dc1f3229501ce193832901360cd4039866501cd0cde9bf883281cf0c9c194809b01ce0cd6908837b070a0e04909409b80e6026c33283370669125e28684d0866f0ca4193849701a30dcc1bc90f880e701cc068433586520c9cadd409b864e0ca41b8853f0a6e026cae085bf221d026e29b853f06e20ca404d837306fe16fc880409b86e20c9c87b8073082a0c9c19480c9013601cc19b837306f63cb419a4497a1e60dfc8804337813601cc193832901920cdc7988334866f026c03983270652032449b833481370c9c19480c90136034419ac32b065a0cd2068d10306520c9c90a83772451026e1948327126e3ce201cc09b00720ca41938337090614ac068433786520c9c2958032866b149c29184d085774f7c0c3c77d031100e601c809b09421372073c3710a7e14dc2df4073866e0ca41938550807300e40738073030e1372106c3831df1061e193851d0fce1d1493f82bb202a1d8493c8f290046)))) (q (q (ReplayFast.packedGroup 6 0x34619a95030a5a034487941a783c60c1417a854d0bfa4e2412285650a6202ac2ed801d0f123504109914f1ee2069c03783710f8e059c37b86b1023e0dac199921f0d86488409986c1236d1f1e2a6830503c602ac8a7866b0c9e4afc182854d0aca3dc40b580ab03c617f49c48245034e01bc1b8854f0bb60074947829104261c941b593eb243a1b2490b41bba7e606ea2b0ccaf195a08c4582454d860a02ac2ed801d0f12078c17a8d412556453c33582130b9a1c9c31681bf10f2163c25081d50eda344494684c3860a03045e38449894e540a060ccb3192502ae17a82e50dae000414e80ab0f1a15b434782f505ca000414d830505d202ac10a829d0f1a15b407a868300161b6436b86d5089203f43358909037e1bec0b3852b0182130c88b88f11966277a261c88519662322060c19f10f2163c1d140ab85ea0b94000829b01ea0a7434186d905d2133436b86d5060a15340b3852b0df22da4055868f089203f4a6d890f0206130c4478b1f033e030403944c3a22e35945278be91a7237443a1904081571b6417282f500020a74182854d0df22da42958167053603d4341800b06e20ba426684c309761b54264854f0ae655ec34683e9120602ac0ea81a5269e040c4a0847f120e24146e889110f8e182c47b8561222e202c6a784891aad24164828ae49223374475687c711ee445c0868d5691ef2c8c59590af1649153617a82e500020a7436c82e9099a1b5c25d86d5060a23dc9d880ad049609140df854d0ae60fa432b86fa91ef1b5437d830505ea0b94000829b01ea002c1b8829d0dae130c47b80fd01d205ac34781650a9e15ccabd856d0206244c12189110ac1244e0ea891291ef0c14174891f02d62494327810311ed249612589d10ed9247e17a82e500020a6c14e868d0201244e6318c5d286a2bea488c80b094a00bc525480ba0663dbc827880b213d23de00086d90dae06fc1be865303aa23da487d3b10cd6242e0df824492130004174878d042a193c33549079aca3544a688b2c920b2fa4a1a8be0815757fc055490380161b5437d852b250e0eb2226c4e906764b9c263844c920307049fb48f98da2137c3c3463d8c7a1cca474c4fb069e100a471c56725c91d3e2ef874f24cd234eacf80e0918f10a4089847e8d4f1a9c350819e9157123c47d41ef812a07bcad6485da53622ac42e48c183c6091495483c5042922ce3a2927f202a4a5c36f4709821a1c22455c7cb0ea50826104821105d919f62c8867d033d2276029836890f317342cc819e8d2b4d4c9988694906f141ca3146b58d6a522c357400f801e4032407c00f26011e86007905c8f37003c4e54793801e354a3b6c00f20c918b6007862c8e4f003c82a4713801e41b234fc00f1f9d19ae007876c8cd3003c48045c3801e57222a6c00f0b85120e007956886fb003c7b242eb801e56e210ec00f2b8507360079382837f003c9bb419f801e153200dc00f003501a6026945e808706fca7a402189b213dc4248519057e55b200fc4d909ee1c4a005c01f0016008436b84c30daa1324961963280434bdc00fc00b0b4a000417482eb05ae0b940cf81d900421e84021801f06fa3c8c79d8f4b06fe3cbc2b99437039a206c14d8f431e2e0874034437d80020ba426682eb05ae130c25d82e509920e141c18ff72142413c2b99437039a206c14d909b043a23e4034c1f918a5010e79383852025007e00082e505ae1a0c14e85a503b20b7c00f8f3b06f201a4799880f056631da00fc00105ca0b5c341829d070a0df47fb9067003e0624034875b101e18dc96f8fd48043008400585a50002067c0ec86d5195e32b416b82e52c661b0c7d486830906010c37e86fb02ce2c145e392792562248a241d43705364eb2021c0010d9a40cc7fb9013209e16043c980430cbe41fa010c00b004219ac366907e833f002c9af82df05ca0accb1984c30daa13244a2819e88671b5c25d84c90d2218242b9844c85bb18249d6844c80e301c416e8cf50bc633fa16ec5eb0bca382a038ce0d1a02179c71a406985be0b9415a8c76801701c400586670041002e038800b00d103260079507257501a636b82dd1b5e000417484cd05ae12ec36a84c900d215a42b2844b042e03242dc86fb0a560fa405681031a0233e4a688b1881931b5c16e8daf00d215a42b285c70ca6199481780c925ee10ca064c00105d20b5c10b86d709861b5426480c909064b0c81780010cd21a7c791813b1fed1a7e0fa8cf2890710cc8174069801e000436c86d700d10b7600780010db21b5c16b82e52af601a624186630a9a165403481d30b8d01a633282dd0b6601a2241c5412bc5028636c80a083e715940194103800207cc7f58f6103f240ea005c00b00e101067638b8729a23aea005d35f09860b7c17284c90016010439382b325ee11f2005c2df05ca0adc005859503924fda005d45105be130c0b284c908fe20dc17482df048a0b5c000879b042a002c03740338cb21802005c00d00164c0c36c84cd0dae12ec36a84c900ea00cc081800f1b5e112c2b48aa90a9a16cc30086fb0a560fba019c00f00021b6436b82d70daa0b9414e957b286e1534a1d85b302d614ac019869f09051e6e00082e905ae130c16f86d505ca51b40378009001601340248047048a059441b80a701fe2edc0b4816b077a55ec0f8879b0a561be4a1d803306d6) (q (ReplayFast.packedGroup 6 0xbe4a4542ad8e6656b469c42a7809615d4394403b855a0a9c1764007807601e400348db8b36090c9fc48d5850a560a464c059111d231e27183b10965230e20294da9107220c89a48bd861e2c3a019c4ed00650826000820880870004021454589c2151244cc1472769224e16c8e6e911f0004a62467d830219f2442c50f118d0b8e18982e290f70c0c993454989d2152242ac567275d1a0616d86808f1b0b5c3c6484f8bea3f0a334cf6d0cd1018e2cf8062907f0b9c7fd481b8ac64faa3bcc5650ef11c4e1788f788d030ba43894287850e1a023bbc0b50eee54d2393c4d909b62c4a262c727098a20fc40d484182fe060436a830905d920fe41f894700b621ec12b89d8907f09440bf817b05ee085404595c50bb6083c449884100b6095c45e481b8e4e05fc0bd8251103620fa410c097041d206e2ed881b1016262240dc72702fe05ec128881a9017022c10788a2898b1c9c0bf817b04a2202c262898910421d3441a8f290bb620fe937894c904305fc0bd87610116206e94f894c898b05f429384c500b61b54855480b8e4e151c2a0817d1146149c26286d500b618ba3e3c31305d91c9e12880130e4d1d5e3ab80b7016a23523abc93b01662392262c30504ca1312393c251001a23fa360c253016e49b22e1c8a3122e569c4bd45ab81c61cf43f5960e82170c34085452d8d0614b22b0c0670715153614e8441053514b607a9282899708a411391d8898713dc3754335866a254a250c4a509b221aa006d085002605f40bf8017030200344b985bd12c2130c34c84a10fc64eac057942702ba1aac46d8f491319128600984a110b1130e42c84c309410036a83800d2861004e18b80128067101c7f240138a9a132c019852d10aa004c05281030bb634a444c454d899600cc2968855001614e42a58691099a151c00980a51186040c04a86012a723df4203934b09e114b648a80338a9a132c16b85470a7206040bd829d053600cc34180f50a5a040c4959117111d153626582d7210a24340c0817b053a0a6c34180f5222e222a29bc39d08a1132e18c84ca8a5b004c05244cb82fe060426582ec89e3256c34489528997003400980a5004913160bf818105ee5714ad782ec80b70bdc0bf817b002609cc02d95c4898705f40c093448943261449a82570a8e15040068013019618cc4bd80b722e1126605a80de878b05540b4433581f62262171c6290de109d62c99440849f069499341a79746578486780d92231034604c809716590306b148a43149a178c52740ab818258140558305229e078c17a82e30cd6069c14f829b031a0ca419a817b0a6e4e744168147036a034437b8793049e1a2c13a8bcf161a332c66084f9074f12642d5427589e632445808c8b091a16aa068c0d1192506d626284cb08f503460a38bc30c1655fc41f8757144e177c64440c181560c148a781e305ea4aac6a0928f0f12030404581b501a249bc3c181930cd6182c316837d074e028c3d084a104ea2c5413a84f7078a130c26c95d3173a033c57c44c390962ba213ac4db04ea13dc7af851b057e213a13ac4db09861f9c13a8e748987146c27c92671875128618281e30c161db4122805502ca13c458084db0a361f9c3a2827502a60afc7af8cd6878b0f1426d84d917710f1628d87e70e8a0f14787827517750f167af82bf02a62daa1d3c1e301561e240608305251e03443c183a6851b0a34871813523190a36095812f21ad06ee12585c3048906d60da830501564a3c0f180d124de1e0c0c9828d01a202ac3c481bb0a5a03040f1830501564a3c3c1878905ea14ac1d380a30f424c6c19a83aa874f4e249f98c488377078c068926f032603040dd881b01560c14947930f274d06ee18282f503c635040558789251e0304068878324de064c8a7866b0c5a093c0f1830502ce14a429581bb048a31240df851f27e506ee03a824329fe130a068c0c1060a078c17a8d4101564aac0d3914f04260a842b683c501460f941ef85f50f4219ac393931b066a170c316858f2c4e0e9c250876d01a206ea1e2c1a70182084c150856d036a0c1405581e3229e17fc2e6866a836b030418281e305ea350405592ab229e3db41be866a818302ac0f182f52472085406083c5036914b60178a8c878b15c418294c50a4e17342c78726851f0384acf851a836b02ac18282f52556078c10a914f25421e240608c490eda4a3c14781b4866700bc55541b5ab2e4e9a060c2f503c6085418280ab247215c495087891a824aac8a7931b066a14b446085cd078a18b43b687270b1e565c0da83ab01820ccc0688bc68a5b4d0c028852686670c140f18335263648e417a82150ae24a8498c83ab0cb20a3649488210a4d06d618281e3066a4c6c17a8215015648e42b892a10f124aac8a785f50e4e06d425085270eda18b42c783ab0985069e0f180ab05ea0c140d390992c0a0bb20d3c0ab060a453c0f1866b034e49bc0c9818d2a020c140f181a724de0bd4055828d05da0ca419a81472b2e0cca19ac05300b20912199c1e3034e49bc17a830501560a341768329263606341d595f10dee0ccc49c8f348667051c0ddc561178d069e0558305229e078c33582f50bb6173400e8d41034e0f942b793891215069e18280ab03c6453c335864f034e14ac7f841a78156176c00e8789060a078c2a685310bfa4e2412281a70375) (ReplayFast.packedGroup 6 0x59c47a888109fe043424984670faa1ea41af446588ca229423284cf06021e8c23284a909560f1c08681590ea64b5c45388588f47119425588b4895312ac27e88b488cb0504232885f09ce262a232c7a5078e059c24a869d09fa0c9419084650faa1ea425488470f46237a254c321028212a43e947a5895626043d2816711d921b607a87208f4b12ac1e389970da6141443884a700ce271c0a0831f064a0c8419184e70f0e1e941c4485f89560f1c4ba898109221f4e369832506420c8c27e869d0fa512ae25583c712ea216c03384a711ad1e8e253835e82e70c7c1918172895712ac37c83c7133614ac43b84a7110512ae37b83c70956268429584a711062202255c16709560f1c42f88df019e264a255c4a70a560f1c255888310f912ae0b383c70f4621b426f888b099e050c28284aa90db21b4441c06711051e8e283842111a21e8c3d28a350a5a221a46cd4570b7d14b693f8745202a14b493c48d78a56220a468c31f064216b41c348bf8a0e4f12453c8b50926229a441c321110522c600584d0914713ec19283210646124c1af87a30f721f3c1ff8b8f08cd220e881946f2451219e1b38531068d11362ce82a486bf0c7c190937085630cec158868320a212e42ed835f2695102e41d9546878f102c0b383c7087e211a205c85b078f0f1c20586f7114a262c27382f3110625fc379898710ce25dc226833b0e9a0ac441a86830dc2176c8284883893e222a3e6c7cd27411f063a2816e88170f1c21f840b0f82059c47947c18f82059c441488b89ce0c7c19295250d124a02441c43f063e23d444188eb06361be447788671f06236447088d1067602ac15888d70d06095c2a491f3092a23b2441c43f09ce05043688325064624743a187ab0a02239a205c98b131e25f445285010da20c7c19283230282139c3d587af1106102c4bb488389ce0c9419186d102821eac3a183bd089b0bcc273876102a2022c07a80fb0899219e18f83230685102e04b83c8878f102c20283c7080a10fc433816711c1219e205843f063e0c8c3e084e5012e0f243d9883102ce23cc47782f32acd1f0621f84cf82ce221a1e3c31f0646262c4bb898709c6178c1e387b70e9a05bc45244ab893e1f0221fc43f136e10fc4c586f913b612ac4f080cf10f912ae21f86f7131510fe267888b099e23c437c88e51106050c433843f116222fc451822f020e22d428393c50d3212ac49148f1899e220c45248e59106229409588830df2219c45f88a39d5a183c456444d92fe11344bb48838da2050c192832309ce0bcc3d587870e8620a43a890150dbe1a0c441812b199e263a441c0f50256333c4af872112dd133e26785030dee25f2267c6f710b61bdc2848143064a0c8419188a312fa0ffc26787bb020e043447c89631302220c4bf48a3816a25f2441c6ab278910fe368831f064a0c8c26f8689087d12ae3688143107620f4255871909ce220c456488b8a0614144dd488386420c8c1fe83ff016a1bdc43b860f110121e62f18f2890cf229437b88ca8687178c1a147d78d062732254c4a90fae58223e0c31f064a0c8c36886892a421f0242cc3250642043423348518a1e54fa422c2f526f521062ce8068901709c40c785b903b91fde0cf81648f3700bc54f4793840e0a6a3b6c02f15b11a9e1428012895b14fc25688388d3f09c40c693ee8d37138c44844ab86460c943c344a9895612a434e84648cd30bcc51542b189da445c93c80f510660ac4a224663ab2a220a2a5d0a70201151e13187e28a830c2c134958a81b70c0c13489192b1a0694170869901b6091a29fc2ff0c423d7a29cc91d09361a6a278c5fb0af50cce1998dfe898b04e486a448385b24ab2229c1cb00d90036006887886fb00343534335801a14fa106c00d041904fe006813e85d700343314277801a1e6a031c00d00c508760068792833f00343b6418b801a1a7a0c0c00d0cd105fe006848282fb00341be417b801a0baa063c00d0439006e00687f6802f00340cf40138036003600b8181002600340be817b018e0bdcae285db003a21040ea86590df5031e00b817080b7141c97740178302004c006801700b6253400b8181002600340bf817b24de17ec009817f030200346ae92a0802f0604009817d02f6074c0c08013001a150429c817d02fe05ec0ea85bf073e005c42c92a11299005e2a08539002606040be817b03aa16fc1b880c71aba14e42a586910302004c00681f1002e0ef42298334818f150429c8013030205f40bd81d50b7e0dc4262800d03e2151c0bf854b24de17fc1de827702ce02ac06384f122c6062c8b4475785fe4a2a278c75710ce211405e885084ef25344c4818102fe05ec13b92a124de176c40543358a72152c348801701fe05ec19a84f12322062c8cc401391fe24340c0817f02f6004c42c82f70116085c2ed820f111521660c0817f02f6509400945c38bca136441541818302170c13588e48b87170c18d818104c623fa2e1c31b04ef228c48b898510b23e0c4c441818636170c37e831b126a09dc18d81810b8623c418d88590a8e150429c854b018e26142a385410c6625ec29593a491e30c6c0b84181862a06042a085390daa152c0a3800f1299170e13b827304e223fa13bc5c3063609dc42c8917126a260c4bd8f510de626322e1c8f10636170a478c31b10b1239618d88fe8e53))) (q (ReplayFast.packedGroup 6 0x13d4ad384a1094a1f9ca1987451a1e1a0c43690148e171c2c77748a989ee569244fcbb1172e13dc2508b530fce0bd45b3927f04fe2eac0558b2505e222a4434868317421c8414e80fd0002004c0f488148a7f220c44f853e914b0ebc04591a4913f1bd444f88a4918b0cbc1c6c0670b5a0e32452c0bd16a622e427a84a10a721f943f387b90e8a49fc714876102de3ca46b986131c3a022c70385db016e46941d78400913f1bd405e889f017a22e425087e70e8a49fc3b0891d202a05bc93c8f29011603d434185db0e4222946e088a71b59229625087e724fe49e479485db0d061d1480a80f50ec2022c4528f7f191922e605e8eeb2c1e3724a6887e71d923b8c45ac74524fe1d8480a92791e5222b604580f50d06176c453d5d92349229605e88a309ea1b0405b84a11aaa1f946e486130cd21ee42ed8401075e2242451ceeb1f0634fa44fcb3d175a583c3f387eb24fe1cf440c82af164a2e5c12b8613016e192407085a5161a017443046b59a821ad244dd2270515224669f8d3309421f9c3a28761123a022c8d28d488a7f220c05e853f0df51c565d6831d1ccd14fe26c853f17621c542508eee8e2b38b417987e70e8a49fc7c487610dc2356404585db26ae3332385c4f7113514fe26c870b1ae614fc709470b89b213dc28d87e724fe1d14448870b167a405493c80f50d061c846c3470b83e2136427b851b0fce49fc3a287e524ea18ec36882ff0a7e3d7c3748617172e05040b78761123a405493c8f29011a03dc2ac866f0bde201c38587150f55224627b8891167a5694673489189b213dc29f88911137569469f489189b22242449c88709ee2ec47c18f04912314fc5cb4883817a220c715960f0fce1d142498d572b5a2eba441c0bd11061bd4781960f0fd6206439e87e70e8a37345d795ad1c56355c18d8eed04ae184c05b864901c2169402e8f711995220e05e8f0711223c0c4498dcd1e0e13dc4418265015638aa449c2ff2c4a136c5d74891817a22445d78f071c5609b427b84a52b5602ac6ab48919e0e37345d784db0a7e3bb2445c0e3044e03723fac17305e20c0426c851b1ebe1f943f3927b24ea49fc2ef89232c021b8433785830ab217843fa4887a94656945d64883975e56946ab48819b721f9a43ec0ab1c59039e0d280e7015e3c2a43bc0b305fa1294467487384ca02ac600454d988e373401c8eec86bf00bc71343259cd23cf466540778602050c3699019016607847a4869900ed02f605e8a9c86470be40c6827f0a9902f605e8a1902ce0c8c56784f515790c8e54e80bd14320c8c19240ef81de0d7a434d52725b655d2233c0ef04ca2004449835f80aa0492191d5d313f62b4c1918a49157a499c53b87e70cd21d1493f85db202a1d8493c80f501161a0c7bf8a3086472b4c19184670dea2a72191cad515a627ec28986ff06be1f9c3a2927f202a49e454580f50d060c8a3dac17d0495119ea518ad0887f0bd413f9234817b10fc05e8acf153a1bdc23340bd93f62b4c54e80bd14c213643da883385ee09946dc87e70a3502f655e82fd017a4d823daca9d14922b4c4fd846710d22b443da86f7159d1ed63ed88330f6a139c9338abc90d31bd4233cad508ce298401c8abc89f30bd413f8921078d08ae13f822a8957139c3a188290fde3ca2233cad513f612ac5678ad308ce292454e86f915a21f6c41492752ac62af2267c15502d512ae0aa948888cf119c518449384ca02aa233d11d151510fe2818abc878f1d4441d8923199e1a6408388a086bf139c448432582ce2b3a191c72114ed0c862ce8872863f109c00b417390ee05cc1af843f09b60c9419184670da20504a4f84f529a226c20b9c46709260d7c21f84db064a0c8c3688141293e13d40b9842d063e0c8428e87e70fd649fc3d4927926f21a0c1e3449386be10fc26d832506461b440a084ab293d0f1e1af84f509e60f1c4da417390d210fc1af84db02e5119e1af84a506be133c24988f3087e0d7c26d8325064214643f287cf09f2041c23389c7023625aa27cc43f06be136c28c87e70e8a0c941918141293e0b149d089c302a21fac3d4831f064221f439993791356267419d812b1f91124e1af84f9087e136c43b84930a320b2c16287e729ca1d14095815090ef12941af4873a5de0dbc438c0530e49217e0f4827690b70c3c35186f090b31084288847e908f1aac171443f887e0d7a3eac42900251f4e287817b02c91e960f381e52a291e8e392885100a602140cf80ca887f129421f4753ac16558a38dc17b2641133e27a89b6895713d443444a9862a1aac38d43c7934a26c44e6899286bf0d7c1e34493864a0c8c0a184f9293d10fe1af88b9099e0d7c45c849309ee1b4c21f83250646527c28c87e50f7222d40a18887115a0d7c45c84ab015e3e8c44f4493918a232c3a9835f117212a444384f909251d4e1af88b9099f136446244a986be22e428e87e50f7212a439280af115a12ae190832309ea0ffa254c43f116a046c44f44938da20c941918143293d10fe24984a9020e227c45288c509b213cc19283210a321f9444d87cf087e2282254c49306420c94279846725ae1fa4b07449386be22e2232c62921dd10fe34c936c878f255c1af802f10e50d7e232835f131e14242558981078e25d421f88dd062a216c451897c86bf119425583c7064a0c8437b89c91342) (q (ReplayFast.packedGroup 6 0x78c17b95450af5267e0008842933b1f740f181db048606a4492884f218e005a4cdd2790db62e542f18bba93332c44662853919a913169dc813b0989265e2989494932b43c409990de932705740b5499193224e62460c1e311824f0c86380129323264492286412499264631f8643248d263e0b58317173126360a492889317028c4c4c16b062e1f4a4c3d511043126160c690692541260e0b5815d264126069749397090125fe9f9806e92f7143c0b2811912f625f603781da92f7143c0de92f708f525deafc85170fca1ee4a4b8bcb179241645e94975a32a04ac8d840d7a326035c8aa4973863653724b8c21b0ae208524b7d0c70be919fe264867f05d925b66c7874f1b0525ae213867f2526005a4b3c38506fe43d22c6d3d51c1e386c7128b5b09ea163214cd61505324bca4b1c65f2b3a05fa4b0c1010519257e25b8f9692bb047408a88ea92b70be40c68271271d25662f189fe92af079c00b4955831a571a4a9c2f91f3d253e07e8bb492931bbc4a448ed8d1a23b24a6c42108f6015c9e24949909e0df21ffc4f507620ffa014c4db028213d439980970762410416280292699251e4e684411895211e286884692531aac49449438ad616fa49ec2e1217d24ee0a4893c9273109c2fa48eb91d6028c00947f98ff229d249bc1e704351f1e36a81e30f8d24d647a83a4925b14c429a853305164d52495d147221a034c8c1492989023f6ca7f8724923f3e8c6ed4917a96646ea48ac5d324bd244e08e8115002524460c6827124dd242e98b890a921f37d43448dec921b299c01c8ac2921709fc15e45f58bfa17d400b48eb91d6004a483c4d909aa2b2a482c1e304c60852481c5fd067a4c1247fd0b72702109c24248f98d5a168a47bc8d30a3910f6344843c91eb0d2ca7585690ade3fe2479c0012841027e04f865f043523c617f8d7c8fef0c443fb48ef8a3a567c07148ed86825852475c1cd2785239628780c311ca067a473c28505652396214951491c3014c00948df8d323bc246ec4db11af19ecac948d1ac1e4cec44648c7a27e47e406a91789173101419d83a481df03bc122487d81e2207a35cc6b9045921ce27a80b70c2654ea436c30b2af105ce2ac81728d3705bc96e869a909b0bcc27385e3109a3e4a0b9c1732825065e0f186570cbe40e410b8531032d204631687148fb3136428d92db2ae51f163a292728a9b524c0b7432581663aa405988c7188e1f1478383250a991f1637b835e8f87101482847c180ce0372311c62310221cfa3c8c6d7265117be2f7817390121cfa003c173000d1c3e0b9870e8e7f05cc3e1471582e61f62297c1730a5d1c360b987c48e0b05cc382462d82e61c32217c0b70c2618b2059c35f085e1be4059470b976e01ba059c35f117202cc0b386f70e1631147148f0505ea399c38a83c68e171bdc0b380bd1f061cfc3858be28e7f0994439823110f91c2e7c1886d019e3562059c70b017a22e41af8167019a1bdc31a87910e7e227c05988d08e7f1e4431a873f016702cc3e0875124fe462436592788e7f2fdc6228c2b1872095c05b873e91a3534461e48cb80ce03823e0ccc91b9e4d24777470b86be1be405e88b906be1f040b388cb0dee234411883010e164c9443648cf8a0602d431e47c1817a22e41af88cf11ae1f040b388ca8f8340649f087510f823b5246bc0bd11720d7c37b88d19e0a372476c48cf9b9637246d648cb988a372461948b986be1be45d6835f017a231c5798b97019e22e2463c16706bd22e637b8bb08c5b178c12b92b30c8e0b0415f9284885f0d7c217862c91230c440b2471384a60784389442f82d202f45bc850b0de63aac21784eb081237bca688e9f1d2e22446cc88a31a3e3e2404a87490e7a390c45c82b11cf922e6188806701c6037412880af193a059442fc85f0fc5228e18881470bf60be40f182671eda35043c6817d229e2492448d0e91ea220ec68f87450bf61d8404583ef075e20e2217cb790de63aac05e8e8b1d2e05bc3a6883524f21a0c04b87490f66139c0a086d10a020ec446383c9082e0cbc21796191d3d18b60b48ea7017a0d7c5bc88a31d2e051c7c18d1f0c5a022c3b0820f0e861d243a685db24ea206441a927911223aac30792af1c8622e4128878d0f1237ba448c0bd1f06347c0f181471bde1ca4721462d86be2de475388a30dfa02f44488e8b0c5a1014a6882b11d3d18b605e8e7d0daa3e0c68f81e3028e22447458def0b5a129c44c82f90e5214ac465862d0bfa42f2465cfdb109e404433e923a9147228c5bc48b98d761922451cea7017a366412b88911d16534474f8e97016e184c39f8e7d113f1014158473f80ce16b439f4893a4d61d82448c4e702de025c2f187490f660f2c74b40b3816602d46db4887874616747f448838c2602dc9d9465b850a067a2c4c61b0dca16241fe435f86be05c229fc18b1fb50d7e29f835f017914fe441853f0cb61bd444382f704ca224445c8db90fce1282448c26501562d4a443c6f5017a21b427a84a1110e1f9c5928d55094a1d146e486690a7250cc80a85db1a921a0c07a95d9112121b64518b968b870bc42e1465b8a7e220c0b580bd10da224c132865a9127224c592960f0fce33ec1e18d0e90db14fc441816b04da196c05e470b9f1205bc699465b913e21b438582f71b72196a385c70b2b4e33ea436c0ab0e16) (ReplayFast.packedGroup 6 0x14c974930d03b515862518560836b19f4066842104de0bdc287815d036a27344c1847d0cea167491380530bea26e20dac1b512ba26dc240467d819a0e46af88421062e09bc17b850f02ba19f423e898300a6489c4dc81cd271208549508001041203fc130933308a20e4439a467d82ba09bc0da895d0cf91cd60ae831704de0bdc42181db031e06b44da82a90cfb216437d41b5937a06d2027c04d29ba144c39a826f05ee57c423c85fb0f1a24fc027816b0cfa16f44d18f711372041446a467d85ee09bc23c85fb0f1a57c449f804f1016489c4dc80511346205c4dd82b9109e19f249fc82704de11e42fd86f505ee033428792271372014c4d18935890211f42d98929884e1ac247ac105294111e6066847911b709bc17b8765a44e0cd637d811b0a1e4014355893f05720b8402888db066911e6066826f08f2209caf8831705ee1bec287908d03b6074c2da85bb031a25ac4a4847e8e6b1cd402694dd062e09bc17b85132be21d9440585bd1346210c0ed800111ea013c0d689b50f220bb40bf8285066923d6a6e87350eca16f41378f710dea16323b2c5130e6a0134a6e8765019a57c418b826f05ee143c9138413126a23d402983ad039a16ec19a8791001a401437d4485a66612123b2c04d104e144c20987648e6b002c02694dd0a2657c439a892910160bdc137804f062e250e9c492270d6e268c0ed81cd035a0cd43c8817e8d6f19642d989b50435013e027815d26a21adc01d865903b524a6289804d104e103c3b2d22712c11cd6289804d29ba09bc23c931302d624a437d4479937a209c0dac4810e6a076c2c88942809b537428981b508f20134050c06b11d600444c4404da9ba09bc23c89b30bf61bd405081b5062e0bdc0f88513131601bc9ab821b0012012402582e10fa60acc026804b0c76277494c8657094a25b48ed916d22ee46243b29166936706d405085131396269e4ee806e91f30d8447c4479938e11e24aec6ab0df511e60da80a129ba144c21984788d3f40a49d785b30d3d1de62ce9028886710cc287816a8867263c13784210e5616f440d95f1062e0bdc0b589890226079434984330ef1206e0c6869f03aa4ba423d4433886653e23bcc5bd0842113c22884bb0726269c34f847a8e5701bc00489888cab07940444479836a0284a6e8513040f1bec2098479131e0bdc13783170df614344ee806f06e257c421089b30daa081c23d93cf0e56029c3498081031a111c1b5881b0ca91cae1b895f1085a0c5c17b81f102d626244e18081031a0a84998836b0e5619568b9920f243619548ee420787320e4c0ea818d031e081c349895d05d911e64c7850d13ba01bc4ed826f05ee0d8423c84dd0ef224de49b863293bb0124026953e836b27740da496d92da13646c641b58a2627640da49c78a2627620dac0a129ba0c5c13782f70a26271c4f0880b0b7a210c0ed8f71000206d44c08009014e27124b6c96d17d506d69748421037a01540da847b25fa270c25a853d25f21a4422749e1862e09bc17b8413034e4e1c21086fb0daa14344d981db03a616ec0c6820705da19e44ef953f278a4ff4a82845093bf1084349912308a24ff423d49c78a26103ca6e8513131e537413781a704664e1c40583470016028418b82f7014e079417689c71ee2196448849c78d26257633c84508467537418b826f0a26263c37d850d2012076ca2b894283571bec355895d035502864ef823301425374289898b138e276a4efc23313bb537413789c9a9ba144c4c589c5894a4332119c51313b208ca4dac2e103ce0adc373c6a5002d0a1e21382868467537413780a1138a199411989c70cbe1e3437a85132be20c5c17b840f00d6263c373934f12a51b9e9ea86091386129437395871369270e28789c2938f0e5ca374233a9ba2714050866504de144c42181db29d64ba411949c58a26104c05049c3822607344d341ab85720adc14281ab11d526be286831704de0bdc42181db1ee2063c4118949035e06d44d749bda5d226f24dbd2f7137924f615c82b7038224f2373d3d50d321a7c4da458d8b1a37746ef88751acd15569b386c90c95084e8c086bf23050286a6e85130142084c4c5826f0bf60bdc10d81e51311084e28989d9139253740508513131e537413789c105ee144c024806f0b7a05ac28782130746577ca75938e84270d8423886e7000226da050d4dd0a26271c1098513138a270c4ec95f129ba0c5c13782f7131205ac00881e50a1e15540e78217024e02844aa89a7a6b619fc23d4555934e4e9a109c513138a270c4e489d906e25374137836107260e6497486e7094a084c8bc91f923c2485491d923d007a088c2aa8643021d276e18b826f05ee26240b581e50112143c95084cd26b6506a4eccfa302d5274608a88d4938b537428989c5138f262c4e349cb8a1a1bea4e2d4dd04de270c4bf89c492af063c4ab49c9a9ba271e13789c5894a231a4e1d4dd04de270625290d0937b250c2c981da850f1a9414347798ef250224a1c1db1286074a4ddc1db03a615aca1d49b9839a0cd216ec2dd089d13be28781470daa3f6c277933e936f13bc0539387288526d66b38877264630224d9c50d10464ba48a649b1a71215ea4d7c96b090926b600892270fa526ae881913f01b247e24d4d33308fd269eaf783a2934b538423d49a380a2011c0ed49a184ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd42878a7f031e574c21082730a2612944248699051616f44c1820908fd0a2e28994dd008e09cc0258307009a574c37a8a7f031e129442486990467143c2108983129a11ec986897a841310cc05081da840f164c23d41e794062b841d38acc83871884539404b809a554c0259488836b314492b404ba9ba011c0268307135a012c32c81b50202254a025c307028e09cc17b81c3036a3dc40258101039a25544a98d41294a05fa0dac4a50369070e25281d5031a06d630487f9020a4dcc8d041af93ba01b2023d4dd0636011c02682f7145a28dc39392670fce49fc4f38a250357550c3e2418f85fe2952050d2e92a81011ea6e85130142011c46d80cc808f063c050820729ba144c06684792be2011c18b826f05ee143c1c89227019626e403e8497042a4a8449f81b50411063e050820729ba144ca2884788143081c05094dd0606144c0d540a18466063c10394dd0a2602820c7c20704665374289818f0df60c5c974826f05ee14348048823135e06bc2dd81c303ce209a0c7c20704665374289826f03a6076c0c785b50df609bc17b85fe8467144c4ec828b296e08ca145c51329ba1cac14545ff929213744c5891689df1a9489741e783ce18ca103c20729110cd60268a6a8517537413781db03a6063c96285131376137437d4207a9ba09bc17b8513060e081c14589ad06690a2e10394dd060e051c13782f727120a2c1c8821b042a25c495082090bfe150c44d4391808e3ffa145c51329ba081c183815d0722104c4d68960840f5374289867f0a1e3e8c4c4830702ca051c13782f70df61b5484682ed05160634950878303a607540408853040e13ba145c307028e1b54176850f02ca044c7d1935b05164f5c26e467fa9ba0c1c2878165022604640e6465b925212022c6d2b90b2e4f320f3c1e7213912161818790832f06c4353832905d90136a6e804d0a26163424284970af60cb40cb820b860a078c17b95f1131605ac32d82ec832f1214a6e804d0a26163424b857b04ca078c17b8217060a262c0b580ab0df619fc121820b18e252a44ce81968cff1214a6e804d03c6144c2c68497060a0bdc2bd898b02d603140ae832d033e263486386fb0a4e195c0be87dd00da0a32242c51329ba013433f8265090a078c17b83050f2216340b588c19f46046c4d8867d02fe1bea33ec1b30cf919fe289816b29ba013413280ab0b1a144c33f934313621bec2fc85f327120c140f182f7033e268486388fd002d19fea6e804d0b1a144c33f86fb0c9e26c233fd4dd0a1e01341328485060a02ac2c6880102ca166c089867f051653dc96086570ca64e9a33fc30503c60bdc4e782ed0c5e193c196458d809a144c28689030a2605aca6e82f70a2657c402681e3060a0994055867f0b1a143484a88c102ba24b426e8943a0721f744a4492d8a1a1bbc23f48c1860a099417b93431316059408c88c08b1b143402685130b1a240e80286ab02d623fe7d1811b04860ae22c6c51302d653740268265090a078c37a8513082642542c6815d05ee099424281e3060a02ac33f87c70a1a11fc37795050a4e40e49c4890512020a322c6c1e304ca425417b83050156143436a93431002059431581130d2624b42ff82171202434409d813921ad125e2fd86fa890b4e1c301409f83622002027c6d5092d0136a6e83170636013c04f82f7090a033491393130a1e0134481865f080e4e2410d82e1039a014402982b310a2040447f858c9207013401543eb89b60faa026c485019a143c0a39313244e013ca6e85130daa1bd4209804d084213b43d184d0809b013c28994dd0dea104c24280af013e013425289990a3a1f9c3f5927f0e7a250c12b80df0116033491386f50a1e4c4c18d893f1205250e57e8c732a4a31b2481c48108fa240c4a4493f85ee014c1b081cd122e25c4413c84f06fa1372242c04f013e0134a6e88270dea101c2424827a9ba0c5c18d804f009a144c209898b02d6143c0b2811900da2712027c04f26260134a5a8826926f0d842c88480890b129449b8727090924de7d18c871922324c34d8b00922f4fe449b404f809a013ca6e851328b2263a242c9770909210e2869004881f109c391409f9086144c20a94dd0dea103c0668307244e013405782f726261d9425287270a3a1f9c48b80670e6a022c04f82e1039a0acc02984810d3231dc49e932318c924f666b89211629245e6538c69095a32ba46ac0850499210e026840f262601d4413c4a5122d1d96790944b09011a7e09791ba8b9314d42e4440f809a01d4289804f081e25cc4e4448598d631d43a78bc0809f25cc4e0404d809a013c06641b5904e19fc242404f8a2657c4026804f008e537418b826f05ee057434f81b5244e032c0e689b900fa1e440bf86ad12791cd628e959f01b91a7e02694dd0a2609bc17b8765036919f635682b8836b01340ae850f0a2657c4027804729ba0c5c13782f7244e032c0e689b900fa0854950867f13520822027c04d019a144ca6e804d009e06d4af8826f05ee057433e85bd1306268c42181db244e073400082a9130119f6026815d29ba144c02781b504de0bdc33e85fb244e26e402889a303a619940c687348cfb01340ae94dd0a26013c0da880b2be20c5c13782f712865374289804d009e06d40ae880b0dea09bc9c4840f244e19f4240869f130a1cd607f828c8cfb) (ReplayFast.packedGroup 6 0x230e023889b05ea09fc48c88c19242318a44dc435147921fe73083d716c521de6a38b9f07ae3bda0dcc26b0c4e06e22f5cbe70bd6313a073c26901cd215e0d287e3049207aca3386ad0c5d2116af38aa2907f0c2c9bd482793ca0274503404d80020132411ca091a011f1630982550b851dc65cd887f16511d2e5de8b9f10fe2cb22a8c4f70aa21b92395c5e72a451c562f58f0e8b531d845048d64818305043a59592805300a402380c119c2296c59b95a71b550306a9480c0866f0cdc15745a78d32155608d88a0887f129455c89f509ee2a1428c843f14e1030601480c1008e0a3c55b85550d822e4a2aac0471a710a3e5588d2f11ae2e22060c0290182011c22b855508660a3c44186c117210a3e05b84f50a361fac40c873d0fce49fc3f287b91a6e246c58f82570c26232c32485a70cd249e414784030b5257442ee86850f3e1c52219c4330d2a2ad22aacecb156234bc7c18b88866b0bc443440c1a9ba00a419a8555008e030439586c10dea2e52395c6f51a75155637a8ab8866b00a425282ff09ee011caa58621156234bcad58b8884131bd477040c18dea3b3a014c0290182082419a80990722375c2f3960f0fce1ec4ad98dbc8723135c1c84335841203043b88a66841303040148047147633ac6768dc9162d0306a6e80290182155419a80470c0a02b4252809904a6561426b88770a3a56843f387eb015e1d1440c9593177a2be45dc850d06121c947d182090bce402411491308aab030402385551ac2583c25287eb0e7a095c0568b2b012e428c07180af00ba0c6c8664555894a14743f387eb0e8a49fc40c816f1652095c2f1855481830cd402380c10e561dc456e8ae104aa129442b860b10862a423b8c8892ae51cae0238a4f149a583c3f3927f10f227a219ac04709ae13dc431851b0fce49fc19a872b2b0a56945dc472b9ac21a6c594433595ba55cc5264029866a537402380290e561bd46ec8cef0f1636fa395ca6714761f6427a8a5c866b011c01486e3066a011c26b84f70a361f9c3a2872b0eca1e2cad28b428ecb2c5c34d8cec866b0cd453347138a8a353a0f3c51d0fce1d140f346b7947e1f8454844359a020ffe3a2816f1631098658d869b1a29079e50487e11401037e51f8a9107ae27ba050c0992a7900a6a6e86f52912011c05694dd094a011c28e87e50f720284057931301be0ffc014834d10a1028628e850f060e011c7d18b9904c21adc0f384210141098628e87e524ea43a406884350e05079e3f387450f8a037c3b2913f0636195c8ed40298fd61cf43f387b10e8a1f9493a84f521d2079c1308b2d0052354206fc7eb0e7a1f9c3a287c50eca037c1298d4502de2c8235bc7e70ee21d1472d87c50eca151459087131739132e35b84cb22d608948b245d78bae0eea40dc5e30bce2fa2405cb2f1af221e46bb47dd825e43c23e2c9f714122912381ca0314a212943814765812e026459040d181a2280c04e8a508e572ce45048ce28baf175c176471b97362d043108bba8d6f47fc8f2822322fd0a4e14988f28d2b13d4a51467f86062112153c1c1054d17fe19d88c28a8f011c19244f1872651ba277c1e30a8d137639688c8849f0c2c12744b18ae61a5216fc2df1211125e174883e830309ac0c04479862224920f7c2ef03dd10ce0238a4281cb039400343359476296c19a8a6887231f64ab985eb0962544a19ac4f70fb10a2e17c81aa84c30264129940e8467020ca6980ca841703ec6f642098bce095432341b19ac6178c6b24197958229743088ac48217042c6cd825919b9042e12b82531a410326aea8d9e81570ee4aee404d83c6065a023d4dd0192011c289804d09e217ec196820b29ba011c13280ab06690136a6e80c90dea011c132804d0a2608244ec810b015606c2085c26502160c1417b81e30f2223020d8c30504ca29fc5058cb31e7a06c499c89a08413537402680470192099437a82f70156543c53f84f70a361f9c0c7ca911b7227ba064d4dd008e0994055818f0a2603240b586fb036f046c3558858831f522406494dd008e144c0c786fb09da051c210830504ca078c17b9095009e0edc38d81e30dde250a0c7c5130df6537402385130192104c0c7814705ee1f1c9a184dd0ec626c4130950510a21144420828c831f051c17b87c70826143c3778859110a53dc4ef924a82174e1cb0240c9a9ba011c13280ab009a537402384a504ca0bdc53984f5120e14643f3805193da36e453e404b93d600e44fb4047a912082402394dd009609cc17b83070192012c02894dd05ee013402382730dea082428784a5036e574c2108433031e0e42028d4dd008e0824183827305ee08cc085811b1f4601443b24233809a537402595d3094a0bdc02382730dea08240db818f10921a64aa583070a2608cc14541b7aba62b845018ac509ea14643f381aba4fe06aa064c0c90216046c0db8fa2886716f440d4209809a011ca6e86f5041229fc5058a53007229ca104d4dd05ee011c139804b060e08240648fa30236013437a8a7f2ba612943b282b90d324c8c52940c99f46046c02885bd10a24c844d189ad06c21a940bf89b880a33e8c08d8147001651444d680c925ee014424081cd0551032640582b909de076c4dd86ad019205fc35b884f27e626e21c8d54b0517288c3108a2c841308240268a2484130134a6e80470096)) (q (ReplayFast.packedGroup 6 0x1adc346800e80bf151c2d482c5091e13cc1d884d70586527c20e841b05820bdc28b87e70e8a41040b780f50e96017c6c6807b8326527202fc4d7091e13cc28b87e70f62025c9a695b30ab61d1482080f902de0ec43f5873d0fca1ee43f888730efa02dc4eb86190c3e222c03d852f00be1c3a3a5c4d7091e13cc28b87e724fe1f943dc8e3510e6202a2d4c4d70a8e123c27985170fce49fc3a287e50f721ccc2d4887317722d5c36f868316d61ade17b819328e50e4617b84d70a8e123c27985170fce49fc0a386d507222e745a78b9b0bc61b6c5848b630d06063483488148723151c27984d7091e145c3f387450fd61cf404b904102de03d46de8e191de6095c85188ef197a3984057805d04de0e440d3467b8dea00521c8c2f704fe1e4c39441e7857e1cca0b6c16d0052079c05e848f09ae02f4279867a83cf05b400a8391091e13cc37a84d70a321f9c93f874503ce27a43a58a4e81cf0c24073467b8a321f9c93f884484c3208c0388f2882db05b41308a808a2b50340e942618052005437a84d7017a123c27985190fce49fc4f78a9110f22a3a0b6c0150daa144c28a827f04c2124c44c816c84c30984a6e43bfa4fe1d1445b4193831a1b5417c881503ca0c3c13f81472526064c0c582771fb6242c39242618a2a0e4400a82f90dea135c24784f30a321f9c93f827f0daa098433d8815077e09bc100829d0d0628dc49089590db50efe17c80150daa09fc26b848f09e614643f386f504c219ec40a938d24fe0efc50089ff0bc61b6c8e289e6877f135c24784f30a321f9c3e487450fca0be40d583bf159628dc0c68f410d1a261a33dd56513c9098627984d70f2e098415f8a672c5629922d4cb432c562d0228ac015005202f453684d709e6123c28c87e724fe27b453e88790dea29ea1dfc14108324e842a280fb077d10ee0f4883e87870ebca4f43c185c20b4c14f4391805202f20c7c18d1209005600a818f00520e4406883c117622cb427987d917790f0633d85a8872300ac26b83910a8e123c27985170fce1d141e08b6f02de39d21e0c3910a8e135c24784f30a2e1f9c3a283c124fe0bdc13f893d12b606347a085db05361a0c07a86db20822ef21e0cb5b02de38e21c8c029140602f445587e70e8a49fc5048a5107222b7c43c8ae0877f10ec16283c08723280c45587e714fe09cc17b8a0303562b82164d5731401063e42384d709ee123c28c87e524ea1f9c3dc818f015a0f0c1c88803077e18140ff87d916520b2459041ff83fe2caa1dfd489108e063c28a826d09ee123c26b85190fca49d418385130d6e0bd41df87df1626182c06d89932b1d0efe13f8bab09ae13dc28c87e524ea1f6434e83bf0fbe0084591860b0d06556407e819f0ecb56dc00946b789ee123c26b85190fce226c3f08b588a2b13dc24783c30a2a135c27b85190fca49d48748b9d2b0a2c8228ac4f70eca1f845a143c389ae14643f386b703ce28f44f483c3149d0e4627b848f09ae1e1c28a418f8056211c27b848f09ae14543f292750fce09cc17b9489060e00a443f8391031e1e1c5b688c983c6551c3ef82bf0c16007c12585db13610e4627b848f09ae14543f2927511921f9493a83910f0f1f9493a87870fcd2326a118a5490ff0bdca448147005221fc0f18485119217e40bf817d0366149a464c49303c60bdc18381470af60cb44d893f3214e0bb49a184ef00da119c07f8657051921fe42384d710fe13dc24785150fca49d434e9423165e2d0c461c27f00421a0c7a08afc9113086c17081e504ee0ada43fc27309ee123c26b85150fce1f9493a887f0f0f1d143c3873290ff0bdc43f88890356508c4f54889a846299a43fd42314a5211e01483248f0f0afcaa342c98da60ec430792af2a920ff422f82c90f0d200e5b687d9163510ce180879687232cc4a118b6685fb1254147c69d2645098617e87968413183c7564029a9ba00a4130820929120e4442380472a5210cc401828f0d5613d468495a50d2a2e4a423c0471d9613d44234391805252241048261072213dc43f84db2c1e1f9493a88c290ff21fc023828f09ee146c3f29275008e4abc34c88892b4a230e5b0811b01b62c1a444cd090aaa33d21c8c2610dc6574c1c8487f89ee011c4234877956a564c69b4433956210cc55b484797222ad4ad28d3690874b6c1574803808e098469d8ab9094a54a44214209808e1bd413088031a762ae410484a509b2210e28e87e70e8a564c5ca4803aa5213dca44804700521bd4130839110063424ad28b60900713dca94851b0fca49d43f3811b0632036c21f95a5160d10fe69c8b1f063a33d21c8c43f156d0986014948904c21aac023839101bd1d2e43c816f1499037e06f874b10060bbc1788b6c900734546898dc916351aae35588ff10851d2e3a5887f09ea1f64739880316d91d2e68a8d0b1a2613d4b15439184c200a442386f50e9607c443b80990722391a43bc88910891d2e42386f5008e3412381c1471f46046c21ac67f04721c1a0ffc0990e562ee412c81fe84c310d4023826109ea13dc43b426189ae146c3f3874504c21f645048b6c84c30984af2870284c3098451f4435a912144c0b880290236011c26b843510ee034425292670e961f9c3a285a8886b135c27b851b0fca1f9c93a8745086a1f6450480db162510d602388c313d210d413f891915f5) (q (ReplayFast.packedGroup 6 0x23e01081970fc20ef4289808f091e151c1af817301822b0c24d84a31576251c55340c183c20bbc17f84f70da618ec26d95ad012a094c06087430e9207bc0bc92750ee61ba426181fb0b0619cc30b855d0e0a201c2f686bd21c105ce6a2849b0946200c69e408f85fe13dc369863b09b60504aa593230a32185c30e87e70e8a49fc147854702e621945618a4505e6007c1d38761202a1b7c2f4808f01ee19bc386873f083e0ecca4f417389ee136c28c87e724fe1d14ad5861905e61b7c3378172851f136c147417389ee136c28c87e724fe552c369814105e6007c36f82cd02e51f865628e9d1dee1fc424787e08fe33bdc56285130a8e0d7c6a395ad0e8a1f9c2068eb7128e534477447e185ea13cc45595ab0fce351c13981aa832f1f8425282ff09ee136caa585190fe213dc26d954b2b56065a401c9471a4d1fc630887e51a8649d4a1185468fc33bd477b8ac505e63e0c6a3854709e6123c4558a2b28661f9c2ed86830e8a1d8480a808b01ea3dfc65f47d9874e34322f7c5590bdd1ec600a8e0c8b5f385c2d78e208f2f38a42438e208f2713dc1d34697a8f203f407886968f0f13dc27a8b9e8f0b0444a3c477d9dee184c787477183ca4f0a3a5d5a71add1c76a2387248db70b8417c892107b60634639467b89b2136c5ac461f8d3a212230ccd452b5a2e722e1c6130b8516a69fc85312595156e881852f92ce0d5a162c2c52611145e248951c89af1084027444183d64b2221fd3d710b510f61f7841d876e004a0bbc17702f21e1220dc4fd0d3a55c496c95268833183c4374413883210f21cdc39b2a8d0ffea7593dc87f30bcc4594367831a4a844c2844107b50c7618e8366877f0ec405b84fb0e390d9627285e7013a2824a8c83ca86b3062c3784357a42e48ec1c09104863b2274162c59925ee0922156c107117d063e17c818e80e3144c014835f055a01c400a95292c0e1f9c93f8745091e13cc72b8b61150a56ac3b090151e5249e4684808b01ea176c3418f7f190d0ab600a80711bb909861ab83591021086e13f819305f20efa038d4dd2a52008418786d5002a00a419296070fce1f2493f9489028e01c417a827f102a086c1308b93055e2c7c35b807b2526079434180f525362e2c346827703162282130c63b05ea09fc3e487451242098417a81930d6e01ec34180f52536053c768808b0d1a0c6c4c3421b84fe086c37a8b9084370bd449086f51db901c601094892a5200a400a83252c0e1f9c93f8745061e2d3470687611e52022c2ed86f500e20bdc63d826f1112086c78f86a30d52255a010c015055a3a4c00a82ad1cb200a400a82ad1db2008477084d92c0e1f9c3a2927f172a266c80a868301ea1c8470742adaa5200a400a8021055a0c94b0387e524ea1f9c1628e911c7a49fc0a38e8f111a0abc5b98de91b26346413f878905f200041df42c58052005401083252c0e1f9493a87e724fe1d141628b611cae39543b087db1e5222340458d090bb615ec6c042c5802a008401482ad064a581c3f387450fca49d41628b931dba09844468e0d092636c2162c307002a581c3f3927f0fca49d4162888d055e581c3f3831d05ea09fc21f849312422cda18ed6070fca49d42478cf51ada099446442c58e8a2e4443b82f7063a382a156c015004200a415684d929963b7476b810d1d5a183c76642ad802a00844238433186a307421980152c0e1f9493a888d17e630dc3f3927f055e2f7c2498bfc804354a401041ff83fe1d0a130cd392b262ada010c0152912098416296070fca1f9c93a874524fe00847498b731d22508c3b08f291b26022c2ed83651a323e2454b4021ac0e1f9493a848f028e0c1c17a82ad172a2e4c34e942300422d8459b86830d1209fc3908b8b053a2eac07e8293072307a400942adac0e1f9c93f87450fca49d424782ad1dc2405493c80f50d061c8472c42ada4fe1d14aa39423057e05440a980f501160e446d88493055a2ada1c8c01f24f2176c34187211b020d946848f8915090b16b0387e50fce49d43a2927f169a383c706942305e637a40a98e0d1ada022c79485db0af633d47c48a7084c300540148ed91d1600a400a8b8d09ee129428c8e531c0e1f9c13f82f512423b5a0ffc7cf2ae105b60868c0a821709dc3fb40df821657ca02fc2f910290056a6e80150dea05b402f80de82db135c00a816d2912017c423848f09e6145c3f381470daa07fc37a82610cfe175445e82c387f218cc2cd887a83ff05b402f801529121444423848f015a135c27985170fce1d140a386d50a261bd47ed885b0c0a104c35482c304c20bd433f827f0d0255ec41680f5208207fc3ec877115f609a44c842618c0a02b493f874504c207fc3ec83fe858705b428980150dea104c02f8605015a135c423848f09e6145c3f387450fca1ee418d82c3012e56940b791451ac10b0e0ff87d90ee22c844398b1680bf537400a948900be05b426b8547091e13cc28b87e70e8a0b0c1628493168d0b160b784931bc90b0e26b8547091e13cc28b87e70e8a124c8b78aff02de320203dc2f700f5017e0b685130cf6104c00a948909ae151c24784f30a2e1f9c93f8391076216a416282c3293e106402f841b1682202c5a185e30db62cc434186b68837135c2a3848f09e6145c3f287b9062a051c36a88730efa2d5c5d2860b1fb62dac35486a304fe) (ReplayFast.packedGroup 6 0x1f9c93f87450fca1ee43ba80f91c6a386412b80b70c26038411686490336320207cc54700e213cc289823329a240543b08f2924f203d407c80f7011602342ed85590d061a144538e110b5e254405b85dd04c2184c2014233969e2d5c05b861304ae2bfc070822d0c92066e137805d033616940ed41ef8116176c2614173ac0e22ac26c8b5882a7054c0478173147a29b453e86f514f6070e34a8a7282e701c4047851305fa14540e1835f09e6123c0bc85ab0b860e9c45595ab05e633e43f287e7145633dc27683510f72176c3098173082a08cc045833b1765070e28a81c31632340425284db29a233e44a38cf719e6019c0f741c38b06070c5ac87c5169d0bf63c781528387569cad68e190e8a53443f384d3081a251c6fc417996b22c64a518b5682a7023c0e1854702a629fcae982fc82a7151c023815302f2583c3f38745004212945ad84f30a2638e42d394330cd24054456876082f30bfc468861716ad054e2a380210bf605e45ad84db115638e43f387eb29a20bcc3a2927f0f5238940a9815124f20d4404580f50d06101c6618e1b091a0cbc256c34f26f105e625682ff091e05e430bc4db03f516ae67f95a516ad070e04785ab14fe574c17f81c31ebd16ae2d585ed9a062d6cad38e1a8b5713dc25685aa8b872d64ad58d008b572d3cad28cf68b4f2e9c2d388630b5338e45ad85391c49169e5ab87971c69160e70b8b570d8233fa29dd60124f22c6228ac25704a633fa269cb5119f238443608a74891b29bc6fc84ad1c09107e19094851fb50f0e65e952519710ece44a8d1486a313b43a2927f202a1d8493c8f2901ea022c34185db2bb20fba0ffc1ff27410c9e0c8952a85330bc419b9527174906ae3f387452b5a34520cbcb1b066e2daa0c5c6cf0d122d92047c08f29ba1bd418d819705ea0c5436a814700e206ac13f872900f61adc20f929303ca3f6c0c5868d239a4d3c85941ab808e144418a8147211a06ac0c6851503a607543928fed28ae489c9ca81cd1a8217d20d5c5470e4e581c3f38b0103563242119c0b70801065e038851105ea0c5436a814705321a6437a831b032e574c11984ed07660c9425284f32c0e1f943e783c304fe19fc3c2809309a2105c23481070e4a534c04180128467574c37a82f50a221b540a3823304fe12a421f867f216e0c948e6960706a2041c38e42338942134c54741978dde1bd434c851105ea0c5436a8147032e09fc254843f0cfe024c19284f3091e14743f287e70f9e1d143e4832709da134420b8469020e08cc3924327891e42dc07a83272412094c12b848c864f123c193848d0c2615745904327974e13ccad28327066e184c30c4327974a104c5dc4197832e094c12b8d12832f065c28983b3064a14ec80884f3091e180428e87e50f720c9c6898d0b016e05cc30988a50801130e1d791a4864f13ccad283268767144436a814717ca10841da88ed06f9065e26182570b060c9c2ae86130766065a2c1c2570b05065e2c184a50a3a1f943f587750f721cf4193855d09ea02dc0cb4583894a14743f387452b5a0c9a2aecd4529a234f214cc6d5028e3f6c37a831b083e0a641e1ca8f0786095451f44d384aa0f0a250c9e9148e5344527441f8586175433f42999fb616a43058511062a051c84684a1064a123c269851d0fd6206420f82570c9216942c1855d03aa01747f688ef12fa022c19d93050531160e279848f064e56ac62a441fa11a144418a8147083e160c1298d128b07157402e848f11ee02dc72f455d83b6074ca2b86330baa0a4c26244d38986095c1d944a19fb6182c18a89ad09a62e9c2618257094201742ae85830b4e12940f78d448b4f02542d5458384ae14e494a8d3d094a07ba2aec4c304ae0c9a269c5110daa051c5f28859076e046400944c3891a130c77986c11771130e2468253064e14e43608ee489430404262448d96523584a688d4c883f318458886c119750fae56e89ff123a2b221e1ca91151e28fc2e18a86876713cc24783272b561f6468a43518fca1f9c3e7927f100a27e45648a470fb62b2a193cb6d16d62d8c2e18b1a851f1a7472141fb891a187a060c4f710d1023e04780c083df02dc469886a832f100c46586b8818303040cb89f1095a2dd20cbc0c116fd05ce05b95a0818303040cb8173064905e634e81792645065e0cb832721d1065e2528b9d09b24c8c2d38b6282e7123c0b9960b21d105ce17f81732c0e05e626c8b9c82e740b43f2414f93fe280415789e8818301c40158b9f0182011c2fd83251406123c05b8b1526ae022c39a805d00ce21842de8b86818313d403880c1094a280c5de8b2d016e094c26c84a105e223dcad087e700ce022c93f8b871cc61b82060cb2d177a0cd45d44093899a134a047c08f0042024c0608ae1154a13d417984db094a14643f3874524fe405436f80f50d061c8454940c185fe188426d8f5e812700ac26d92670fce1d1425686c109ea144c04985470bf6123c37f80c102f23b1c0a78eff02e60faa0a7c5fb09b63754045814f01ea254c66b4179895a02dc033873502e7022c9ab8cd6818309cc2fd95ea8127136c93387eb0f521f9c93f874509ea05040a385131aca24bc36882f3074e1d8480a86e10dbe12946a8808b0126023407a80f70bb61a0c3428dd51986002c696832f26f20d3c1a8835f0e1e143c5f281450785)))) (q (q (ReplayFast.packedGroup 6 0x2c4157808d09ea14643f287b902ba02bc1de826d0c760dc42de810f27620b0c1a684f1247644fc20192150afa009c968410f85ea267c16440b1a9ba013c00a86f500520bd40238fa3011a13d41888b990232018c0dc8335094a2e9c287826d028e02c4984907920fa45e491483f507f6527c91f84170ca611ec4be86b104763502058cba709ea14643f3874503723e8c1888b99008e09b431d822106e216f491d80b1011e08cc04583ce816345e48fc84f521a20354058835f269e1a0c2a982a1021e24048f0435f974e14643f3927f0e8a0d7c5b6960116350d7ead687611a290cd6287826d0dea0c4420386650cae002c81e870312fa4bdc0d4826102ba044c3b242338ec257ec527408d894a2e9c119851909ee1fc43c34063802a53740278029008e018c04682af063f129411642af8aaa046c381867d0d4a12ec26680c727620fba046c01529ba011c0278029094a101c00587030459018e02384a51f4608b2027c847064a151ca6e8015011a013c031829982ba06aea3c819e80c7005428986fb094a12a428e87e70e8a49fc0a7806304d2057428e91bb23f204ac0cbc1ab032e0a620a7c3eb029e128415788951595013e00a8513063e1bec27684210622051c1ee804e863f53740468547002a0c445cc811302323e8c17a850f0a261bec18d83c3063e0cd4a2b85bf0202317a19ac311173204640378486863f00541888b991f4604641e185130df6051c18f85bb0fa607a4adb8d4104390c7e18887d32b6e1bbc925408da9ba151c00a8513063e030c0628415011a0a4619a8c4a811b144c37d86d5002a105406280c305ea143c03182692822023416483950521062e3f487170356062c14ccbb904b22caa0d5c7e70e8a40540d5408d872e1f5423e4063894a14743f3927f0e8a0e1c1af838900c656b448e8c6280c72c4c14c8afa806b10841888b99022604642878147011a273447689cf0d16005c0318034863f537417a850f0a8e005418881470a261bec18d86d5063e0f7e5f283dd876e1f4a18fc513002a1bec20a8311173204647d1850f028e1234a2b84d30b760c7c1e7c19b0fa50c7e1ee83df079e013c7d2831e89a7523462482e12af5123600a85130df6129428e87e724fe1d145d3841506222e6408c8fa3028e0f0c24387d303d24f0cadb82451a82425404583df0dde240410e8f87241a1a0c246814f2bf649e4527448d8a3a1f9c93f8745174e130cad6848d0ab9130e58d960104b22ee2246c4f50a3a1f9c3a295a728661c4a243c311028e076c7c787d303d256dc6a0862b037d0f0e62482e119a50e266638cc50d2a31721c3ca37145e14e44f3435f87862c2219bc2c325ee25f219ac0fd00250bf68d5812f21d90b2606280c30622051c0ed82390f410b0e287829188fa10a40cf42618cb611f2119c7e70e8a396c5b188951a1508b65858b010a3a1f9c3a2822d01f6322a116cb0102a20bbc62a421ba77e06820fdc057083d066e0f493c282e71ffc87240c194120b22047ca01011e27e2049cbbb00722e6a047c33513d10236625829113990056a44808f0126023400a8d6c811b023c049808d0a2635e426c960f0fce1d1493f8b2f2a4a3ca493c82f302a21d844568d7081275374046808f005601c4289817306be123c04980c109b2581c3f387450f9249fc0cd848704361d8480a8f2924f2022c07a85db0d06229c6c2419b85ea0c1c0a381fb1676066c59841fb882603d403d8b3081830bd418381471686136c45587e70f9203046c6819b84fe1adc949868d058614fa060cdc5259e1a0c35b8d8c8127144c1af809314ca299c51d95d31086581a049c51306be123c279809309b20304b0384872b561f9c45a8ce482e7011c252817314ca299c51d869514b905ce049851d0fce1fac3a2927f0f520304ad685390ec24054794927919d6339404580f50bb61a0c4a38cc3118a337a060cb41066e2c5a049cced11ba2d0a046c78f011e53740498a53126235ec01084f71af2136459782f3074e35c40608d73091e581c00f87e50fce1fac2ed92750e8a49fc3d48761202a49e41a8808b0046023407a80f70d06156434287df080e330c2e58d6f1ad60cbc13093788183023c52980470e963362049c021028e144c0b9835f09e6024c5338dd9091e36345a184db115656ac0fd87e719da0afc3a285fb04e605443c680f50db619fa049c4d90a2605cc1af96070fce024c2fd82732bd6123c5a2869d11862cc2049c4d92c0e1f9c93f8745091e13cc049901524f203d4341872114aa56ac66d409389b2581c3f587a90fce49fc24782f5060e051c58b89eb168a03041789601003e2cc42ed827f012600cc59c8b35069e1b242b04173860e051c287804702e6299c6ec8b43115233b2060cb17168a2cec17880c082e7011c17a822d02e6251c0058be5206a19fc52a8cdb2b4e360a0b9c173033613d4ad383a719c908b63c38b17168a0bc42528869003e2cc459d85db04fe13b4210809309a200cc005419b94be1e4c534417396721f843c98db482a7232c0fb873481f314f46e140e1875e143c5f2408f811e054c07095d313da01c453e8547091e13ccb0383a70fca1f9c3f58a750f9e1d1493f87a9202a1d8493c8f2901ea022c34185db19860cbc19d8a7314de0d3c1c3838902521aec23640e182a6023ca6e82fd0a8e05cc3f588190e7a) (q (ReplayFast.packedGroup 6 0xbdc24281b30bea0cb40b5809f828e0c2c0f182f70af60bb40518285033e027c00943dd808e38e2019c0331baa516caec415380ce054a1e7c9d1033d0f2e1178a0e876709a4780416d83c60c2c3c8817d009b099c0f1830b0f220e440d9804d02fe085a073d30d0cd9011e02394dc80e30be40c68a210bea5012028c16d0649011e00a8071092600540388051008e0c9427982f704ca19ec28d87e701ce36e45a3916f15fd039e6f2916f190101460028071008e0c94247851d0fce1f9493d84f3002a014407383b280a3099417b805081cf099417b8db915ce2d1c0738afe80e3001437a851307ba01c433d83cb079e0f7c58c8cf72c1e0bcc29c84a509ea1f9c5158cf928661d142ed86830ec2054404580f5114d0f7e34a8f83169d0f7600286f514f6070e51e81c314f90f3e0028e1716ae569c67f43cb800a2d6468095a71c310f0e87781a504190ece70c8777180d0ea6063840707dd0e86a668d1882430124090439587ca4f0a1c8c267258d051616895f681771a7472440b991e23922003c00707ee02ec05c87ab0e1e11843388144871313b421e438789f6145a1afc30b2b110d3626f8412855f099c157433789c24b3a19ac0151ae90c7e051877085bf14143fa42c9828e2392161c5010b110abe16b82de8533198c1b54297869e14820fbce232946388204dc09b239607dc896409ba3a6026c90342758ada1a4211ec5e51dc108b65a58a6f2b5a33ca10fc4ed089e10943fb41eb81a22ae20dfd1af23f2116c8fa41b1a37e490c22d92328357183c2a841978d3a30620cac6810bb101de1298076831706c469d40638a1a0b8c3148fbd0cda16dc03140a181422bbc5ef4181829610ea0afc297043d053e13587b4824b10944a7406386261bbc3508062800b0014a44410f8bc60f2a077c1e3122217cc0c0408f896e5542031c681207100d6abd906080570e446244005800a01c2014d1bb08c648a2013c1c1053900162898005002a00ac01a827f002a144c0b88027123205740774027805200d43c2827f000a00540138457028e2eac00a806300160e4433f4063880e0cec03695b0806b00a40028015004e115c289803502e20c4437a86b3270a0a6417a81b900c6031c0478245049618940df868d0322374a047c2e1064e1a0201ac51302e200a400280151146009c22b82f50dea06540cf86b3270a005401a924b00c70bd4329951f04920b840f585952af6005a01ac2f5002a195c25280632a3d00a600280150a2600ac014815d002a009c22b81470a2605c401a827f086a4eac4b28f74806b00a42898171000a1bd40ae8027006a115c35984a52376490c231922904ea492a01ac015000a228c01480c50a2605c418f84070cca01bc08740298a26001400a8029005709b40b84029800a0054451802708ae144c0b882f50dea00a4015808f04fe3c0401a93aa811f115c25286b3063e115c8dd924308c648a418e85bd0d8648ea015c015062200a40b284c1096a144c0b880050dea0bd40138457094a228c203865f0cca195cadb951f04920b84015822d006b3dd40d986af285e14d4830402ba07a00aca7e83f0805701bc0ee4029804e13cc22b80050a2605c400a82f511460c44015803501de00a47f9934f014a0a7c34184a5174e14643f3927f118e023c93c8a90806b009c22b851302e20bd401a80148057009c2798457094a0014289817105ea00544518311080e199432b831d2b6e547c12482e100aa00ac0778125269e02949af9375053e4334a7e8683011e576ca198aac81630bbc26d8150811b16d42dd8016800b01c428980050e01013e9fa804f0c7e1904929404fa4b6190c92a402b901e334a002c31b009e023400a81ab009e005405881470a26001404680c501860bd40138311094a00ac3d0849309e62e9c28c87e70e8a49fc0a781470a26001421a80af05ea0b8411e8fdb0d324e0407a815f00ba065c47b415f89261f9c3a2927f029e051c2898005086a043c2d2818b0fba46c2058c015009e02340a38513000a10d40d584a5002a124c116408d82ba013e28980b1009e0054134849305ea009c22b8311028e144c0778ff30052023405289cf064e1bec30091a5098e057c7ed82491026167c988829e82bf52b4af4821c81df09a442f408d804e115c2528513002a013c134849305ea13cc1888ff3269e0294014829f0d062e9c9c085190fce1d1493f814f118e433420a83a1011a130c99b9204811b1d1449083b32b5a353a027c5130162005417a81470a26013c37d948b117a0c6ca988fda809f0c6c077802708ae005424982f5011a06540928055176e20742798311034e091425295d305c2146402787e681df009c22b801509260bd40468195024a015440e881f06360bd41888513048a057c17086fb082a0cec1d4957b2919013e0778921009e28da077cb1316222c2434a8afa809f1d14027408d8a260234058c7250df5023601380150636124c22b82f5006b0c4401a827f19a500d6669802985c203ba013c325002a00a414c8026805300a401394dd002a0bd42878311028e00d400583de80c70b8428e87e700c62c044908a3680c714743f387451602013ead688c0804f013c00a802929ba011c287826d0dea018c19a80b1018a05741578027011a4c3449a408d818a0cda013c01529ba011c0278029094a2e9c37a8063066a) (ReplayFast.packedGroup 6 0x13ce12b88ca883303ec2324099812e02642154279a3f248ec88181d104f1008e17984f30a0a1b4c27285e305e6106401144f78bfa0cf49dd44f5978a319c64c803919490d66187835889e714149b144d58bc61cbc43c42e785ce1e921eece5507ba3a3c0b38c351dba0ccc26a8edf09f22e42276d5270d1220bc3e5833689832a8426084f3143513062608adf09da27fa260caa10dee1302279c167098113b63718add09821bf42768ac9055a08bc05e44ed85e6549c199927f078e2a3a147c277207e004a05dc28f01763aaa26dce9d2a8e3a5a011c1410bc6008a215c42b09b62b940b38b1c89b710ac58e84db0dee2cb226dc4db165227a40678b2089b705540b486f90855053607192690299136689381392295118611684d082e705cc09d813921a508f606880951729062e0c584610bce08f2230c7151dbd0e1e58f85e517250b5640d8bdf0bca30da0bbc5eb1869056e594872b17210096012832905ce0b5400e85db209903de17280010535011e02380f6813f00bc04f84a5286a10320acc02f013e115420640e58bc61152011c2f310f211541078829004649ec0bb815901ca056a199c333180a11840b38df2866737cc23083870dee38da002c005066513560028e8c89a7001454644c3800a298a260c00515ad12ee0028f08896f001455944b5800a3782256c0051c9912960028ac68947001461f44a1800a300a24dc0051cfd123e0028cfc891b00147044487800a29e2232c0051c3d118e0028e2688c30014717443d800a38c221dc0051c6510d60028a4a8867001463e442b800a2c9a20ac0051705104e0028b54881b00144fe4403800a28ca1fdc0051cb90fde0028abe87eb001456c43eb800a2cfa1eec0051db50f3e0028f0c874f001456d438d800a3b021c3cb57070e385c714869d18fe1bb46bb8f3d1bc50e1e0028e351c5e0ab4a688e20855b0c04282852d10761d4449181590d320ab21abd4a529c50cb65be80971d210b7e17989ec82c7058ca40817085a343bc196826306ae0b7c2778387018609dc1688918870f0cb4877826306ae0b7c17b816886fb165ca5089d1043a1aba1abc263065a0c2cb0281e321de0d5c0be879105ee23f4116846509de245437f8169033e142c215852909a10d5e2fc92ec82db176c2fc801d02d90cb69c484ee85bf078c95b92a8852f05f4340824a84671c2435f885c845b1b5c36c801683ef0ec43d6953a8387001470a41b58dde02ac1be41ab97fe1a246034179904a2f620a9c153036a3144362926482a71a0c35f8c510d9649620a8c55b0a5e572c1ab40f7800a37c2059c005193d02c67cd8016813f00143b6402f800a00ba023c0050f3500ce34e8a92804300144e9401f8bca178c68c401589120d32003c6110c423bca002c005035613dc01980072b4a054c00f80b3006606ac27b83a7008e008400382f309b6027c00a8cf9128e33cc20687e70e8a054467b80f50e9e2f5c0fb8cf0803f00cc0d584f702a60e9c0238021000e0bcc26d809f02f2123c45595ab003e1f9c3f58cf90bb61d1493f87a919ee05443b0853b01ea022c3418cc31baa0cbc2568cf2800f00cc0a982f309b605040d584f7013e00541108047147a00841d38a75038602cc4a38a6f094614643f287e70e8a08cc058802301ea03dc0038a6b141607de1e78fa2838700cc0d584f702a60e9c53a80470042027c51e82f309b605e400a94dd04da115c24788ab003e1f9c2ed874524fe29cc11980b10fde14ec04580f50d0637546618a6f063a4edc14b4153835613dc04f8a7d094a170a019c1ab09ee027c0bc80150c7608844f68897163219ec5ac803316a60b7c28d8ae70fce1fac93f873d0a761a0c17886e1008e00843b784a516a22d1c4e68fa3169602bc0a94033a9ba05e45ac809f0cf6581c3f3927f0a761a0c0238021002a06ac5a787e50f9e49d458c82f1091e007c2ed8b4708ae27b427b826d0ede1a745a8803316960c74033834f070e43fc08380db00e906ae04f80470bda29fa04fd4dd03560f740e194dd02f2005433d85470f6210cc2fd8c07013e37920e1c1ab29ba011c1ee8e38835753740bc80150cf6151c0238b5b004210cc2fd8ae7168e027e196809e82f30fac27b817903860fd40d595a519fd06ae1fa83eb02f206ac0e1869b09ee13640fb8f830a3619a467a87e70fd6176c3a2927f0f5240543b0927901ea022c3418cc3065e0cec11684a307190fd60bc81ab07ba53720e1c17929ba06ac53d83dd038505e61f584f729ba06ac26c8015008e144c0bc85470042212c2478ae7168e051c20143eba9ba06ac0238a7f16b638dc7c18d0307bb151c24783ea835700545ac84db29ba0f7427b8e3514fa569468085471096123c6038de51c3206ac34c8ef1190107de00a83f509ee0fec26c83f70826126c6f681f7106633e2209c3f707f613641fa84f70a321f9c3a2901508260fac3fc95ab074e33e2209c3f707f60fd427b83a71bd9100e1ef85270c16154446f8afe87f70fd427b83f707f6126c53a95a519f2123c2a343fb87ee136c1fa84f70a321f943f392750e8a388c71a8e19119a4e821fbcb5109360fd45a884d516ae00545a48b4f0ea606ac5738699168e3bc457f43f5808e16a21f8c60f16e9001e93a927b0da60c046648ccf2afe248c0bb800687d700542a3826505ee220447d43df83c6))) (q (ReplayFast.packedGroup 6 0x99a0b5c18300c606e437f406383060084002806304be101c2de83ab06c20d8c0b884eb05c613c41f483b7002602940bd8885114605ac47a86b085c7008400284eb080e051c17183ad128a0f4c23a42e386c2143c0a384eb110a0eb43fb833d07a611c4230425f84be0c22031c36106c6143c20381470daa0b8c7de806308de01b433383e307590c76a4293db25dd06e6288832105c5060e0c181b904bf059c64141b98612060e0108005080e09ac2de8fbd0cda189c0dc825f0a1e008400285bd04d6101c0a3815909d60e8c19e83d303060b16116931c84bf143c061817b04c106e60ac81670a16376c45181198622011c9d88164808f3fcc052402b881e031a010c021015e0c440a3815902ce376c64180ef150234147238b5d012a3e2493487c0804300ac1b8804702ce09b437a8325063a008435983fb06e20d3c12f9236808f00ac1b88311028e04640238ddb1502320c077850b081205947f980a526be069a015c02b04da04661358c8280570c442878b9902b213ac01581b902320dc41628113028e0fd419885b9030608b4213841d09a10fd61888b99023250c21d5c16702b10cc6204844880570c445cc8113023200aa184c07b005e10ca183c3ab0892001212ac14709a202140b2421f805e01ea10ec3310009042e23684af08d5010604288e0800b001454a80051d0609540208e8509361bcc7408de71f06345c08583230439042e0028c948083001402086e30df90106002849b0a560014741804107ea39e2020c3f7000a126c00580411d060c2434184e904aa042c04587610e8649d43e783071836051c285840317ca1344a6d84471cfa105c27e869d092a551c23492cd020e087a201c3d30971042e0028de706121a0c020869707ee126c12a8e8309ce13a494c9455011e39e41fc883b02d243a410e810b1b210fde0028e83152a09542ed8d291042345c2fd8e7687eb140412a84e706121a0c002849b008213a454a86d3028239dc3ae816f07621d243a684b30f66105cab0852e861300141848e82874f046c7d18851089a4c82184c005152a095488b90e11c7603d468b8de7088a3252145c689285501060028e83000a39eca688254800b00140b3828b14de0954020828b1c061d841d38005012a33cc37c86f71c0238149f082311ad50a2e1d3828b04aa01041848005043a13e448e86f71d750c265568eb90082095444a8d2b000a124c6d386f90dee3b0c9f08ec685170e9c10e8303000a010412a86f700160c2480a876109f203d4045828b13a2141c295831b155e269c3018f89034e19fc69694d303990c2600286f71d8e1be4761830915590e9e00283a70df230b21d3ca11043a30bc12a8f8317ba2fec1918bc680831d3441a874324ea001412a83f50df21bdc1fb92791e52010434185db08060e9c7028ec50fb634b418d8711195d100e12a86f70df22fec6188c2d0fb62f746139549092654da1d3c74324f61d140028255115e0ab41d38dfc87ef0fdc763404187ea1d1412a804107ee534461483a71bf50fde1fa87451c060e9c61743f582ce00121f5c09720390f7e85380fe874f0f1c10e438d884210e2184c0cf1d690c1e282830124f649d466786e92c12041c34c88bf06490aa624580fb29824e82145ce851c0a0e34145816718610a2e55782551d7e32bc1c686f91d8a3b1c7c18d2d04de124c1458faf1b51028605088271425026604c8b8b012a34c214ec4190825095612a829d170e0aa44f98aed170a033c5c042a9882a1be45b8429d882a1bdc5b84255882a059c5b8405f892e017a10ece4f16be38ec256821d0dee394210ec21d181a139c71d8a83256a392c7ee80390ea235fc3a282312b26341a10ece3b02ce12b20fec3472c5a0d120c8c33f03f9060e18881b9052d060618484cf091e0bdc25081470a2206041f582a90d561f1c23381648303051c29c8dc9066a123415483df100105ae28793c5139a1de4428415980f6027e01784b480f705ac0b8848700f61bd404f82f5081a0564269827f175603dc0c083f529a212943c2801282b3130c1d383f710760bd420683f5124209fc269409f82b20e9c07a82f5060e051c20683f5013e405488b80fd0e861a0c93a84d304fe0a7414983f7098607a45d5801282b31bd403dc48702b203d42a3840d0df6121c1fa815901ea03ec252807b06360bd42888307092610d41eb84b7080606440c18fa503fa0d6426941fd8dde4e1410e4183828e1a1c3ca85d1139e0a0423c407b8a72060c03d84d28307130c179843503c209543ed85e510621dcc0fe81830a8f5064269415987ea121c20686fb0a72056488b85e50d0610d435b84d287ef43a41fb453f80a6521226ac4e709a914f6a6b817285db021c1764483861a0ae415a815d090514ee13b88e7002514e6199802f098114d61708968890b1214142819f02d512164c9891885531aac37a831b0daa051c4c983190a6a3f6c154947f09090aa611c82a88a6b090ca5682b884cf099c97a452f87620f22290c5352c75147607c942e888309142208248890b0c141238485289912ee2cb84bb03aa066448994168977194c37d43cf879e1be437b8f0e879f0f3c37a84ba8a37193c302423d83e208f40f545198b0e513a28bc975027204cc8c54515a26e44840969128874302641d0809516e5144e1058b488a1b27c454d94d11545) (q (ReplayFast.packedGroup 6 0xfe2007c22d001d021e9e284211349019e24e800480b7175c26840598a560c1a021c0670009006600c834d0d12137c15f87cb105e1b7a01dc2d502ed003608a9478800716842bb84dd0e5a010c00092f7071e05c4006818100b205cc03d939300b6000c97481830696053c2e7801725de0eec14386a5010e1a2cacc803b0331053e0a784d083074e4c9778069002e0ed449d801303da0e540554069850e1a949a99599076e244a006c0030b4201a431985a100d205c403d8003001901a6034817100f6016c2bb939300021cb400192e902e6168402c85d52b7a4bbc2148fa311d64edc33f816880d305c403d805b0aee4e4c39680030b4201641a580692b7a053e21092ee80d318cc006c6f30c71000e0b9817100021cb42bb8069029e0d2c001800d084601ec9c9805b0c9e10e2001c1710e5a010c0b98003034a060c0f4951f1501060e0b8807b00b615dc9c980010e5a05cc034814f069601640098425049a13420a7c5a100b20f941e883e1033601ec0dd801280d305c403d814f0c7600042bb84dd0e5a010c97b81710306168402c832f2726016c034834b25de1084ade84d10c5e0ebc0c881e080d3168402c92ef00b615dc9c980010e5a4bdc0a7863b09ba010c0b881730306090411d806903de4edc149821109a211c408c4211876a0edc31787d30dee05a20f7c31f11d61f4c49d83d30af605a20f0ca7d13da0d0c53841b980f629f453f82ad13d9053e26e872d00864bdc0b88173030609040a7807b0982016c37c816502d1053e00084dd0e5a010c97b800302e206940c18ebd0372053c1f1847110f9053e39692f7067615dc26e8043000605c40b98183048208ec02c93c30982004c0a7836f218e0a2414a8608837315dc26e872d00864bdc001817102e606940c1824104760d2c03d84c1029e0dbc9c286f91bb5060e1c7818082e705c439692f7071e010c26e8183048605cc0c0c66d132213020b9c5a1288205cca7583e1030608e411f817100021cb42bb85a100d206e40f084bf030207bc0cc821112dd07be14082932b0507861f083d10002134421385f5276e0a4c08c41bba5de016c49d418382e653ac0b880010e5a16842bb92e90376060c0f083d103de11d4066850f1eea134449c819883df1684a2041e18aee4bdc0b8817329d606ec0c1838f0b42510497485a100b250040e1c08f25320fbc23f83b50dcd06ee97485a103760454a2041bb8e5a05cca75817100024bdc1c785a100b2004c03e818328aa51040dcc47108ee1c8a0c1c4eb00f505ce0b88001030605cc22181b901d206020dcd2f7071e168403480e083031cb402c8013010a01ec02d84d082e71684034811900021cb42d0818300b205740c08172830705c4274807a8077084401d4173889e53bc0b94181884251020b9d30b2661016e2d0805900b505c60b9872d25ee0e3c00185a100d2010c26e817101c2434409c813b21ae4d3c349833b1ee202b20b8c17102e71cb497b838f00061684034804300b2069c97780e128ca1d8a09bc4c502e6036409b4173a1ae04e44d54119823205ca0b8d2f7000616840348171023214f20b8c07d014e4ec419d818d020905b611e8d3a82d718445cf40939682024c57b4159926e566a097c995027604bc8d840e181c204ec34f408d811a07720a8c151075a001208cc12b026604bc86c40e7839e171a070d1030266438a06dc4c708521954009409f869e0012026c1e30bf205b406181ba805f00bc0b880db013e039c139804d066a078c070404d805e05c4073804d05fe05aa073c09f01b605c401780e7023210f2073c02f066a078c18d80e181c210ca06dc02f01b612d2070c4850fc5036e017848f087a3e243a1927501c2070c02681710dea10ec180850105fe128419a831b0866036c77881a5090a563c07387e281c300bc24785391f0610f2026c02f087a00bc026833502b210ec070802f0a723724246861104ae070caa480b7124e224c3de883b0bb6022c1d78745234a0a7480a40e1805e060424781590876013419a82f3099e12840a3817104e6070c28080b70c4218f424685fb0f1a060c41d883d0e8a1c643b0901501160a746ea800511d21004070846283070cd4874843a830300bc0ac843b009a0cd47c4825303c21d0c3ba871f03850566017804d066a05c437a811989ce0bcc01785391b921234a68846502321d1493f8761202a1b844569278823300bca6884650e721eec08c8463005e14e46e4848d04ae139c17981c3016e184c27d8fd3112607bc4154119805e14e46e4848d128e070c00280b709e50136017817104420c6c08c81f105ee01346dc883b02b210ec0c084b482b314e4aa481c2809b04640b8802f099e128437a843b038614040f182f70636051c6dc883b0dd6182ca8f80c3009a056208cc02f02e2123c7c18539023205ae37a843a823300bc219802f091e3e243a1927502e2070c28086eb0dd2182c34c854102b1039e0f484ba80c70c440d290ef09de0314061815d0d4e0af43fb95830a420df2023d1cf01cd00ce01980bc80430eac010850b0a221bfa010c021008e17ec08c4021808e0f941ea83e70042001420381470a1e567402bc5f7058a031a023c021000a101c0c1806325d6011c136831d00a620045db40478306018c975831102d6142c02381650a7e0e449d840478622011c02b8763290a) (ReplayFast.packedGroup 6 0x3060d180c103a5031e21080c702fe56fca86822d0b9e11d2149d10b19d2060c924425f829605240094255a492487411f92408137026c0398d18817f171c01892c4812341ec84081831e6900fe011829d0981008e0e9803f057a008c50a403f85e63e4c41888190f6620a43dc92750bc61b4427281410762558c307850109aa4abc16190e92a7655343d5864507fa02440f0845f007e02fc3ce825e80470c0401141d380f62a5c0e986f71571074e55b8a8514e22a5c4fa81d309f2284a0e9c07b02ce2a5a09fd1cd00dd023e1f7808f07da56641da813f0a45068e520819d949e06741498a46833b01ec0e980bd033a01ec0d1807b055a10aa0e9ca4100f61bdc0e9425191b207d601885c683a729440e9822f140d074e15e8a4083471bdc528419d82ce281a0c2c557030906268f8823f23f502a6061903080b72aa4a85834a808b4d04018943a807b0aa402d403789d65152018c5690b760c8401881c925ee07ba018c56b06420dac2b485650ace16e42dd85310062486492791e3005a06243ad8637006e5174152910722fa4f9c01e943907e500de19085650062159c927856b06d615a490c802d03121d6c31b91e30b7216ec18e922d03a2011479281d327960d32018c3210ad615a42b385b90b7602a401b92bf21221bbc1108031068206740d181d106620b8c3ad858b20e1068e35f9202833b48040e882c4806316e401b9091044215ac190836b0ad216ec298854f28ba4c24a70825500620bf4a58819c806f02a42b5832106d615a42dd85310a9e00dca2e82a529c20954a5881a303ea00f48bf843122b907d6876824d23c100f601e9109049a48fa0d1d1dd243600f48b940378ad60dac2b485650ace16ec01b8767262a0cc40e8833523e100de2b485bb03a6074401b832d21d900de9ef90fd245e00dc2c381a283a747649ef91f4815315ac190836b0ad215942b385b90b7614c42a7825103ea074ca2e81850eb618dc1a7835304a207d40c2875f10121d6c406863706aa3c94907922f007a18fc3fd941322ea0ccc89e83bd0e2202a21aad1df23ca316ca289164869f14c4a2e92bf21221bbc110834f23ce1afc8f44353a8a2132a1a7cf2524661afc918434d844242449264341a3b20cb40e890ec866b00b41ad8189240207d4927433186d609540c482c4830f00b40c341ef83de485487a8239241d07be198824d03de48a2198d0fd0376440a18ec31d24310cb68ee81ef23bd0c862dd85b9295d0c7e23a952c863b48b40f79106833f0d1c22380098a62067c004930883e705440f983ec844b49fcab9822483e74b8c2e781f285db0ac474942c5a462442c0f7921c84830904911818324490906120824d24a50aa617684d084ab0dacb01802d21e907ee68e84ed1a3d067e29983410775056e0ad842b0bce0e1a0c5c0fb15cd04f60fd8871083d03c61da81f281b349e47948f890bdd01c60f182f91a8201c2058c17f016102ce99894de806b03c4a48400d99460034a688b02801b328c02f8c83006a0034192404d8a560542006cfa3193631e4006819e806b017c0a38c830166326c01a82c5160632846e48c79192e1e2444f800a806b2c0c1288c8300be013462b80b30de632941868d2921c20f5c25585db18f21a0c64b927504fe1e1420487df0c1619b45d5803507120b4c335404d861a051c0f18c790f120be46a0804d0f19017e0598c8328e22c0c0c58ca304a2017c19280d929a2326a06cc11b1f46142c18684e92a7e22fc21080530b3a1a940bf878d04a9017e24a80b30316328c6338b0300be03643b0874324ea1bcca118ca480bf02cc64194711606328c179850b061a0c7c0b28107063a0aa464b8c9b18f205bc27487470e8204f407a80f700bd0c7e6518b03015e0c7c64b809702de1d2439e80dc863f02cc581818b19460bcc63384090de613b46528c9b28460d4441d431da8e2062c2fd80b30812320c083811702220aa464d838904ee01f447541b1863a45e2014c1b10052117422c91b8863b45d422d915c861344fc865818322810bc606a82e7a276450411f913e85c7487c91981ef2219094e68e82531b2d010627484212a7e010426842d596f6095c59942c59942096462b42278a0e2f92112c52d0855088e1628225044e088c8d64225a2b208948b042c5a34e46cc114915a857b059c03d429d8df201ea14ac11917ea0542149d4d10855095612a80ca805f00bc209428f98862bc45e6828f17c22ffc1918c10851f310c61084a3051e1be4620428f942e3e0c578428982da192a11bc2f305e210aa00dc3a324760c1c14491e10b3608dc8fc8643247a1734925801b274d0a26914863b2476492c3778635044201142bf81a10ed61e7c12f8457267909ce04b80b501ba1cdc39c927b0e8a079e0f38fdc84db44f489f845b2255099e918921d037649020c5cca11452095c63340d18c0a062c068913884bf0dc41ae400587160012032c065000909361c0800484830e0c002423f86fe001211ec4a700090186030800484771244002423986f60012108c379000907be1bb800483c30dd400241bb86e600120ccc355000906461a9800483070e14002416d8b5a001200cc48900310346068816c83030c3429d417785d20b9a0b9c30d051d05c61968aa2800f001c3be40c981922a92087c4e3021d00f601e851881ef0b5c07b414f89ce))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc48981c30d5a5662124d4d1051d0836124820d08810d5e0fd8d2286931254921401d803a015a1a3c10b1d310866a75948704310d16aff80a4866f1f3419b4341827204cc8a94339884a0eb218fc325013e042a00cc41b0256006217dc37312950bae1bc94fa857b120419242bb863a07ba152c02f24f909b61b9863484cf0d3c00b85f52c3d096e116833d001507be1d281ee81af035c86b424d80de042a120c31d23f108fe2c982c4842f53f410b42398a8645420b5cba91dfe3bf46e48ed2825b1c6c096816b167108a64cb800f0c0906ee5ae8e3f1c8e213471e410b86f60dd418e863b06a608e411f8147064a3a744bc8e9b15322dd4114869d092a37ac1208351056220ec3e8800b0fbe508c0dd8d951c7e346c3c28d2921c217842f486850c4616143fb81070215090654c8e8702de0f5c83f87431a3649d40dd423f864a3a741178c1e84730dd411483751d36108411c8b751bd608fc4a383a71c7d08fe1ba8b7506aa2a6474d83531d0e0f5c4108d1b0bb605dc4888c9884730dd460f837506f63a7474d82ad16e908a674a8e9b29a22dd20bec42702f900260a88009060d080e2108207009903ae10180eb0201089e0d08330837f05440ed8306836301ac1834099815a2a6c04c82530a2903560d381bf072609b406a81b0837f069c1c981be829f0df40a7409d8742074c04e8a40843b0c244958ce907c2117406990e2842b0d3c1f741fd86a6111a03fc07f014d078611683e883771b8c19284db28460bec71f92911b29067e1bb81648307062c147412d8c1e184c5a24129819a124c094807d25461dec99580ff023104a617b80cd04ca15ec0f18659042a124c63885270b1e17341b9862e821331bc96a835a80f309fc1b6958113a901962e7860680c3018418e8065047248f2030c061063a48b2032c31d220d00fe50f8a1d007e2792030c061063a441c126923c80c304b4030807900ca060c0cf834f04b6494c92283cd02120fcc09491a9064a11748e1412984b60dfc2688471238604a435e91a3286e49820cfc183025a018403c806504b65834a709577044e0f3491e81312379060e03092250b2604b40dd9218825b018403c825b025a489490c8665082104b6433837f033d01e685490570ad20baa032c06121f6444c2b483470ad23d0c12d960d0692089c1e6910680c3096c03090fb1e8644448838065222a50dc86d8183069e0f3408483f300f20dfc2688471025a439a0c1c573068d04261a783cd063d01e619291a908ba439a032c6c7222101860f0818300860184032923d00f20dfc84d825b0212067e0fe819f068904260c1923d00860dc40b684c080f30db48f585812352219c44e946b23820f648c3925b229608a403c810884370cb415241e18b4a09020ddc3710589068621080ec830f11341c74175a32e08fc8ce410982ea042410d417582ea18b43b581a0816307546414073886e4852037c19103de01cc03a819900620744192818706fe084410e806f009211f424084c7084e164496282670376194c058817d03c2094a0ddc07503a2072401892c528a206ea133c6592589087610e81d2812313c4004d475068a219c005842106fe0df404884d100120d1a10ec1ef04222a6c0f0c21d00ce4852039c199064a07840f78191042201ca109c375258901ce03a81d106ea0d5c16280bf12fe51444cb8213047a01ca108c37f134d07861bf81e1060e269c1a241e1a66a10841ba82068377194c12484cb1b25066611d809f2451064610881e0830f0af48fc402d86f619641a0832507ee00b411d9228805b0ef40f78199030e01d40dd81ef0392073c8f0836b005a158c0c8924327d21d9c970931506721ff4216934f23350646a3482bb04cd061e0dd819103de00a48dd85910a4251a42e282670392073c8f0836b030e53221fbc1ef064a483c0378049242a116c8da434183de0dfc4af935f08f906561bc834082fb005c0be819480e702bc1f68073118e074a04dc21901350fd605280ad01020eaa108c211242e06ec915421183c2084411f920e810f40a404343eb921a2b82055d5bd01550fa61a7814b2549079e1f587af0f6e49ec3a681e6871b0dfc1c6420786fe0b1405f820687cf10841d641dd877621041c741db83b6000c0ee43e1a2f6060c867438d86fa0e3203fc0ad00fe49ba15ed1f5037647c20f0d2152452078491d402f857a00ba14ec29d005d023e047802e87a71f0c0174037806e00ba0f9c1f3005d0896112802e8777585c01743ada90600ba113c227005d0106020802e875751f401741fd83fa00ba1cac4f7005d0ab6156802e872314b4017438f917e00ba1c5c5ff005d0e2641b802e870f15240174385a7a600ba1c1d3bb005d0e06973802e86ff141c017437d89d200ba1bdc6f3005d0de6284802e86ef142c01743758df200ba1b9c6f7005d059e0b3802e86e31024017435d880a00ba1aac529005d0d4e292802e869f13ac017434d805e244c14e43418626094219ac02f09d6163c429851f0c650cc62af802e865b14c41a4409d813a27c2190c6d918990c76295802e85fb091c29f8244809b013401742e385ca0aca02cc059005d01ee45c802f805e01ea162c5c7006216fa0ebc1d725d20c1a10fc13d060d06260c491f881c7010c071402f843e00ba161d3431a96200215ec08500fa4b9a14ec4290a45) (ReplayFast.packedGroup 6 0xd540918ddb01620004268893b034207841e093c280df0024015837502d23e8c0918885044e168c0f081c127860f6c6ed40658012048c1bd831d06fe08542c6941a809b011c039800906f60dd40b48fa3008200ac035831d2b3a0e0c1c0863925fa176c26383b70fa605ec00982d901e603d402691ed0266088a030c37506f62a8c6918f511d61013659884551b19011e020800906ea05a4015806b1f46048c1bd804706fe54ccaab92fd0d6222140f0804d011201942b8806080cf0dd4ae7823716f90186004812306ea02c2026c35306ea3c541aa800902460c7417082db05a60ba40f6819f007a005c238856f0745011e1a9800900563e8c1ba8f1506aa0dec18e858d110a0784023808905c20b4c0f682db05d200f431c84210a620d2cace404780120dec1dc941b06c218e2020c02b06ea05a47d183110fa607a4adb819b048a146c0e08d05063a0a62019c353112100261ba8008805b00cc02a400980122a0418e802d02d20e9c1928a6d061a01e4023402d801200b454d400980860c74020800904220c94a3780478332042a004c16900120c7402381a702ba061c192823b2205011e1a9816906aa0dec0058f1500120c7402390d104760c947d1842109a202040298387009a0a7c043405386a60f8c053404782d205740b08187063e0c9411d82ed21fd0106020816928a205840ae831d051a4734023804d00a607ba023c0092aaa55dc023805880830d4c0b48009005a01840b282cf05b60c44020813f00ce01bc85f82530a2d01be004802b063a073ca7e818903b5019e004870b12fe51bc2fd821704b50106004831d00810186004831d26be010611e90d080130c6c0b48353063a0024192837b0cce010402c945126be0594014830d0d650106333837b001209c49f18369235254b444e82ed176e0c34192831d043a00cc04f400984e200240568bb70e160d4c18d8f150cce002c02c804d07c64c24210832c80130d4c085831b1e2a092c138831d00ce01841be8421042222c41bd86610cce00240f984cd074e0c4c05c847f011e010434c806f052633a418483e101a61b1c882406f86362a944f88aa326b2053c41d406180c20c6c138831d0cc2199c17383ed01390186033810b04960c6c138802d063a13c4a7e806f06f61984333821500c20ebc54d836b061207e467288391aa101be18e809080130c74333800880cf199c085806706a60c6c015831d060e269c09f87f303965144150891e80cf0c7403383ed0cba0642033c31d00dd00761a9831d0756176c00e402d84aa0764033831d005a093212ac067053e10b418e930d28ba53848e6828c83b3019c216957682eb0dd46ed4073863a0ed42f8821480cf10b40ec813f00ce53f43f9935f28a20dd40b4819f061a0a8c6ed4067885a076409f817500ce0764216831d294a51740c8406780ce0c74039825482eb0c740ba919a83b3016497b802b085a0134a7e81d883f70bcc0fd409b87da026a16ec37d05b9023e1a7808e85630d74158431388420d6a0c3c1870775016e18e805a80e30c4c0384047863a011a1d4c34f07510d36008834c87f300ac73643f78246430a077c0ef005509ee015827a84270e8c0c841f583ea084a0cac37b03290fce1be84d681530c4405443ef922200aa1ecc64d00550e969ab802a874300ac2e0437f863a19b21bcc02b19a90dde0158b1086e300ac650436f82163b921b6c10b1cbd0d260858dba8683042c5cd42a982163bca0fac2a903e90cf6015941c866f00ac2e342a98b7200aa14fc5b3005509c6138802a852f17ec1c1429586fa112a135cf510215096e18e802d0321092e135802a84870c748a1423596ea10bc59941db8682076c095915683b70d048af41c3a23e04cc8924181838a1c1a0bcc69d0691052e9f19102825f042c77a409f8476490a002c09f0009048e2de802a8237052c15440c78b6a325a062c31d2475030e2258451084a03fa03ac02b0cc2076a02fc2f5053d01561928055021a2ba40958c1717f2115488b85db0d062f0c18d871106ea05e202ac6b302460c748df402b86ea05a4641802b00be01d408b805506de4baca42848280eb017c188819f018a015497592f10571015602a831d00da0c1a015cc83005652d47d1402b86aa017c02a8075063a323c18383630056320c7d180c302360c740a88307028e0a541438173030208d4121866d018e521a015c055063a054403a8c8f06ee051c02f833d04b600ac0be81c280ab05a402f8055018a01b402a8667145200340ae812e80ab017c188819f028e01d42db833700aa223c97f93e500be0c440cf80750b6e16c414b824b270a31e2125c05f269e194c12583db18f10cde3298fc700bd014ea70930d00a6067a176d1a9113a067a160d4df02a505f6263817c83870f8c0e1405f866e059c1bd8ca500ea2c0c19b831d1452017c0858c670a0221d487480b70c4220ec3ab874505824e846518c9b0562325a03aca29008601d418e823d2205036693f874524f21a1406c421b9d620bb47524041a44e010410d435b86ee0fa40bd41c38386320a19bc37b06ea13d2178ca030097012c4f2418985e20622148c41100110786035801280f702b45db837f068a516c210807b052223b41b081e084671084021823d02da0844103910e83ff13fc08680fb09c208cc15f83370d7e07fa0e1c34f28aa)) (q (ReplayFast.packedGroup 6 0x2dfc74988211bee176c0c6807f074900de00e832509fa002409182f30e6620843a185db24ea55bc1bf402180320074192837500120dec0108d251a46508c41d874500ce10ac1ab876105620272010c02100320dd41bd803704d62dfa01bc02100320dd4004837b063a00dc02d8eb0806f008413580188043006400e832506ea00241bd8aa515460bfc1cd81d313e20ac42864019803a0c941ba8f1500120dec00c8a57154a2a8c1e58a6d062227c428680ef0562068c1eb81d280330074192837506f600ac00c80211b3e33746ce8271166635a40c683231e3e02e4205402180320074192837500120c7424a80211a4610ac0fd82b1015a027489f4021849600741ba800902460dec015863b00421acc05d920b24b209743c0931502ea06340c291d480430d4c0f1824b003a0dd4004812306f600ac18e830b034a0b441ec82fd074605a419d810500c5006608581f1003a0c941ba800906f600dc03380211b3e3674599878b0032364c1588d9680430dd4004837b063a00845bf8eb129a20f5c10d4021849607c400e832506ea00ac0238b7d012a125402680571f1a008202bc31d227d013618e80ad227d011e00e832509f607c41ba800902461e2c023809d015a2dcc24a91490d924382023c01d064a1a7412581f100ce0024091831d0032011c19d888702f1011e0f883750012048c02b8b770e8634a493a85db0dca182c1bf403786ea05a200ec047003a09c41ba800906f60c7401b804d154a2dfc692805bab0a534410d4037808e042c00e824b04e20dd466e8a5716661e2ca688d93006e365a026c0470216007413890e910761d1493f804d034610ac1c8952500ad013608590e9107649fc023801d06ea55cc7a881d3006e1432023c10b003a092c138837500c2367201bc66104e200241c58dd5076e0292019c3b703c100761a9801d084200dc01983751e2a00241bd816902ba0eec9e28361128a40a43588163139a150c92f401d806e00cc1aa800906f61d8c026804700b60d841c9801d2b32250418e800902464e9a02dc353001200cc01b876302460dec18e8261294a4e9a02bc37516ee34747c48ea2809b00dc0198763021602bc03283751e2a0d54004812300560c74034805b0112489c4c0807d010601cc04f810102a20174037804d2542015a037c37b06ea02640698515019201bc41d873921d2037452a406f80ce0dd43a2927f2742526c060405b86a600cc03480370ec60d541ba837b00b6193c313862500f2172423f84c9059205a202dc00902460c741bf805b00de01d40a8406f8012016c1b0812306fe00cc034803706f60e4c037955727921ac4004812302a501be1a983751e2a0d540bf804d263901a60048123122a23541bf403780de00cc0408087011201f40158037035a01a40088065262601cc047842708de0244069817f028a26e2069c375013902460408033011201bc043807d005600dc0d6806900e6023c2378011019a04049898f750122070a047c35300660204044801100de0404989808700fa00ac01b81ad00d20dd478a835509a20b9416b800106560a6c048809d038501be1a980330102021c044807d005600dc0d6806906ea3c541aa80090246108403784d1009a0e1c318832106fd01a61a983751e2a0d540048069075100de0198081019a00cc040808900fa021c1ba8f1506aa057404784c90842109c01b807308ea0ae204fc00907fe00aa039c00902460c741d18073060d016e0048123063a0e8c02d8306806f0024091831d006e0ea432788f881230dd4289408f86a600cc040816102ba021c1ba8f1506aa0b8c268408980ca032a043c065010a032a040c03300ca0204042801300560454142891881030d4c01581a5061600cc057835506ea0024091837b01020d344e8893b06c203d41748001045a042c12393dd0c16193c00e804d0af24e2403386830206068c2158d19222e18f42808d6481030d4c01581a5061601941ba8f1506aa0024091831d002607a4123864f0c4e02041d180870002134423a84712b19021e004812303aa00aa040c03300fa0c7401b8009024600ac03794eb03a901e61a983751e2a0d540be846080df0d4c1ba8f1506aa002419f842108c10196004812300560c741b181b080af11d402b4041863a45fa019c009024600ac18e81bf06a600241ba81690246010478a835500ca01bc05680a7214e020403c831100660abc07784d1096211cc0a9407986a6010418e800900de029c040806507260dd40b4810b1f463c541aa837b00e610841c484d10b1a1944831407386f60d2c822805a80df0024032837502d2048c0208fa306f6008419d83e506fe163413e82c080cb00241ba8169063a048c0208fa306aa0decace8065004200741ea83b50c720dfa032c353001201041ba8f1506aa02b405381e501020134268842712c60fbc0048123063a0e8c02080a701020dd478a8355015a013423a83df07ce015e3048152809b002436b89630f1901061a9837502d23e8c1aa80090056011c035804101b6013414b81772542376a026c353001200ac1ba8169008e01ac02080db072611ec23e811311d6073410c92a101fe0b72023c009024600ac18e81be80830d4c1ba81691f463c541aa8009005601ac0208047009a0e4c19d80650c9e0f4402b94a500de4e5c1a9800900560dd40b48fa31e2a) (q (ReplayFast.packedGroup 6 0x7560df8373039b0d1c74380f11d3506fe1e28373039a04bc154822f29a206fc19241cd86e607340ea81d703a5075677b94d103a9075e24982311c31075677b82b11dd1074e06d81c2839b0dcc0aa816d047a031419b80450252066413793430b2a47b40e18dbe839706343bf41c39b7a08bca688db7055a36d20dfc2ad06dd034e1ae916a81831d14060401f80c63a4468c8b73003e034a0cfcd2300b6179c12140ab9c1e2d6c078807e811f023c0788b5c8013067c004404d871210841be804d06c6005c055801282970ee403e40dd89ca025c0a086d101ba1d0c3a4874d0f561ecc41a8417079249e4197868305290066192831d0476010c22b814b003100a601482bc800708d4001411b86a6046a06cc0d9000506be1a981ae8013002414841bb8006002411941b98012080a0d8c0090451069e0dd800282d700240b580028347002413640ab86a602aa0d0c0090719067e004820681ab0354001419d83ce000a0cdc0090585066600482c48323002419a40e381c6000a0c4c273000502ce1a980b2830f0d4c6af418580120d4c128400d801a000a0bfc00905aa000a073c00901cd034600480d0826f04dc00140d781ae000a01ec3530079024e00480928087010c001417d801209e20adc00902b505de1a981768077002401d414d829a000a096c009025905e64d5800282eb434400140078012001a0b9c00906a610fa0b7c009132d05961df800282c7153400141618012215a06fc00901bd0566463800282a31cc4001414f919e000a03bc07700050516441800282674ecc00141278932000a091d3070005044e2ef800282170024b104103a956000a079d40f000503c66e4800281df43ac00140e586a6515a067c0cf000503760b7800281b74f8400140d39a52000a064cfdd000503063998002817f002409340bd9f06000a05dd3a5000502e61a9847e812b025400140b5816a000a05bc009257d02c605b8002812f025c00140af801226fa051c0091df9027e004862e813b0024302409980122daa048c0091ce5023e0048e4481170024750408980123bea043c009189d020e0048c1481030024611407f80120cca03ec35309a101ee0048d2080f300246b0407580122dea039c009177501be0048af680d30964001406784ae000a032c0090c69018e00483dc80c300246eb405b80123aba01fc0090df9008e045818e8007002402d80090006074c0b380630046018437184c1007e2b0c1f58365033a124c53e40639402008e004800300c21b8c0e984c10bc6008c271803f00c60b7c437860f13ed018e00484c100c2000c371803f004627bc1e3874524fe030424982f080c3002400181d3098201840318ae10bc60c6c501820f011607ac53f83671471018e1b980618012016e00181d309822a641d88aa30da2138c02d80bd09f6018c4f8814106860a2c3d5832f1536105c03080e480c7002400181d315461304414887913e1018607a83ac80b7002400181d315462a641d884c113e20d0c072832f01ea0f9c07d8a9a80b30c7491f4057a746166400d404d80120d842c982110521012e00485d30c5d011e03d8c4a806f0e0c07883808043002405f401d803a0082016c5310ace3fa2010c353061e0cec1ae884f0de2216c1ac86a9110e17d42b383d2803b002478a833b06ba1b541a78169027a0e8c19a878901860fe42b383c280330c740cc40038012006400186fd0032000c00e802102d100ae08e931e804312a4536401d801202f400c800309820c3c00e8aa313e20d4c00482b102da094411d80c4803b00640018a9b154602f414589f080070dcc004801d017a000c34e84c102ce08bc4f2831d143a5344147835110764abc50a401d8006007418c8167004200b401b82ad005500de4f3822b009500b600484210636059c50e89e5140a0ac41088207136e0162010c1670042287412489e48043059c00183c7004200ae51b822b07d5008613f892113ce08ac178401d82ce282c53e89ed0372534453a400395c200241a98a030042007418194d100162b3453f821108420bd413f8203040e0fa4a5380591226000c4ea402180120c0c05e8167143e280c0ff8acd15c229fc17a827f12421d447a6936b147202bc534824f064e0c6c0d2820c803300645408373152500765708a030562556a00cca8102ce0064083801c803300243718167005a0c7400c83bb00420e3c11f859d20524e9a010c1670dc600b400c831d00420cec4e681592051008600486e3005a0084260838f150e4abc41d874513de2a2448e8a9080431a641c78018803b00242608a0d04122a1a00cca8913de53445484009803a0c941ba837b00560064010803715463ac4a11883b0e8a2df46fa80091d22410407a84451c8d002601b83751bea0074192800906f63ac45be8019284620ec3a28021024600ac18e85fb074a022c05185451d460cec09281e102a100de0108271001200dc1fb801904420dd4091802b063a011c0c6804d0646075c9f680b0809b011c01b801d06ea002401085fb074a028c138802b0f0606340b483f716ba1da440b934702e5011e1ba8b49006e0dd400482b1121e082c88b4037804209c400c8375008e0bfc0268a6d1bd200dc5a4404d803a0c9400c8047284620f438c883b004209c41ba802b031a3c7c4f88b7320b2042a023c02104e20dd41bd802b154a) (ReplayFast.packedGroup 6 0x145ae4009863a466a002c03f000e002c612801b1d3600140db8e46800b007c003800900163a8c07d849f003230940a3800500ce00346ce802105a2391a010c35d00e204148cd401f800e0024002800b00323a8c24f80fb0042309418a86d5028e007c1ae8241233603ac082815f072a0be46a093a701ca099a00fc49f001600140b885450e92328c39e80f3025e367200dc00b003200140048325092a006c00f8ea301f600860f18d9d00ce0b4c74d80b1063a47e48bc919b040208148e69394803f001c0f18d9d064a309400f835d06763a6c09e83a30c26064491f401f86fa078c6ce806703be050474884e51d3605dc27d80b10c26059420b82cb03ed006e003800b184a051c0028df50e52391a00cc0070016309401780088017001c00480f1001630740178007000a002c00494d101e23a2460e8de9007e00641928495062a0be40a3801b0dde007c17086b502de164418e8056803f001c7438c1d0daa22646c9861300b1006e003800500160024a6880f11d1230746f4803f00320c9424a813d062a1b540a38fdb003e042c063831d0035007e005800901e237a413f81a680330c5436a82f9028e0df421081b7034205dc01e8d410502007c19f80190099007e21083ad097a0e1a00cc14707e60cfc3d181b502f5002e002800b29a20ac464d94d1056237b41918e408017001c00494d1047a056c0228021001606ec00c828e8017001c0cc859500420114021823d007e058c0ca8fdb05d6500c0668bef26be01441114005800e0024005800501e202f400f8bdb056200be11e815b008a008400ccfdb007d001600580091a4600bc002835d0676006402e81f3176e011cad840198012348c017800b000a01a404a95cf003212541928c4b01ea053200cc0091a4600bc005800500d20254ae7833b06ba47e40a6910304f603d40e88c4b110e492a002c0091a4601a404a800b02da08f402180e303761cec19287a7000a3a6a005c00900160064017c09d015a025405e819f003d0066004800b00d20254ae780bd1d46127c07d93a10e921cf4071835d227e0d148cd400b9a3a534469140098012022ca68805a801300bc11e8043001200641a34009800e002c040814706fa0844210807d001206e41e6910280131084004402f805e0ac402d402f80b6018c03f83d700f60dc4191808e800f05540b48033000e08f40218162800f0dcc017803900c601cc02083cf000e01841bc8f3d0121010603b802f0072018c1d883730082140c17994d102460c0406e816a807300bc0208077016a050c1de80650da60c0408988bb0c3618543a8803905e60b3406c403980ee02d40328f490d3222ec3058039005e0244030854106f100ce017804100ee02d402e818900c601e40328033022622ec01c8f490bb61d44305869924fe3ca418d809100c20d7c2a081b3296a57348c2407980ee02d411e9451038500ce017807f00ee02d4020802f00ba06240318065204e0c9403c8089024a0e2c01981ae80f301dc02081130ea21d1401c802f29a22254030849300f1022603b804102261d4405a88bb0c2a186c01780af01b20222032c373005e01041e782b129a2028a017c15500ca00bc0b4406580ee02d411e8043037e070a017c09306ba0dcc0208077019e0c6c01780971dfe02f46a8806509263892032c077019e055406680650176371a04bc35d008201dc05a8155093e03ec0e1919b26560402017c09306ba010403b80cf016a0cec158802f038645ac24a8067064a335c73a81611bb1024e0208077019e024c0aa83c506e63b8405580bd1a760c7424981a3019a02ec6d9402f86ba05540174093808201dc04b819d00e618fc09380ef0e720afc0604073808201dc05a8503029e54ec15f87bf0eb20322020c04106e60f12025c16d047a06140624041808201d403b81550082024c05a807301323d2434c88bb0c1615041bb4041821a01dc05a8503019e2dfc5de810702ae1d443aa927f10322c5402082690096034c2158237276201a42f2876f0512034436e87d71751034e03b80cf16fe2ef458a804101a6182c8778b6e81a701dc05a81330399012e03b80cf016a140c0838157162a2dfc0208269060a1d445de810d0386127c11e8ba906fa108406982f703c64d0c0cd88010f321e34a0281a90652012c03e40d38856089403480d31729010603b80b502aa0334032812d0081041e03b80cf016a140c0aa8107019a2d140e1806702620542083c077019e2dfc5b78107177a02d4094842b0266182c58a83b3063614d4436412982aa0bdc1328b15076643bc99581292b1a268caeb89b8839b10ac2498b5a821b0c940aa8495021a24cc03b80b503870c748bc410d864a043424a831d237506fea288162805f0a9401792a301c1058e18e910282b705b406240db82b6027491e407780ee0d041e2807716120dcc5cf80db16c63cf459c412f84c6090203bc3c500ee04bc03b83c50552074c7308f3d197904be1b98ef680ef0f1403b807f06da13e41b9812e80ef058c1e28077017a03c469782b103760c9411783731a8d01de1e28163037e073417788950e861d3441a95251cc20c0c1b9831b1dee01dc16381c2839b53446a241bf86de34f405e8ee682c706fc0e681d502c6075c0978ef701e23b3a0b1c1630552074c77b416383b2018c1a48163025d076607881d31d9d)))) (q (q (ReplayFast.packedGroup 5 0xcfc01640198016001409093a906720e7c1ce924a801f002c0078389072e0e64925400f800e003c002828f093e002c00183730c12006424080b9073219dc347831b016e15b402780088033001c0018005051e127c0059491009200d497d92f928b20044198877f039649f4052839708a60562007c00b000600ac30494a5114221ec08a800f020200941539418801f0c6c001400b800a000c0058211001e00561b9800c801f4d7c11e8003296e1c1c15c81f502b601fa006c055000e065c609400b800e08f4002828f001204fc0ad819901ce52941508c0729a22b9a004c007000a01bca688086800b059c001c03f002a000c0028019001606dc1928495001a007418e800f043e007401f801500161c9413b80051606005401f831501ca000c00c801d001606dc1928495063a0014006800f02ea1c9408b86d5028e00c40e394f3002e56c41dc816303fa0022007c31d0e4a045c0888315028e008c072839f0732006c00f83a104fe00840d881cf03a2003c1fa809a80470c7439281b7028e0df409e80db018a084c24b833f28b21ca416881730d224e7a00ec00d007e000c00a800b036e0c9424a80190daa051c002801d00463fb41ce8aa9296a036c16880cb02e6021405993a68047005418e815d01c1007600a803f0006002c0db813d0576007400a803f0006002c0db813d1fda0c7400d401d802a00fc001800b036e04f40068325092a001400e805d063a057406d802904261bbc35485a5074243bc0bf817c80431a8c9c2401f86fa030c07f869108460eb200ec015007e000c00581b7027a0aea00dc21303de00c4036400d807e000c00a800b036e006400e800d027a0cec1ae8213276200da006c005002a0064005803f000606dc00e842b06760c543928111022e006c03a8b0316fa2d240f0827f001a0ad437780a916ea0514599401b86ba56c200cc015007e010c11e8af502c500560038014801304d40044003800e000c00ac00515d500360e49453034a06f406f920c80070014001800d16ee00142158b7d0ede20c440c85e500d2191c00d800516fa10ac5ae8b490ede20bc3e588290f9e00642548325002a04acab884fb16e90066002842b00d22df42f2876f1062206400c86468037182c34c8fdb00330fc45bf400d800a01d2001c00516ee127c03a800300160c34006804b007d00365a4827f05f22ddc5be8689077a07c40a3835d007e064c3e3836b02e6490408494df2429000e002807516ee2dcc5be849f0bc61a2480188310f662c0c00680190a2611145b180030046043a00ccb7716fa1a2403a8b730bc6468405f919e801b01d45b98b03020a152c0c780028017) (q (ReplayFast.packedGroup 4 0x77419280d512ca1832010c00d03ba0e1a00fc27f004e1c1a00cc003000a362400c81af28b2007c07f800b003206bca2c800f064a000c228853706764fc4a5a831b01a9007e00a94bf0e0d007639080148037001c002828f093e003c0d5818b234100660038005051e2b8ca688bd0801f006400d8d89035e040400c801b035e003c00e800325ca15d4a0c83731281006e003801d001600640078675000a000c00f868d002e004407e8281024a029c0e5809d0035005e210837d00d6097c0f08021002e08b40a5402186c21ab408f83ba803f001c00792e50aea000c00e80052892238c1b985c9283214cca52809f051e127c004934f0302013a00ec0190016000c0078609035e03e433a8421275a0eb41b986b10606215411c809f04ea1a4c3f68187056607144c8807e8033003c001801906e6147200cc00700160064001800f070a0c0c33a800504fe1a3417d8707024251649d480110292109419c8125039603dc0d880530037028401d84d88033000c00783850cea182400c82fb0e0d0066001800f0c120bd41c28675000a0aac9d490b6801f00140018373001e0034181801900360484a2c93a902920a1415a81ad054e5064304401b8032000c0028373001e0034450860880330c74001800506e6003c00680191142002c18182b70cf2) (ReplayFast.packedGroup 3 0x2e004831d0d260382004c00900160054008800f02024d3c076829d030e0e649d34009800e002c0028011051e00640358003001e006c00482f500be556415083c105b20a0c97d818d08a62efc0e0851702a601a40339391048e2f5200ac007000a0044147849f0006003c00a801d035646840038003000a003c00a801d0022060a00ac003000a0064008800f2752041417a801f00290046007800b0022114429b839f274d0046005801900d6003c0028011275203a497c8387050e0cfc1c9801707110046005837d003201ac12f8003001e001418e831706e60c6c18c8021003e03fc0618011050a0cec05382b70566))) (q (ReplayFast.packedGroup 2 0x251c607400b863a001400492f901c1000600580fd06aa000c18b831b05ea002413f8011001e12541928421002a004c08d813b0d8a1b3436586d70db200047a78f3f1e96023419e4015823a0d8c1dd400f80060c5c18d831d00160014004817529a6003a008c31d001208f40219102801f00240ba933902f1) (q (ReplayFast.packedGroup 1 0xc6c2628119026e0014081813901ad00160b394d48003001c0028001051e473424f800f001500060038003000a0dcc000800d01062ba460b81bb01e2) (ReplayFast.packedGroup 0 0xc7400080090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36282 : (runProg 6 (evenMask 217) (s36282,get4 s36282 0) p36282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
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
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h40 h60 h64 h66 h72 h76 h78 h80 h103 h108 h124 h126 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,Z6392,(R u1 Z3 1)⟩,⟨Z1122,(R (R (R Z4766 u72 72) u78 78) u126 126),(R Z7664 u40 40),Z1122⟩,⟨(R Z2001 u40 40),(R Z5241 u26 26),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2782 u126 126),(R Z5613 u26 26),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4047 u72 72),(R Z6606 u40 40),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z4838 u27 27) u32 32) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2239 u108 108),(R (R (R Z5350 u20 20) u26 26) u126 126),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2942,(R Z5713 u32 32),Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R Z4276 u20 20),Z6850,(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨(R u29 Z1569 29),(R (R (R Z5076 u20 20) u27 27) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2396 45),(R (R Z5441 u26 26) u126 126),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 (R (R Z3316 u124 124) u126 126) 128),(R Z5855 u126 126),(R u128 (R (R Z3316 u124 124) u126 126) 128),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4531 u32 32),(R Z7149 u40 40),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R (R Z5149 u78 78) u103 103),Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R Z5523 u27 27),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3546,Z6096,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,Z6440,(R u1 Z39 1)⟩,⟨Z1148,(R (R Z4784 u20 20) u72 72),(R Z7748 u108 108),Z1148⟩,⟨(R u109 Z2110 109),(R Z5261 u32 32),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2807,(R Z5634 u26 26),Z2807,Z2807⟩⟩,⟨⟨Z270,(R (R Z4144 u27 27) u78 78),(R Z6644 u108 108),Z270⟩,⟨(R Z1357 u92 92),(R (R Z4855 u32 32) u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u60 Z2259 60),(R (R Z5369 u20 20) u32 32),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3037,(R Z5734 u32 32),Z3037,Z3037⟩⟩,⟨⟨(R Z560 u76 76),(R Z4338 u103 103),Z6905,(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5094 u78 78) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u128 Z2469 128),(R Z5460 u32 32),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3351,Z5974,Z3351,Z3351⟩⟩,⟨⟨(R Z959 u20 20),Z4587,(R Z7275 u108 108),(R Z959 u20 20)⟩,⟨Z1863,(R Z5172 u78 78),Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R Z5543 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3651,Z6148,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3978 u72 72) u78 78),Z6486,(R u1 Z102 1)⟩,⟨Z1192,(R (R Z4802 u32 32) u72 72),(R (R Z7800 u40 40) u108 108),Z1192⟩,⟨Z2170,Z5294,Z2170,Z2170⟩,⟨Z2847,(R (R Z5656 u27 27) u32 32),Z2847,Z2847⟩⟩,⟨⟨Z323,(R Z4176 u78 78),Z6692,Z323⟩,⟨(R u29 Z1470 29),(R (R Z4879 u72 72) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R Z5397 u20 20),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3060 60),Z5782,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4403,(R Z7010 u40 40),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1755,(R Z5111 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R Z5483 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3434,Z6010,Z3434,Z3434⟩⟩,⟨⟨Z1018,Z4660,(R Z7378 u108 108),Z1018⟩,⟨Z1931,(R Z5194 u20 20),Z1931,Z1931⟩,⟨(R Z2676 u124 124),Z5566,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3697,Z6244,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4012 u72 72),(R Z6570 u40 40),(R u12 Z150 12)⟩,⟨(R (R Z1226 u20 20) u32 32),(R Z4820 u72 72),Z7834,(R (R Z1226 u20 20) u32 32)⟩,⟨Z2205,(R Z5323 u20 20),Z2205,Z2205⟩,⟨(R u128 Z2881 128),(R (R (R Z5685 u27 27) u103 103) u126 126),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4219,Z6770,(R (R Z378 u16 16) u40 40)⟩,⟨(R u93 Z1493 93),(R (R Z4903 u72 72) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z5422,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3182 u64 64),(R Z5816 u126 126),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4470 u27 27) u32 32),Z7064,(R u80 Z758 80)⟩,⟨Z1799,(R (R Z5129 u27 27) u78 78),Z1799,Z1799⟩,⟨(R u49 Z2531 49),(R Z5504 u126 126),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3495,Z6056,Z3495,Z3495⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4731 u126 126),(R (R Z7605 u40 40) u108 108),(R u29 Z1044 29)⟩,⟨Z1967,Z5215,Z1967,Z1967⟩,⟨Z2743,(R (R Z5593 u26 26) u27 27),Z2743,Z2743⟩,⟨Z3741,Z6284,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,Z6414,(R u65 Z24 65)⟩,⟨Z1128,(R Z4770 u72 72),(R Z7669 u108 108),Z1128⟩,⟨Z2070,(R Z5246 u26 26),Z2070,Z2070⟩,⟨(R Z2786 u126 126),(R Z5620 u26 26),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z244,(R Z4124 u78 78),(R Z6614 u40 40),Z244⟩,⟨(R u93 Z1299 93),(R (R Z4842 u27 27) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2245 60),(R (R (R Z5355 u20 20) u27 27) u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z2958 60),(R Z5718 u32 32),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4296 u20 20),(R Z6859 u40 40),(R u12 Z513 12)⟩,⟨(R u93 Z1583 93),(R (R (R Z5080 u20 20) u78 78) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2411 109),(R Z5445 u27 27),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3320,(R Z5864 u126 126),Z3320,Z3320⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R Z4546 u32 32) u126 126),(R Z7154 u108 108),(R (R Z907 u20 20) u26 26)⟩,⟨(R Z1840 u40 40),(R (R Z5157 u78 78) u103 103),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2589 49),(R Z5527 u27 27),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3595,Z6118,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,Z6458,(R u1 Z43 1)⟩,⟨Z1167,(R (R (R Z4788 u20 20) u32 32) u72 72),(R (R Z7769 u40 40) u108 108),Z1167⟩,⟨(R u109 Z2122 109),Z5270,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2822,(R Z5639 u26 26),Z2822,Z2822⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R Z4152 u78 78),Z6656,(R (R Z296 u66 66) u72 72)⟩,⟨Z1401,(R Z4862 u72 72),Z1401,Z1401⟩,⟨(R u45 Z2297 45),(R Z5375 u20 20),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,(R (R Z5741 u32 32) u126 126),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z567 12),Z4356,Z6920,(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5098 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5467,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3359,Z5982,Z3359,Z3359⟩⟩,⟨⟨Z969,Z4596,Z7323,Z969⟩,⟨(R Z1868 u108 108),(R Z5177 u78 78),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u60 Z2639 60),Z5550,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3656,Z6160,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3986 u20 20) u72 72),(R Z6538 u40 40),(R u65 Z116 65)⟩,⟨Z1197,(R Z4807 u72 72),(R Z7805 u40 40),Z1197⟩,⟨Z2182,Z5303,Z2182,Z2182⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z5662 u27 27) u32 32),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4186 u78 78),Z6704,(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1475 29),(R Z4885 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2323 109),(R Z5403 u20 20),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R Z5790 u103 103),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4416 u126 126),(R Z7016 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1762 u66 66),(R (R (R Z5116 u26 26) u32 32) u78 78),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u113 Z2518 113),Z5488,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3455,Z6018,Z3455,Z3455⟩⟩,⟨⟨Z1025,Z4691,Z7503,Z1025⟩,⟨(R Z1946 u40 40),(R Z5199 u20 20),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2680 u124 124),Z5572,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3708,Z6255,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4019 u72 72) u103 103),Z6578,(R Z164 u20 20)⟩,⟨Z1232,(R Z4825 u72 72),Z1232,Z1232⟩,⟨Z2212,(R Z5330 u20 20),Z2212,Z2212⟩,⟨Z2885,(R (R Z5696 u27 27) u126 126),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z434 65),(R Z4224 u103 103),(R Z6798 u40 40),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),(R (R Z5061 u27 27) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z5426,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3234 u64 64),(R Z5822 u103 103),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z4496 u27 27),Z7108,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1813 u103 103),(R (R Z5133 u27 27) u78 78),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2551 113),(R (R Z5510 u26 26) u32 32),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3501,(R Z6070 u40 40),Z3501,Z3501⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4753 u72 72) u78 78),(R Z7610 u40 40),(R u93 Z1082 93)⟩,⟨Z1971,(R Z5220 u126 126),Z1971,Z1971⟩,⟨Z2752,(R (R Z5599 u26 26) u32 32),Z2752,Z2752⟩,⟨Z3760,Z6354,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3821,(R Z6422 u108 108),(R u65 Z28 65)⟩,⟨Z1139,(R Z4774 u72 72),(R Z7734 u108 108),Z1139⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5251 u27 27),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2796,(R (R Z5625 u26 26) u103 103),Z2796,Z2796⟩⟩,⟨⟨Z256,(R Z4132 u78 78),(R Z6622 u40 40),Z256⟩,⟨Z1343,(R (R (R Z4847 u27 27) u72 72) u126 126),Z1343,Z1343⟩,⟨(R u60 Z2250 60),(R (R (R Z5361 u20 20) u27 27) u126 126),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z5723 u32 32) u126 126),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z550,Z4314,(R Z6864 u108 108),Z550⟩,⟨(R u93 Z1593 93),(R (R Z5084 u20 20) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2424 109),(R Z5449 u27 27),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3328,Z5879,Z3328,Z3328⟩⟩,⟨⟨Z924,Z4556,Z7212,Z924⟩,⟨Z1847,(R Z5161 u78 78),Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R Z5532 u32 32),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3633,Z6132,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3877,(R Z6466 u108 108),Z88⟩,⟨Z1173,(R (R Z4793 u20 20) u72 72),(R Z7773 u40 40),Z1173⟩,⟨Z2145,Z5276,Z2145,Z2145⟩,⟨Z2835,(R (R Z5645 u26 26) u126 126),Z2835,Z2835⟩⟩,⟨⟨Z307,(R Z4163 u78 78),Z6664,Z307⟩,⟨Z1406,(R (R Z4868 u72 72) u103 103),Z1406,Z1406⟩,⟨(R u45 Z2303 45),(R Z5383 u20 20),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3047 u124 124),(R (R Z5752 u32 32) u126 126),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4369 u26 26),Z6966,(R u12 Z574 12)⟩,⟨Z1723,(R (R Z5103 u27 27) u78 78),Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z5474,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3375,Z5994,Z3375,Z3375⟩⟩,⟨⟨Z979,(R Z4623 u103 103),(R Z7336 u108 108),Z979⟩,⟨(R u45 Z1873 45),(R Z5182 u78 78),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2660,(R Z5557 u126 126),Z2660,Z2660⟩,⟨Z3672,Z6200,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3994 u72 72),Z6546,(R u65 Z126 65)⟩,⟨Z1201,(R Z4812 u72 72),(R Z7813 u40 40),Z1201⟩,⟨(R Z2186 u108 108),(R Z5313 u20 20),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2869,(R Z5671 u27 27),Z2869,Z2869⟩⟩,⟨⟨(R Z352 u103 103),Z4195,(R Z6741 u108 108),(R Z352 u103 103)⟩,⟨(R u93 Z1485 93),(R Z4890 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),(R (R Z5410 u20 20) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z5800 u126 126),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4441 u26 26),Z7025,(R Z694 u16 16)⟩,⟨Z1772,(R (R Z5120 u26 26) u78 78),Z1772,Z1772⟩,⟨(R u49 Z2523 49),Z5493,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3462,Z6030,Z3462,Z3462⟩⟩,⟨⟨Z1034,(R Z4704 u126 126),(R Z7540 u40 40),Z1034⟩,⟨Z1956,(R (R Z5206 u20 20) u126 126),Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z5577,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3718,(R Z6264 u40 40),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R Z4027 u72 72),Z6586,(R (R Z190 u66 66) u72 72)⟩,⟨Z1240,(R (R Z4829 u26 26) u72 72),Z1240,Z1240⟩,⟨Z2230,(R Z5336 u20 20),Z2230,Z2230⟩,⟨(R u49 Z2907 49),(R Z5701 u27 27),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4246 u126 126),(R Z6822 u108 108),(R u65 Z447 65)⟩,⟨(R u29 Z1509 29),(R Z5066 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,(R (R Z5431 u26 26) u27 27),Z2382,Z2382⟩,⟨Z3263,(R (R Z5830 u103 103) u126 126),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4512 u27 27),Z7114,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨Z1818,(R (R Z5138 u32 32) u78 78),Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R Z5514 u26 26),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3528,Z6078,Z3528,Z3528⟩⟩,⟨⟨Z1095,(R (R (R Z4757 u32 32) u72 72) u78 78),(R Z7644 u40 40),Z1095⟩,⟨Z1975,Z5225,Z1975,Z1975⟩,⟨Z2763,(R (R Z5603 u26 26) u32 32),Z2763,Z2763⟩,⟨Z3764,Z6366,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,Z6430,(R u65 Z32 65)⟩,⟨Z1144,(R Z4778 u72 72),(R Z7743 u40 40),Z1144⟩,⟨(R u45 Z2084 45),(R Z5257 u27 27),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2803,(R (R (R Z5630 u26 26) u103 103) u126 126),Z2803,Z2803⟩⟩,⟨⟨Z263,(R (R Z4138 u26 26) u78 78),(R Z6634 u108 108),Z263⟩,⟨Z1353,(R (R (R Z4851 u32 32) u72 72) u103 103),Z1353,Z1353⟩,⟨(R u60 Z2254 60),(R (R (R Z5365 u20 20) u32 32) u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2999,(R (R Z5728 u32 32) u103 103),Z2999,Z2999⟩⟩,⟨⟨Z556,Z4332,(R Z6893 u40 40),Z556⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5089 u26 26) u78 78),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5455 u32 32),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3335,Z5958,Z3335,Z3335⟩⟩,⟨⟨(R Z934 u66 66),Z4572,Z7254,(R Z934 u66 66)⟩,⟨Z1854,(R (R Z5167 u78 78) u103 103),Z1854,Z1854⟩,⟨(R u113 Z2613 113),(R Z5536 u32 32),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3642,(R Z6140 u40 40),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,Z6474,(R u1 Z92 1)⟩,⟨Z1186,(R (R Z4798 u20 20) u72 72),Z7789,Z1186⟩,⟨Z2157,(R Z5286 u103 103),Z2157,Z2157⟩,⟨(R Z2839 u103 103),(R (R Z5652 u26 26) u126 126),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z315,(R Z4171 u78 78),Z6676,Z315⟩,⟨(R Z1410 u92 92),(R Z4875 u72 72),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z5390 u20 20) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,(R Z5772 u126 126),Z3051,Z3051⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4388,Z6977,(R u28 (R u12 Z581 12) 28)⟩,⟨Z1737,(R (R Z5107 u78 78) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2510 113),(R Z5479 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3393,(R Z6002 u108 108),Z3393,Z3393⟩⟩,⟨⟨Z985,(R (R Z4644 u103 103) u126 126),(R Z7362 u40 40),Z985⟩,⟨(R u109 Z1917 109),(R (R Z5188 u78 78) u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2667,(R Z5561 u103 103),Z2667,Z2667⟩,⟨Z3680,Z6216,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4006 u32 32) u72 72),Z6554,(R u65 Z130 65)⟩,⟨Z1217,(R Z4816 u72 72),(R Z7821 u108 108),Z1217⟩,⟨Z2197,(R Z5317 u20 20),Z2197,Z2197⟩,⟨(R u128 Z2877 128),(R Z5679 u27 27),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z365,(R Z4203 u26 26),(R Z6757 u108 108),Z365⟩,⟨(R u93 Z1489 93),(R (R Z4896 u72 72) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R Z5418 u26 26),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z5806,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4452 u26 26),Z7055,(R Z747 u16 16)⟩,⟨Z1783,(R (R (R Z5125 u26 26) u78 78) u126 126),Z1783,Z1783⟩,⟨(R u49 Z2527 49),Z5498,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3467,Z6048,Z3467,Z3467⟩⟩,⟨⟨(R Z1039 u92 92),(R Z4714 u126 126),(R Z7570 u40 40),(R Z1039 u92 92)⟩,⟨Z1963,(R Z5210 u27 27),Z1963,Z1963⟩,⟨Z2731,(R Z5586 u126 126),Z2731,Z2731⟩,⟨Z3733,Z6272,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4036 u72 72),(R (R Z6601 u40 40) u108 108),(R u1 Z195 1)⟩,⟨(R Z1252 u72 72),(R (R Z4833 u26 26) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2235,(R (R (R Z5341 u20 20) u26 26) u32 32),Z2235,Z2235⟩,⟨(R u113 Z2928 113),(R (R Z5709 u32 32) u103 103),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4257 u20 20),Z6842,(R u12 Z470 12)⟩,⟨(R u93 Z1531 93),(R (R Z5071 u78 78) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),(R Z5436 u26 26),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3310 128),(R Z5845 u126 126),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4521 u32 32) u103 103),(R (R Z7145 u40 40) u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1826,(R (R Z5142 u32 32) u78 78),Z1826,Z1826⟩,⟨Z2574,(R (R Z5519 u26 26) u126 126),Z2574,Z2574⟩,⟨Z3540,Z6086,Z3540,Z3540⟩⟩,⟨⟨Z1114,(R (R Z4761 u72 72) u78 78),(R (R Z7660 u40 40) u108 108),Z1114⟩,⟨Z1995,(R (R Z5235 u26 26) u27 27),Z1995,Z1995⟩,⟨Z2773,(R (R Z5609 u26 26) u103 103),Z2773,Z2773⟩,⟨Z3771,Z6378,Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,Z6402,(R u1 Z8 1)⟩,⟨Z1124,(R (R Z4767 u72 72) u78 78),(R Z7665 u40 40),Z1124⟩,⟨(R Z2002 u40 40),(R Z5242 u26 26),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2783,(R (R Z5615 u26 26) u126 126),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z232 65),(R Z4048 u72 72),(R Z6608 u40 40),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),(R (R Z4839 u27 27) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2240 u108 108),(R (R (R Z5352 u20 20) u27 27) u32 32),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2946,(R (R Z5715 u32 32) u126 126),Z2946,Z2946⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R Z4277 u20 20),(R (R Z6856 u40 40) u108 108),(R (R Z509 u66 66) u76 76)⟩,⟨(R u93 Z1580 93),(R (R (R Z5077 u20 20) u32 32) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2397 45),(R Z5442 u26 26),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3317,(R Z5858 u126 126),Z3317,Z3317⟩⟩,⟨⟨Z883,(R Z4534 u32 32),(R Z7150 u40 40),Z883⟩,⟨Z1834,(R Z5152 u78 78),Z1834,Z1834⟩,⟨(R u49 Z2586 49),(R (R Z5524 u27 27) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3547,Z6106,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,Z6442,(R u1 Z40 1)⟩,⟨Z1154,(R (R Z4785 u20 20) u72 72),(R Z7749 u108 108),Z1154⟩,⟨(R u109 Z2115 109),(R Z5264 u32 32),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2810,(R (R Z5636 u26 26) u126 126),Z2810,Z2810⟩⟩,⟨⟨Z283,(R (R Z4146 u32 32) u78 78),(R Z6646 u108 108),Z283⟩,⟨Z1358,(R (R (R Z4857 u32 32) u72 72) u126 126),Z1358,Z1358⟩,⟨(R u12 Z2260 12),(R (R (R Z5371 u20 20) u32 32) u126 126),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3038,(R (R Z5736 u32 32) u126 126),Z3038,Z3038⟩⟩,⟨⟨(R Z561 u76 76),(R Z4340 u103 103),(R Z6909 u40 40),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5095 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2470 80),(R (R Z5462 u32 32) u126 126),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3352,Z5976,Z3352,Z3352⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),Z4588,Z7278,(R (R Z960 u20 20) u27 27)⟩,⟨(R Z1865 u108 108),(R Z5173 u78 78),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2626,Z5544,Z2626,Z2626⟩,⟨Z3652,Z6150,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3980 u72 72) u78 78),Z6488,(R u1 Z103 1)⟩,⟨Z1193,(R Z4804 u72 72),(R (R Z7801 u40 40) u108 108),Z1193⟩,⟨Z2171,(R Z5296 u126 126),Z2171,Z2171⟩,⟨Z2853,(R (R Z5657 u27 27) u32 32),Z2853,Z2853⟩⟩,⟨⟨Z340,(R (R Z4182 u78 78) u126 126),Z6694,Z340⟩,⟨(R u29 Z1471 29),(R (R (R Z4881 u72 72) u103 103) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),(R Z5398 u20 20),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 (R u28 Z3061 28) 60),(R Z5784 u126 126),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4404,(R Z7011 u40 40),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1759,(R (R Z5113 u78 78) u126 126),Z1759,Z1759⟩,⟨(R u113 Z2515 113),(R Z5484 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3451,Z6012,Z3451,Z3451⟩⟩,⟨⟨Z1019,(R Z4667 u126 126),Z7383,Z1019⟩,⟨Z1934,(R (R Z5196 u20 20) u27 27),Z1934,Z1934⟩,⟨Z2677,Z5567,Z2677,Z2677⟩,⟨Z3703,Z6246,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4016 u72 72),(R Z6572 u40 40),(R u12 Z152 12)⟩,⟨Z1228,(R Z4821 u72 72),Z7835,Z1228⟩,⟨Z2209,(R (R Z5325 u20 20) u126 126),Z2209,Z2209⟩,⟨Z2882,(R Z5688 u27 27),Z2882,Z2882⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4220,(R Z6771 u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u93 Z1494 93),(R (R Z5057 u20 20) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),(R Z5423 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,(R Z5817 u103 103),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4471 u27 27) u32 32),Z7083,(R u80 Z759 80)⟩,⟨Z1800,(R (R (R Z5130 u27 27) u78 78) u103 103),Z1800,Z1800⟩,⟨(R u49 Z2532 49),Z5505,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3496,Z6062,Z3496,Z3496⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4732 u126 126),(R Z7607 u40 40),(R u93 Z1070 93)⟩,⟨Z1968,Z5216,Z1968,Z1968⟩,⟨Z2748,(R (R Z5594 u26 26) u27 27),Z2748,Z2748⟩,⟨Z3756,Z6288,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,Z6416,(R u65 Z25 65)⟩,⟨Z1133,(R (R Z4771 u26 26) u72 72),(R Z7671 u108 108),Z1133⟩,⟨Z2073,(R (R Z5247 u27 27) u32 32),Z2073,Z2073⟩,⟨Z2787,(R Z5621 u26 26),Z2787,Z2787⟩⟩,⟨⟨Z247,(R (R Z4126 u20 20) u78 78),(R Z6616 u40 40),Z247⟩,⟨Z1304,(R (R Z4843 u27 27) u72 72),Z1304,Z1304⟩,⟨(R u12 Z2246 12),(R (R Z5356 u20 20) u27 27),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2982,(R Z5719 u32 32),Z2982,Z2982⟩⟩,⟨⟨(R u12 Z516 12),(R Z4300 u20 20),(R Z6860 u40 40),(R u12 Z516 12)⟩,⟨(R u93 Z1590 93),(R (R Z5081 u20 20) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),(R (R Z5446 u27 27) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3321,Z5865,Z3321,Z3321⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4547 u32 32) u126 126),Z7176,(R Z908 u26 26)⟩,⟨(R Z1843 u40 40),(R Z5158 u78 78),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2590 49),(R Z5528 u27 27),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3613,Z6120,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,Z6460,(R u1 Z44 1)⟩,⟨Z1169,(R (R Z4789 u20 20) u72 72),(R Z7770 u40 40),Z1169⟩,⟨(R u109 Z2128 109),Z5271,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2828,(R (R Z5641 u26 26) u126 126),Z2828,Z2828⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R Z4156 u78 78),Z6658,(R (R Z298 u66 66) u78 78)⟩,⟨Z1402,(R Z4863 u72 72),Z1402,Z1402⟩,⟨(R u45 Z2298 45),(R Z5378 u20 20),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3044,(R Z5742 u32 32),Z3044,Z3044⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z4362 u126 126),(R Z6924 u40 40),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5100 u78 78) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5471 u126 126),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3370,Z5984,Z3370,Z3370⟩⟩,⟨⟨Z970,(R Z4615 u126 126),(R Z7324 u40 40),Z970⟩,⟨(R Z1869 u108 108),(R Z5178 u78 78),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u60 Z2642 60),(R Z5551 u103 103),(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3661,Z6172,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3988 u20 20) u72 72),(R Z6540 u40 40),(R u65 Z117 65)⟩,⟨Z1198,(R Z4808 u72 72),(R Z7806 u40 40),Z1198⟩,⟨(R Z2183 u108 108),(R Z5305 u126 126),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z5664 u27 27) u103 103),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4187 u78 78),(R Z6723 u40 40),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1476 29),(R (R Z4887 u72 72) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2324 109),(R (R Z5406 u20 20) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 (R u28 Z3068 28) 60),(R Z5792 u103 103),(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4420,(R Z7017 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1763 u66 66),(R (R Z5117 u26 26) u78 78),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u113 Z2519 113),Z5489,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3456,Z6020,Z3456,Z3456⟩⟩,⟨⟨Z1027,Z4694,(R Z7505 u108 108),Z1027⟩,⟨(R Z1948 u40 40),(R (R Z5200 u20 20) u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2682 49),Z5573,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3710,Z6258,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z177,(R (R Z4020 u72 72) u103 103),Z6580,Z177⟩,⟨Z1234,(R (R (R Z4826 u26 26) u27 27) u72 72),Z1234,Z1234⟩,⟨Z2213,(R (R Z5332 u20 20) u103 103),Z2213,Z2213⟩,⟨(R u128 Z2886 128),(R Z5697 u27 27),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4227,Z6809,(R u65 Z440 65)⟩,⟨(R u93 Z1498 93),(R (R Z5062 u32 32) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),Z5427,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),(R Z5824 u103 103),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R Z4507 u27 27) u126 126),(R Z7110 u40 40),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1814 u103 103),(R (R Z5134 u27 27) u78 78),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2552 113),(R Z5511 u26 26),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3505,(R Z6072 u40 40),Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4754 u72 72) u78 78),(R Z7613 u108 108),(R u93 Z1083 93)⟩,⟨Z1972,(R Z5222 u26 26),Z1972,Z1972⟩,⟨Z2754,(R (R (R Z5600 u26 26) u32 32) u103 103),Z2754,Z2754⟩,⟨Z3761,Z6356,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R Z6424 u108 108),(R u65 Z29 65)⟩,⟨Z1140,(R Z4775 u72 72),Z7735,Z1140⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5252 u27 27),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2797,(R (R Z5626 u26 26) u103 103),Z2797,Z2797⟩⟩,⟨⟨Z258,(R Z4134 u78 78),(R Z6624 u40 40),Z258⟩,⟨Z1350,(R (R Z4848 u27 27) u72 72),Z1350,Z1350⟩,⟨(R u12 Z2251 12),(R (R Z5362 u20 20) u27 27),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z5724 u32 32),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z551,Z4316,Z6869,Z551⟩,⟨(R u93 Z1594 93),(R (R (R Z5086 u20 20) u78 78) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,(R Z5450 u27 27),Z2435,Z2435⟩,⟨Z3331,Z5935,Z3331,Z3331⟩⟩,⟨⟨Z927,(R Z4559 u103 103),(R Z7230 u40 40),Z927⟩,⟨Z1848,(R (R Z5163 u78 78) u126 126),Z1848,Z1848⟩,⟨(R u113 Z2604 113),(R Z5533 u32 32),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3635,Z6134,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R Z6468 u108 108),(R u1 Z89 1)⟩,⟨Z1174,(R (R Z4794 u20 20) u72 72),(R Z7774 u40 40),Z1174⟩,⟨Z2150,Z5279,Z2150,Z2150⟩,⟨(R Z2836 u103 103),(R Z5646 u26 26),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z308,(R Z4164 u78 78),Z6666,Z308⟩,⟨(R Z1407 u92 92),(R Z4871 u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2312 45),(R Z5385 u20 20),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3048 u124 124),(R Z5764 u103 103),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z4376 u27 27),Z6973,(R u28 (R u12 Z575 12) 28)⟩,⟨Z1733,(R (R Z5104 u32 32) u78 78),Z1733,Z1733⟩,⟨(R u113 Z2507 113),Z5475,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3382,Z5996,Z3382,Z3382⟩⟩,⟨⟨Z980,(R Z4624 u103 103),Z7339,Z980⟩,⟨Z1894,(R Z5183 u78 78),Z1894,Z1894⟩,⟨Z2661,Z5558,Z2661,Z2661⟩,⟨Z3675,(R Z6204 u40 40),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3996 u72 72),Z6548,(R u65 Z127 65)⟩,⟨Z1204,(R (R Z4813 u26 26) u72 72),(R Z7818 u108 108),Z1204⟩,⟨Z2187,(R (R Z5314 u20 20) u26 26),Z2187,Z2187⟩,⟨(R u128 Z2871 128),(R Z5674 u27 27),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z354,Z4196,Z6748,Z354⟩,⟨(R u93 Z1486 93),(R (R Z4892 u72 72) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R Z5411 u20 20),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),Z5801,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4442 u26 26),Z7037,(R Z695 u16 16)⟩,⟨Z1773,(R (R Z5121 u26 26) u78 78),Z1773,Z1773⟩,⟨(R u49 Z2524 49),Z5494,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,Z6034,Z3463,Z3463⟩⟩,⟨⟨(R Z1036 u92 92),Z4706,(R Z7547 u108 108),(R Z1036 u92 92)⟩,⟨Z1957,(R Z5207 u20 20),Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R Z5579 u126 126),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3719,(R Z6266 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4031 u72 72),Z6588,(R (R Z191 u66 66) u76 76)⟩,⟨Z1242,(R (R (R Z4830 u26 26) u72 72) u103 103),Z1242,Z1242⟩,⟨Z2231,(R (R Z5338 u20 20) u126 126),Z2231,Z2231⟩,⟨(R u49 Z2908 49),(R (R Z5703 u27 27) u126 126),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z455,(R Z4247 u126 126),Z6839,Z455⟩,⟨(R u29 Z1510 29),(R Z5067 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),(R Z5433 u26 26),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3298 128),(R (R Z5833 u103 103) u126 126),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4514 u32 32),(R Z7129 u40 40),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1820,(R (R Z5139 u32 32) u78 78),Z1820,Z1820⟩,⟨(R u113 Z2556 113),(R Z5515 u26 26),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3531,Z6080,Z3531,Z3531⟩⟩,⟨⟨Z1107,(R (R Z4758 u72 72) u78 78),(R Z7645 u108 108),Z1107⟩,⟨Z1976,Z5226,Z1976,Z1976⟩,⟨Z2764,(R (R Z5604 u26 26) u32 32),Z2764,Z2764⟩,⟨Z3765,Z6368,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3830,Z6432,(R (R u65 Z34 65) u66 66)⟩,⟨Z1145,(R Z4780 u72 72),(R Z7744 u40 40),Z1145⟩,⟨(R u45 Z2095 45),(R Z5258 u32 32),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2804,(R (R Z5631 u26 26) u103 103),Z2804,Z2804⟩⟩,⟨⟨Z265,(R (R Z4139 u26 26) u78 78),(R Z6636 u108 108),Z265⟩,⟨(R Z1354 u92 92),(R (R Z4852 u32 32) u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u12 Z2255 12),(R (R Z5366 u20 20) u32 32),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u60 Z3000 60),(R (R (R Z5730 u32 32) u103 103) u126 126),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z557,Z4333,(R Z6894 u108 108),Z557⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5090 u27 27) u78 78),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z5456 u32 32) u103 103),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3337,Z5960,Z3337,Z3337⟩⟩,⟨⟨Z936,Z4575,(R (R Z7265 u40 40) u108 108),Z936⟩,⟨Z1856,(R (R Z5168 u78 78) u103 103),Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R Z5538 u32 32),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3644,(R Z6142 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,Z6476,(R u1 Z99 1)⟩,⟨Z1187,(R Z4799 u72 72),(R (R Z7797 u40 40) u108 108),Z1187⟩,⟨Z2158,(R Z5291 u103 103),Z2158,Z2158⟩,⟨Z2840,(R (R Z5653 u27 27) u32 32),Z2840,Z2840⟩⟩,⟨⟨Z318,(R Z4172 u78 78),Z6680,Z318⟩,⟨(R Z1411 u92 92),(R (R Z4876 u72 72) u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z5393 u20 20) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3054 60),Z5773,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z4390 u103 103),(R Z6993 u40 40),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1749,(R Z5108 u78 78),Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z5480,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3394,(R Z6004 u108 108),Z3394,Z3394⟩⟩,⟨⟨Z986,(R Z4647 u103 103),(R (R Z7370 u40 40) u108 108),Z986⟩,⟨(R Z1920 u103 103),(R Z5189 u78 78),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2670,(R Z5562 u103 103),Z2670,Z2670⟩,⟨Z3682,Z6220,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4007 u32 32) u72 72),Z6556,Z139⟩,⟨(R (R Z1222 u20 20) u32 32),(R Z4817 u72 72),(R Z7823 u108 108),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2198,(R (R Z5319 u20 20) u103 103),Z2198,Z2198⟩,⟨Z2878,(R (R Z5680 u27 27) u103 103),Z2878,Z2878⟩⟩,⟨⟨(R Z374 u16 16),(R Z4210 u32 32),Z6759,(R Z374 u16 16)⟩,⟨(R u93 Z1490 93),(R Z4897 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),(R Z5419 u27 27),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3179 u64 64),Z5807,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4462 u26 26) u126 126),Z7056,(R Z748 u16 16)⟩,⟨Z1788,(R (R Z5126 u26 26) u78 78),Z1788,Z1788⟩,⟨(R u49 Z2528 49),Z5499,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3488,Z6050,Z3488,Z3488⟩⟩,⟨⟨(R Z1040 u92 92),(R Z4715 u126 126),(R Z7571 u108 108),(R Z1040 u92 92)⟩,⟨Z1964,(R Z5211 u32 32),Z1964,Z1964⟩,⟨Z2734,(R (R (R Z5587 u26 26) u27 27) u32 32),Z2734,Z2734⟩,⟨Z3735,Z6274,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z218,(R (R Z4042 u72 72) u126 126),(R (R Z6602 u40 40) u108 108),Z218⟩,⟨(R Z1253 u72 72),(R (R Z4834 u26 26) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2236 u108 108),(R (R Z5343 u20 20) u26 26),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2933 113),(R Z5710 u32 32),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4260 u20 20),Z6843,(R u12 Z472 12)⟩,⟨Z1553,(R (R Z5073 u20 20) u78 78),Z1553,Z1553⟩,⟨(R u45 Z2393 45),(R Z5437 u26 26),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R Z5848 u126 126),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4522 u32 32) u103 103),(R Z7146 u40 40),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,(R (R Z5144 u32 32) u78 78),Z1827,Z1827⟩,⟨Z2575,(R Z5520 u26 26),Z2575,Z2575⟩,⟨Z3542,Z6088,Z3542,Z3542⟩⟩,⟨⟨Z1116,(R (R Z4762 u72 72) u78 78),(R Z7661 u40 40),Z1116⟩,⟨Z1996,(R Z5237 u26 26),Z1996,Z1996⟩,⟨Z2776,(R Z5610 u26 26),Z2776,Z2776⟩,⟨Z3773,Z6382,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3800,Z6410,(R u1 Z11 1)⟩,⟨Z1125,(R (R Z4768 u20 20) u72 72),(R Z7667 u108 108),Z1125⟩,⟨Z2067,(R Z5243 u26 26),Z2067,Z2067⟩,⟨(R Z2784 u126 126),(R Z5616 u26 26),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4122 u78 78),(R Z6610 u40 40),(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),(R (R Z4840 u27 27) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2241,(R (R Z5353 u20 20) u27 27),Z2241,Z2241⟩,⟨(R u60 Z2947 60),(R Z5716 u32 32),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R Z4280 u20 20),(R Z6857 u40 40),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R u93 Z1581 93),(R (R Z5078 u20 20) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2398 45),(R (R Z5443 u27 27) u32 32),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3318,Z5859,Z3318,Z3318⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z4538 u32 32),(R Z7152 u108 108),(R (R Z905 u20 20) u26 26)⟩,⟨Z1838,(R Z5153 u78 78),Z1838,Z1838⟩,⟨(R u49 Z2587 49),(R Z5525 u27 27),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3589,Z6108,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,Z6444,(R u1 Z41 1)⟩,⟨Z1155,(R (R (R Z4786 u20 20) u26 26) u72 72),Z7754,Z1155⟩,⟨(R u109 Z2116 109),(R (R Z5266 u32 32) u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2817,(R Z5637 u26 26),Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R (R Z4147 u32 32) u78 78),(R Z6648 u108 108),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R Z1359 u92 92),(R (R Z4858 u32 32) u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R Z5372 u20 20) u32 32),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3041,(R Z5737 u32 32),Z3041,Z3041⟩⟩,⟨⟨(R Z562 u76 76),Z4344,(R Z6910 u108 108),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5096 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5463 u32 32),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3353,Z5978,Z3353,Z3353⟩⟩,⟨⟨Z967,(R Z4591 u103 103),(R Z7312 u40 40),Z967⟩,⟨(R Z1866 u108 108),(R Z5174 u78 78),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2628,Z5547,Z2628,Z2628⟩,⟨Z3653,Z6154,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3982 u72 72),Z6534,(R u1 Z104 1)⟩,⟨Z1195,(R (R Z4805 u72 72) u103 103),(R Z7803 u40 40),Z1195⟩,⟨Z2179,Z5299,Z2179,Z2179⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z5659 u27 27) u32 32),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z343,(R (R Z4183 u78 78) u126 126),Z6696,Z343⟩,⟨(R u29 Z1472 29),(R (R Z4882 u72 72) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R Z5399 u20 20),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 (R u28 Z3062 28) 60),Z5785,(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4408,(R Z7012 u40 40),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1760 u66 66),(R Z5114 u78 78),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u113 Z2516 113),(R (R Z5486 u103 103) u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3452,Z6014,Z3452,Z3452⟩⟩,⟨⟨Z1021,(R Z4668 u126 126),Z7390,Z1021⟩,⟨Z1943,(R (R Z5197 u20 20) u32 32),Z1943,Z1943⟩,⟨(R Z2678 u124 124),(R Z5570 u126 126),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3706,Z6248,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4017 u72 72) u103 103),(R Z6574 u108 108),(R u12 Z156 12)⟩,⟨Z1229,(R Z4822 u72 72),Z7840,Z1229⟩,⟨Z2210,(R (R Z5328 u20 20) u27 27),Z2210,Z2210⟩,⟨(R u128 Z2883 128),(R Z5693 u27 27),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4222 u103 103),(R Z6772 u108 108),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),(R Z5058 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z5424,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3232 u64 64),(R Z5819 u103 103),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z776,(R Z4476 u27 27),(R Z7099 u40 40),Z776⟩,⟨Z1811,(R (R Z5131 u27 27) u78 78),Z1811,Z1811⟩,⟨(R u113 Z2549 113),(R Z5508 u126 126),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3498,Z6066,Z3498,Z3498⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4751 u72 72) u78 78),(R Z7608 u40 40),(R u93 Z1076 93)⟩,⟨Z1969,Z5217,Z1969,Z1969⟩,⟨Z2749,(R (R (R Z5596 u26 26) u27 27) u126 126),Z2749,Z2749⟩,⟨Z3758,Z6350,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,(R Z6418 u40 40),(R u65 Z26 65)⟩,⟨Z1134,(R (R Z4772 u27 27) u72 72),Z7676,Z1134⟩,⟨(R Z2077 u103 103),(R Z5248 u27 27),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2794,(R (R Z5623 u26 26) u126 126),Z2794,Z2794⟩⟩,⟨⟨Z249,(R (R Z4128 u20 20) u78 78),(R Z6618 u40 40),Z249⟩,⟨Z1341,(R (R Z4844 u27 27) u72 72),Z1341,Z1341⟩,⟨(R u60 Z2248 60),(R (R Z5357 u20 20) u27 27),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2992,(R Z5720 u32 32),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4306 u20 20) u126 126),(R Z6861 u40 40),(R u12 Z519 12)⟩,⟨(R u93 Z1591 93),(R (R Z5082 u20 20) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),(R Z5447 u27 27),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3325,(R Z5868 u126 126),Z3325,Z3325⟩⟩,⟨⟨Z920,(R Z4550 u32 32),(R Z7180 u40 40),Z920⟩,⟨(R Z1844 u40 40),(R Z5159 u78 78),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2591 49),(R (R Z5530 u27 27) u126 126),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3620,Z6122,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R Z6462 u40 40),(R u1 Z45 1)⟩,⟨Z1171,(R (R (R Z4791 u20 20) u72 72) u103 103),(R Z7771 u40 40),Z1171⟩,⟨Z2136,Z5273,Z2136,Z2136⟩,⟨Z2831,(R Z5642 u26 26),Z2831,Z2831⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R (R Z4159 u78 78) u103 103),Z6660,(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨Z1403,(R (R Z4866 u72 72) u126 126),Z1403,Z1403⟩,⟨(R u45 Z2299 45),(R (R Z5380 u20 20) u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3045,(R (R Z5745 u32 32) u126 126),Z3045,Z3045⟩⟩,⟨⟨(R u12 Z569 12),(R Z4364 u126 126),(R Z6952 u108 108),(R u12 Z569 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5101 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),Z5472,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3372,Z5990,Z3372,Z3372⟩⟩,⟨⟨Z971,(R Z4616 u126 126),Z7328,Z971⟩,⟨(R Z1870 u108 108),(R Z5179 u78 78),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u60 Z2645 60),Z5553,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3665,Z6184,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3990 u72 72),(R Z6542 u108 108),(R u65 Z118 65)⟩,⟨Z1199,(R Z4809 u72 72),(R Z7808 u40 40),Z1199⟩,⟨(R Z2184 u108 108),Z5306,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2867,(R Z5667 u27 27),Z2867,Z2867⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4188 u78 78),(R Z6724 u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1483 29),(R Z4888 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),(R Z5407 u20 20),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 (R u28 Z3072 28) 60),(R (R Z5794 u103 103) u126 126),(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4426 u26 26) u32 32),(R Z7019 u108 108),(R Z692 u16 16)⟩,⟨Z1765,(R (R Z5118 u26 26) u78 78),Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z5490,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3458,Z6022,Z3458,Z3458⟩⟩,⟨⟨Z1028,Z4696,(R Z7531 u40 40),Z1028⟩,⟨Z1951,(R Z5201 u20 20),Z1951,Z1951⟩,⟨(R u113 Z2708 113),(R Z5575 u126 126),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3715,Z6260,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z4023 u72 72),Z6582,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z1236,(R (R (R Z4827 u26 26) u32 32) u72 72),Z1236,Z1236⟩,⟨Z2214,(R Z5333 u20 20),Z2214,Z2214⟩,⟨Z2889,(R Z5698 u27 27),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z441 65),Z4231,(R Z6810 u40 40),(R u65 Z441 65)⟩,⟨(R u93 Z1499 93),(R Z5063 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),(R Z5429 u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3237,(R (R Z5826 u103 103) u126 126),Z3237,Z3237⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4508 u27 27) u126 126),(R Z7111 u108 108),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1815,(R (R (R Z5136 u27 27) u78 78) u126 126),Z1815,Z1815⟩,⟨(R u113 Z2553 113),(R Z5512 u26 26),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3506,(R Z6074 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1088 93),(R (R (R Z4755 u26 26) u72 72) u78 78),(R Z7614 u108 108),(R u93 Z1088 93)⟩,⟨Z1973,(R Z5223 u27 27),Z1973,Z1973⟩,⟨Z2755,(R (R Z5601 u26 26) u32 32),Z2755,Z2755⟩,⟨Z3762,Z6362,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3826,Z6426,(R u65 Z30 65)⟩,⟨Z1142,(R (R Z4776 u72 72) u103 103),(R (R Z7741 u40 40) u108 108),Z1142⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5254 u27 27),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2801,(R (R Z5627 u26 26) u103 103),Z2801,Z2801⟩⟩,⟨⟨Z261,(R Z4136 u78 78),(R Z6630 u108 108),Z261⟩,⟨Z1351,(R (R Z4849 u32 32) u72 72),Z1351,Z1351⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z5363 u20 20) u32 32),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z2997 u126 126),(R (R Z5725 u32 32) u103 103),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z554,(R Z4318 u26 26),Z6875,Z554⟩,⟨(R u93 Z1595 93),(R (R Z5087 u20 20) u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z5452 u27 27) u126 126),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3332,Z5954,Z3332,Z3332⟩⟩,⟨⟨(R Z932 u66 66),Z4564,(R Z7231 u108 108),(R Z932 u66 66)⟩,⟨Z1850,(R Z5164 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R (R Z5534 u32 32) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3639,Z6136,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,Z6470,(R u1 Z90 1)⟩,⟨Z1180,(R (R Z4795 u20 20) u72 72),(R Z7776 u108 108),Z1180⟩,⟨Z2151,Z5281,Z2151,Z2151⟩,⟨(R Z2837 u103 103),(R (R Z5648 u26 26) u126 126),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z309,(R Z4167 u78 78),Z6668,Z309⟩,⟨(R Z1408 u92 92),(R Z4872 u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z5388 u20 20) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3049 u124 124),(R (R Z5766 u103 103) u126 126),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z4378 u32 32),(R Z6974 u40 40),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1735,(R Z5105 u78 78),Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z5476,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3385,(R Z5998 u40 40),Z3385,Z3385⟩⟩,⟨⟨Z981,(R Z4627 u103 103),(R Z7354 u40 40),Z981⟩,⟨(R u109 Z1905 109),(R (R Z5185 u78 78) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2664,(R Z5559 u103 103),Z2664,Z2664⟩,⟨Z3677,(R Z6208 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3998 u26 26) u72 72),Z6550,(R u65 Z128 65)⟩,⟨Z1205,(R (R Z4814 u27 27) u72 72),(R Z7819 u108 108),Z1205⟩,⟨(R Z2188 u108 108),(R (R Z5315 u20 20) u27 27),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2872,(R Z5676 u27 27),Z2872,Z2872⟩⟩,⟨⟨Z356,Z4198,Z6752,Z356⟩,⟨(R u93 Z1487 93),(R Z4893 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),(R (R Z5413 u20 20) u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z5803,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z724,(R Z4444 u26 26),(R Z7045 u40 40),Z724⟩,⟨Z1774,(R (R Z5122 u26 26) u78 78),Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z5495,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3464,Z6038,Z3464,Z3464⟩⟩,⟨⟨(R Z1037 u92 92),Z4708,(R Z7550 u108 108),(R Z1037 u92 92)⟩,⟨Z1960,Z5208,Z1960,Z1960⟩,⟨(R u113 Z2720 113),Z5580,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3721,(R Z6268 u108 108),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R Z4032 u72 72),Z6592,(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R Z1250 u72 72),(R (R Z4831 u26 26) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2232,(R Z5339 u20 20),Z2232,Z2232⟩,⟨(R u113 Z2921 113),(R (R Z5707 u27 27) u126 126),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,Z4251,(R Z6840 u40 40),Z459⟩,⟨(R u93 Z1527 93),(R Z5068 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2384 45),(R Z5434 u26 26),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3299 128),(R Z5834 u103 103),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4515 u32 32),(R Z7137 u40 40),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,(R (R (R Z5140 u32 32) u78 78) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2557 113),(R Z5516 u26 26),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3536,Z6082,Z3536,Z3536⟩⟩,⟨⟨Z1108,(R (R Z4759 u72 72) u78 78),(R Z7652 u40 40),Z1108⟩,⟨Z1990,(R Z5227 u103 103),Z1990,Z1990⟩,⟨Z2770,(R (R (R Z5606 u26 26) u32 32) u126 126),Z2770,Z2770⟩,⟨Z3767,(R Z6374 u108 108),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3832,Z6434,(R u1 Z36 1)⟩,⟨Z1146,(R (R Z4782 u72 72) u126 126),(R Z7745 u40 40),Z1146⟩,⟨(R u45 Z2096 45),(R Z5259 u32 32),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2805,(R Z5632 u26 26),Z2805,Z2805⟩⟩,⟨⟨Z267,(R (R Z4140 u26 26) u78 78),(R Z6638 u108 108),Z267⟩,⟨(R Z1355 u92 92),(R (R Z4853 u32 32) u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u12 Z2257 12),(R (R Z5367 u20 20) u32 32),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u60 Z3005 60),(R (R Z5731 u32 32) u103 103),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z558,Z4334,Z6895,Z558⟩,⟨Z1659,(R (R Z5091 u32 32) u78 78),Z1659,Z1659⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5457 u32 32),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3339,Z5964,Z3339,Z3339⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R Z4583 u126 126),(R Z7266 u40 40),(R (R Z957 u20 20) u27 27)⟩,⟨Z1857,(R (R (R Z5170 u78 78) u103 103) u126 126),Z1857,Z1857⟩,⟨(R u113 Z2615 113),(R (R Z5540 u32 32) u126 126),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3645,(R Z6144 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,Z6478,(R u1 Z100 1)⟩,⟨Z1190,(R (R Z4800 u26 26) u72 72),(R (R Z7798 u40 40) u108 108),Z1190⟩,⟨Z2159,Z5292,Z2159,Z2159⟩,⟨Z2841,(R (R Z5654 u27 27) u32 32),Z2841,Z2841⟩⟩,⟨⟨Z320,(R Z4174 u78 78),Z6682,Z320⟩,⟨Z1412,(R (R Z4877 u72 72) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2317 109),(R (R (R Z5395 u20 20) u103 103) u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3055 60),Z5774,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4401,(R Z7001 u40 40),(R (R u12 Z587 12) u16 16)⟩,⟨Z1750,(R Z5109 u78 78),Z1750,Z1750⟩,⟨(R u113 Z2512 113),(R Z5481 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3395,Z6006,Z3395,Z3395⟩⟩,⟨⟨Z988,Z4656,(R Z7372 u40 40),Z988⟩,⟨Z1924,(R (R Z5192 u78 78) u126 126),Z1924,Z1924⟩,⟨Z2673,(R (R Z5564 u103 103) u126 126),Z2673,Z2673⟩,⟨Z3684,Z6238,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,(R Z4010 u72 72),Z6562,Z141⟩,⟨(R (R Z1223 u20 20) u32 32),(R (R Z4818 u72 72) u103 103),(R Z7825 u108 108),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2199,(R Z5320 u20 20),Z2199,Z2199⟩,⟨Z2879,(R (R Z5682 u27 27) u103 103),Z2879,Z2879⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4211 u32 32),Z6766,(R (R Z375 u16 16) u40 40)⟩,⟨(R u93 Z1491 93),(R (R Z4899 u72 72) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R Z5420 u32 32),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3180 u64 64),(R Z5812 u126 126),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4464 u26 26) u126 126),(R Z7060 u40 40),(R u80 Z755 80)⟩,⟨Z1789,(R (R (R Z5127 u27 27) u32 32) u78 78),Z1789,Z1789⟩,⟨(R u49 Z2529 49),(R Z5501 u126 126),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3489,Z6052,Z3489,Z3489⟩⟩,⟨⟨(R Z1041 u92 92),(R Z4716 u126 126),(R Z7589 u40 40),(R Z1041 u92 92)⟩,⟨Z1965,Z5212,Z1965,Z1965⟩,⟨Z2736,(R (R Z5589 u26 26) u27 27),Z2736,Z2736⟩,⟨Z3737,Z6278,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4043 u72 72) u126 126),(R (R Z6603 u40 40) u108 108),(R u65 Z221 65)⟩,⟨Z1254,(R (R (R Z4836 u26 26) u72 72) u126 126),Z1254,Z1254⟩,⟨(R Z2237 u108 108),(R (R Z5347 u20 20) u26 26),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2934 113),(R Z5711 u32 32),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z495,(R (R Z4265 u20 20) u27 27),(R Z6848 u40 40),Z495⟩,⟨(R u29 Z1567 29),(R (R Z5074 u20 20) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2394 45),(R Z5438 u26 26),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 (R (R Z3312 u124 124) u126 126) 128),Z5849,(R u128 (R (R Z3312 u124 124) u126 126) 128),(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4523 u32 32) u103 103),(R Z7147 u40 40),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,(R (R (R Z5146 u32 32) u78 78) u126 126),Z1828,Z1828⟩,⟨(R u49 Z2576 49),(R (R Z5521 u27 27) u32 32),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3543,Z6092,Z3543,Z3543⟩⟩,⟨⟨Z1117,(R (R Z4763 u72 72) u78 78),(R Z7662 u40 40),Z1117⟩,⟨(R Z1998 u40 40),(R Z5238 u26 26),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2779,(R Z5611 u26 26),Z2779,Z2779⟩,⟨Z3774,Z6384,Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3810,Z6412,(R u1 Z18 1)⟩,⟨Z1127,(R Z4769 u72 72),(R Z7668 u108 108),Z1127⟩,⟨Z2068,(R (R Z5245 u26 26) u126 126),Z2068,Z2068⟩,⟨(R Z2785 u126 126),(R Z5619 u26 26),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4123 u78 78),(R Z6612 u40 40),(R u65 Z239 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z4841 u27 27) u72 72) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2243,(R (R Z5354 u20 20) u27 27),Z2243,Z2243⟩,⟨(R u60 Z2957 60),(R (R Z5717 u32 32) u103 103),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z512,(R Z4288 u20 20),(R Z6858 u40 40),Z512⟩,⟨(R u93 Z1582 93),(R (R Z5079 u20 20) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),(R Z5444 u27 27),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3319,(R Z5862 u126 126),Z3319,Z3319⟩⟩,⟨⟨(R Z906 u20 20),(R Z4539 u32 32),(R Z7153 u108 108),(R Z906 u20 20)⟩,⟨(R Z1839 u40 40),(R Z5156 u78 78),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2588 49),(R Z5526 u27 27),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3591,Z6114,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,Z6454,(R u1 Z42 1)⟩,⟨Z1158,(R (R (R Z4787 u20 20) u27 27) u72 72),Z7761,Z1158⟩,⟨(R u109 Z2121 109),(R Z5269 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2820,(R Z5638 u26 26),Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R Z4151 u78 78),Z6654,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨Z1400,(R (R Z4860 u72 72) u103 103),Z1400,Z1400⟩,⟨(R u60 (R u12 Z2262 12) 60),(R (R Z5374 u20 20) u103 103),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3042,(R Z5739 u32 32),Z3042,Z3042⟩⟩,⟨⟨(R Z563 u76 76),Z4352,Z6912,(R Z563 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5097 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2476 80),(R Z5465 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3357,Z5980,Z3357,Z3357⟩⟩,⟨⟨Z968,(R Z4592 u103 103),Z7320,Z968⟩,⟨Z1867,(R (R Z5176 u78 78) u126 126),Z1867,Z1867⟩,⟨(R u60 Z2633 60),(R Z5549 u126 126),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3654,Z6156,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3983 u72 72),Z6536,(R u65 Z115 65)⟩,⟨Z1196,(R Z4806 u72 72),(R Z7804 u40 40),Z1196⟩,⟨Z2180,(R Z5301 u126 126),Z2180,Z2180⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R (R Z5661 u27 27) u32 32) u126 126),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4184 u78 78) u126 126),Z6702,(R Z347 u72 72)⟩,⟨(R u29 Z1474 29),(R Z4884 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R (R Z5401 u20 20) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3066 60),(R Z5788 u126 126),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4414 u126 126),(R Z7014 u40 40),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1761 u66 66),(R (R (R Z5115 u26 26) u27 27) u78 78),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2517 113),(R Z5487 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3454,Z6016,Z3454,Z3454⟩⟩,⟨⟨Z1022,(R Z4687 u126 126),(R Z7493 u40 40),Z1022⟩,⟨(R Z1945 u40 40),(R Z5198 u20 20),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2679 u124 124),Z5571,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3707,Z6254,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4018 u72 72) u103 103),(R Z6576 u108 108),(R u12 Z159 12)⟩,⟨Z1231,(R (R Z4824 u72 72) u126 126),Z1231,Z1231⟩,⟨Z2211,(R (R Z5329 u20 20) u32 32),Z2211,Z2211⟩,⟨(R u128 Z2884 128),(R Z5694 u27 27),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4223 u103 103),Z6774,(R u1 Z415 1)⟩,⟨(R u93 Z1496 93),(R (R Z5060 u26 26) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),Z5425,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3233 u64 64),(R (R Z5821 u103 103) u126 126),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4492 u27 27),(R Z7100 u108 108),(R u80 Z813 80)⟩,⟨(R Z1812 u103 103),(R (R Z5132 u27 27) u78 78),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2550 113),(R (R Z5509 u26 26) u27 27),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3500,Z6068,Z3500,Z3500⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4752 u20 20) u72 72) u78 78),(R Z7609 u40 40),(R u93 Z1077 93)⟩,⟨Z1970,Z5218,Z1970,Z1970⟩,⟨Z2750,(R (R Z5598 u26 26) u32 32),Z2750,Z2750⟩,⟨Z3759,Z6352,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R Z6420 u40 40),(R u65 Z27 65)⟩,⟨Z1135,(R (R Z4773 u32 32) u72 72),(R Z7733 u40 40),Z1135⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5249 u27 27),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2795,(R Z5624 u26 26),Z2795,Z2795⟩⟩,⟨⟨Z255,(R Z4130 u78 78),(R Z6620 u40 40),Z255⟩,⟨Z1342,(R (R Z4845 u27 27) u72 72),Z1342,Z1342⟩,⟨(R u12 Z2249 12),(R (R Z5358 u20 20) u27 27),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z5721 u32 32),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z525,(R (R Z4308 u20 20) u126 126),(R Z6863 u108 108),Z525⟩,⟨(R u93 Z1592 93),(R (R Z5083 u20 20) u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),(R Z5448 u27 27),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3327,(R Z5871 u126 126),Z3327,Z3327⟩⟩,⟨⟨Z922,(R Z4551 u32 32),(R Z7181 u108 108),Z922⟩,⟨Z1845,(R Z5160 u78 78),Z1845,Z1845⟩,⟨(R u113 Z2602 113),(R Z5531 u27 27),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3632,Z6130,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z61,Z3876,(R Z6464 u40 40),Z61⟩,⟨Z1172,(R (R Z4792 u20 20) u72 72),(R Z7772 u40 40),Z1172⟩,⟨Z2144,(R Z5275 u126 126),Z2144,Z2144⟩,⟨(R Z2834 u103 103),(R Z5643 u26 26),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z300,(R (R Z4160 u78 78) u103 103),Z6662,Z300⟩,⟨Z1404,(R Z4867 u72 72),Z1404,Z1404⟩,⟨(R u45 Z2302 45),(R Z5381 u20 20),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3046 u124 124),(R (R Z5748 u32 32) u126 126),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4365,Z6957,(R u28 (R u12 Z573 12) 28)⟩,⟨Z1712,(R (R Z5102 u26 26) u78 78),Z1712,Z1712⟩,⟨(R u49 Z2505 49),(R Z5473 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3373,Z5992,Z3373,Z3373⟩⟩,⟨⟨Z972,Z4620,(R Z7335 u40 40),Z972⟩,⟨Z1871,(R (R Z5181 u78 78) u126 126),Z1871,Z1871⟩,⟨(R Z2651 u20 20),Z5554,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3671,Z6186,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3992 u72 72),(R Z6544 u108 108),(R u65 Z125 65)⟩,⟨Z1200,(R (R Z4811 u72 72) u126 126),(R Z7809 u40 40),Z1200⟩,⟨(R Z2185 u108 108),(R Z5308 u126 126),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u128 Z2868 128),(R (R Z5670 u27 27) u126 126),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4194,(R Z6740 u40 40),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),(R Z4889 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R Z5408 u20 20),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z5795 u103 103),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4436 u26 26),Z7024,(R Z693 u16 16)⟩,⟨Z1770,(R (R (R Z5119 u26 26) u78 78) u103 103),Z1770,Z1770⟩,⟨Z2522,(R Z5492 u126 126),Z2522,Z2522⟩,⟨Z3460,Z6024,Z3460,Z3460⟩⟩,⟨⟨Z1031,(R Z4702 u126 126),(R (R Z7539 u40 40) u108 108),Z1031⟩,⟨Z1954,(R Z5202 u20 20),Z1954,Z1954⟩,⟨(R u113 Z2713 113),Z5576,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3716,(R Z6262 u40 40),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R Z4024 u72 72),Z6584,(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨Z1238,(R (R Z4828 u26 26) u72 72),Z1238,Z1238⟩,⟨Z2229,(R Z5335 u20 20),Z2229,Z2229⟩,⟨(R u49 Z2895 49),(R (R Z5700 u27 27) u126 126),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4239,(R Z6821 u40 40),(R u65 Z446 65)⟩,⟨(R u29 Z1508 29),(R Z5064 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2381 u78 78) u126 126),Z5430,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨(R u128 Z3242 128),(R Z5827 u103 103),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4511 u27 27),Z7112,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1817 u103 103),(R (R Z5137 u27 27) u78 78),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z5513 u26 26) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3527,(R Z6076 u108 108),Z3527,Z3527⟩⟩,⟨⟨Z1091,(R (R (R Z4756 u27 27) u72 72) u78 78),Z7625,Z1091⟩,⟨Z1974,(R Z5224 u32 32),Z1974,Z1974⟩,⟨Z2757,(R (R Z5602 u26 26) u32 32),Z2757,Z2757⟩,⟨Z3763,Z6364,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,Z6428,(R u65 Z31 65)⟩,⟨Z1143,(R Z4777 u72 72),(R Z7742 u40 40),Z1143⟩,⟨Z2083,(R (R Z5256 u27 27) u126 126),Z2083,Z2083⟩,⟨Z2802,(R (R Z5628 u26 26) u103 103),Z2802,Z2802⟩⟩,⟨⟨Z262,(R (R Z4137 u26 26) u78 78),(R Z6632 u108 108),Z262⟩,⟨Z1352,(R (R Z4850 u32 32) u72 72),Z1352,Z1352⟩,⟨Z2253,(R (R Z5364 u20 20) u32 32),Z2253,Z2253⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z5726 u32 32) u103 103),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z555,(R Z4326 u32 32),Z6876,Z555⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5088 u78 78),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5454 u32 32),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3333,Z5956,Z3333,Z3333⟩⟩,⟨⟨(R Z933 u66 66),Z4567,(R Z7249 u40 40),(R Z933 u66 66)⟩,⟨Z1851,(R (R Z5166 u78 78) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2612 113),(R Z5535 u32 32),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3641,(R Z6138 u40 40),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,Z6472,(R u1 Z91 1)⟩,⟨Z1181,(R (R (R Z4797 u20 20) u72 72) u126 126),(R Z7780 u108 108),Z1181⟩,⟨Z2156,(R Z5283 u126 126),Z2156,Z2156⟩,⟨(R Z2838 u103 103),(R Z5649 u26 26),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z310,(R Z4170 u78 78),Z6674,Z310⟩,⟨(R Z1409 u92 92),(R (R Z4874 u72 72) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),(R Z5389 u20 20),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3050 u124 124),(R Z5767 u103 103),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4384,(R Z6975 u108 108),(R u12 Z580 12)⟩,⟨Z1736,(R Z5106 u78 78),Z1736,Z1736⟩,⟨(R u113 Z2509 113),Z5477,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3392,(R Z6000 u40 40),Z3392,Z3392⟩⟩,⟨⟨Z983,(R (R Z4643 u103 103) u126 126),Z7356,Z983⟩,⟨(R u109 Z1906 109),(R Z5186 u78 78),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2666,(R Z5560 u103 103),Z2666,Z2666⟩,⟨Z3679,Z6212,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4000 u26 26) u72 72),Z6552,(R u65 Z129 65)⟩,⟨Z1211,(R (R Z4815 u32 32) u72 72),(R Z7820 u108 108),Z1211⟩,⟨Z2189,(R (R Z5316 u20 20) u32 32),Z2189,Z2189⟩,⟨(R u128 Z2874 128),(R (R Z5678 u27 27) u126 126),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z359,Z4199,(R Z6756 u40 40),Z359⟩,⟨(R u93 Z1488 93),(R Z4894 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R (R Z5417 u20 20) u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z5805 u126 126),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4451 u26 26),(R Z7046 u108 108),(R Z746 u16 16)⟩,⟨Z1782,(R (R Z5123 u26 26) u78 78),Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R Z5497 u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3465,Z6046,Z3465,Z3465⟩⟩,⟨⟨Z1038,(R Z4713 u126 126),Z7559,Z1038⟩,⟨Z1962,(R Z5209 u26 26),Z1962,Z1962⟩,⟨(R u113 Z2726 113),(R Z5582 u126 126),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3722,Z6270,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z194,(R Z4035 u72 72),Z6596,Z194⟩,⟨(R Z1251 u72 72),(R (R Z4832 u26 26) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2233,(R (R (R Z5340 u20 20) u26 26) u27 27),Z2233,Z2233⟩,⟨(R u113 Z2927 113),(R Z5708 u32 32),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4254 u20 20),(R Z6841 u108 108),(R u12 Z460 12)⟩,⟨(R u93 Z1528 93),(R Z5069 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),(R (R Z5435 u26 26) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3300 128),(R (R Z5837 u103 103) u126 126),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4519 u32 32),(R Z7138 u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1822,(R (R Z5141 u32 32) u78 78),Z1822,Z1822⟩,⟨(R u113 Z2558 113),(R Z5517 u26 26),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3538,Z6084,Z3538,Z3538⟩⟩,⟨⟨Z1111,(R (R (R Z4760 u72 72) u78 78) u103 103),Z7655,Z1111⟩,⟨Z1993,Z5229,Z1993,Z1993⟩,⟨Z2772,(R (R Z5607 u26 26) u32 32),Z2772,Z2772⟩,⟨Z3769,(R Z6376 u108 108),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,Z6436,(R u1 Z38 1)⟩,⟨Z1147,(R Z4783 u72 72),(R Z7746 u40 40),Z1147⟩,⟨Z2107,(R (R Z5260 u32 32) u103 103),Z2107,Z2107⟩,⟨Z2806,(R Z5633 u26 26),Z2806,Z2806⟩⟩,⟨⟨Z268,(R (R Z4143 u27 27) u78 78),(R Z6640 u108 108),Z268⟩,⟨(R Z1356 u92 92),(R (R Z4854 u32 32) u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z5368 u20 20) u32 32),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3011,(R Z5732 u32 32),Z3011,Z3011⟩⟩,⟨⟨(R Z559 u76 76),Z4336,Z6901,(R Z559 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5093 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5458 u32 32),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3341,Z5966,Z3341,Z3341⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R Z4584 u126 126),(R Z7273 u108 108),(R (R Z958 u20 20) u27 27)⟩,⟨Z1860,(R (R Z5171 u78 78) u103 103),Z1860,Z1860⟩,⟨(R u113 Z2616 113),(R Z5541 u32 32),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3649,Z6146,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,Z6482,(R u1 Z101 1)⟩,⟨Z1191,(R (R Z4801 u27 27) u72 72),(R (R Z7799 u40 40) u108 108),Z1191⟩,⟨Z2161,Z5293,Z2161,Z2161⟩,⟨Z2844,(R (R (R Z5655 u27 27) u32 32) u103 103),Z2844,Z2844⟩⟩,⟨⟨Z321,(R Z4175 u78 78),Z6690,Z321⟩,⟨(R u29 Z1468 29),(R (R Z4878 u72 72) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R (R Z5396 u20 20) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 (R u28 Z3056 28) 60),Z5778,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨Z618,Z4402,(R (R Z7009 u40 40) u108 108),Z618⟩,⟨Z1752,(R Z5110 u78 78),Z1752,Z1752⟩,⟨(R u113 Z2513 113),(R Z5482 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3399,Z6008,Z3399,Z3399⟩⟩,⟨⟨Z1016,Z4657,(R Z7375 u40 40),Z1016⟩,⟨Z1930,(R Z5193 u20 20),Z1930,Z1930⟩,⟨(R Z2675 u124 124),(R Z5565 u103 103),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3688,Z6242,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4011 u72 72),Z6564,(R u12 Z146 12)⟩,⟨(R Z1224 u20 20),(R Z4819 u72 72),(R Z7830 u108 108),(R Z1224 u20 20)⟩,⟨Z2203,(R Z5322 u20 20),Z2203,Z2203⟩,⟨(R u128 Z2880 128),(R (R Z5683 u27 27) u103 103),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4215,Z6767,(R (R Z377 u16 16) u40 40)⟩,⟨(R u93 Z1492 93),(R Z4900 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),Z5421,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3181 u64 64),Z5813,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4467 u26 26),(R Z7061 u108 108),(R u80 Z757 80)⟩,⟨Z1791,(R (R Z5128 u27 27) u78 78),Z1791,Z1791⟩,⟨(R u49 Z2530 49),Z5502,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3491,Z6054,Z3491,Z3491⟩⟩,⟨⟨Z1042,(R Z4730 u126 126),(R Z7597 u40 40),Z1042⟩,⟨Z1966,Z5213,Z1966,Z1966⟩,⟨Z2742,(R (R (R Z5590 u26 26) u27 27) u103 103),Z2742,Z2742⟩,⟨Z3738,Z6280,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4044 u72 72) u126 126),(R (R Z6604 u40 40) u108 108),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),(R (R Z4837 u26 26) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2238 u108 108),(R (R Z5348 u20 20) u26 26),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2939 113),(R Z5712 u32 32),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R (R Z4270 u20 20) u32 32),(R Z6849 u108 108),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨(R u29 Z1568 29),(R (R (R Z5075 u20 20) u26 26) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),(R Z5439 u26 26),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),(R Z5852 u126 126),(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4527 u32 32),(R Z7148 u40 40),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1832,(R (R Z5147 u32 32) u78 78),Z1832,Z1832⟩,⟨(R u49 Z2578 49),(R Z5522 u27 27),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3545,Z6094,Z3545,Z3545⟩⟩,⟨⟨Z1119,(R (R Z4764 u72 72) u78 78),(R Z7663 u40 40),Z1119⟩,⟨(R Z1999 u40 40),(R Z5240 u26 26),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2781 u126 126),(R Z5612 u26 26),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3793,Z6386,Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36282 ok36282)
