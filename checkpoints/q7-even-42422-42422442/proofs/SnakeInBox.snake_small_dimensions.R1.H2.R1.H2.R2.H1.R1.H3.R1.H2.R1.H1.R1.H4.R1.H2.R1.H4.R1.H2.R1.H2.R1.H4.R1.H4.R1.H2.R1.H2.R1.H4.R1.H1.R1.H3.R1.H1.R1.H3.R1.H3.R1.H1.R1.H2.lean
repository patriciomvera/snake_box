import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 1044928033423917192) (lf 112161729380396) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 110514274869385) (lf 972878683709046792) (lf 110514274869385) (lf 110514274869385)) (lf 15503777959)) (node (node (lf 4899282953) (lf 11677319203) (lf 4899282953) (lf 4899282953)) (node (lf 64325255864341) (lf 123157516910646) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040681615) (lf 90170020102166) (lf 16040681615) (lf 16040681615)) (lf 16040943791)) (node (node (lf 5704687637) (lf 810740295393411088) (lf 5704687637) (lf 5704687637)) (node (lf 466997) (lf 1130534357481406472) (lf 466997) (lf 466997)) (node (lf 135804116164759) (lf 15839461484) (lf 135804116164759) (lf 135804116164759)) (lf 206716105818168)) (node (node (lf 29140078370853) (lf 1080950779504394270) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 118760409694235) (lf 1581121) (lf 1581121)) (lf 15101321425) (lf 3457321))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 11068532857727317475340) (lf 105564793733166) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8560226109437932765320) (lf 8707529812508821061644) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1080992019110461608)) (node (node (lf 909820592747806859) (lf 1008911876090257472) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 103915996881045) (lf 138551351017536) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750395921) (lf 6789149506826970382372) (lf 53331750395921) (lf 53331750395921)) (lf 132507057856721)) (node (node (lf 118209782145159) (lf 12885426192) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 1130485979774369812) (lf 499755) (lf 499755)) (node (lf 778333) (lf 972886383511781432) (lf 778333) (lf 778333)) (lf 9335178535360133824700)) (node (node (lf 8412526037914533249156) (lf 8264925063722461151272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 1130537660848177232) (lf 1663171) (lf 1663171)) (lf 1990887) (lf 3408193))) (node (node (node (lf 10000375941) (lf 810737553727979550) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 8264961099116549947444) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 972885281047347212) (lf 59928551661581) (lf 59928551661581)) (lf 59930162339885)) (node (node (lf 17043571204103) (lf 1080976073842098252) (lf 17043571204103) (lf 17043571204103)) (node (lf 101717107957927) (lf 13690896460) (lf 101717107957927) (lf 101717107957927)) (node (lf 16175079633) (lf 114360350015526) (lf 16175079633) (lf 16175079633)) (lf 8389566517)) (node (node (lf 1220749) (lf 16107044880) (lf 1220749) (lf 1220749)) (node (lf 2056363) (lf 16845668388) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 972886384317087812) (lf 2056403) (lf 2056403)) (lf 3482023)) (node (node (lf 127005875298439) (lf 7527136365566029725736) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027736550504451858498) (lf 78074452492296) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7852564549) (lf 3342663))) (node (node (node (lf 4765048839) (lf 1008913530189774888) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664227982) (lf 9298167918430513791028) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117504253868195217548) (lf 135249460641806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104127590573)) (node (node (lf 1224988445433233416) (lf 15033720928) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076626847213796245654) (lf 9298167937122211463254) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509879316) (lf 129754720993336) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 7986798647)) (node (node (lf 12819095695) (lf 8855220868584682405918) (lf 12819095695) (lf 12819095695)) (node (lf 16980091053) (lf 16846225512) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 1108013066178445416) (lf 1826911) (lf 1826911)) (lf 3490073)) (node (node (lf 57728185999369) (lf 1080956277062533160) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 91268592222216) (lf 57729259987013) (lf 57729259987013)) (lf 7047274567) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 8855446056262632734764) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 7674728314962298044424) (lf 119310502125705) (lf 119310502125705)) (lf 7584161865)) (node (node (lf 92368171745412) (lf 918833290969448500) (lf 92368171745412) (lf 92368171745412)) (node (lf 93091568025198314593222676) (lf 109964048269376) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040845455) (lf 101165136543766) (lf 16040845455) (lf 16040845455)) (lf 62129856946281)) (node (node (lf 1237015) (lf 92364614205456) (lf 1237015) (lf 1237015)) (node (lf 466985) (lf 1130494775330652172) (lf 466985) (lf 466985)) (node (lf 9076798002144061571270) (lf 129757942218856) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072827)) (node (node (lf 88255274414894044026257412) (lf 117658348077086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 1130533261996294212) (lf 175926223028284) (lf 175926223028284)) (lf 1843421) (lf 3359023))) (node (node (node (lf 1409359877) (lf 92369915805712) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 8265060175009817395246) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 91268860657676) (lf 1663051) (lf 1663051)) (lf 7449976939)) (node (node (lf 42334217707533) (lf 12886237248) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759956) (lf 112163608428616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843385361) (lf 107763145932836) (lf 62127843385361) (lf 62127843385361)) (lf 7986896947)) (node (node (lf 963870385950048390) (lf 1080973869248479248) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1007679) (lf 1130531059751780372) (lf 1007679) (lf 1007679)) (node (lf 778315) (lf 8707800052675719594040) (lf 778315) (lf 778315)) (lf 16175079617)) (node (node (lf 88859811084653856798556166) (lf 7084360464600666636328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 138005085618292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925315) (lf 3522881))) (node (node (node (lf 13221666949) (lf 963877533244899358) (lf 13221666949) (lf 13221666949)) (node (lf 11142112669538808283150) (lf 9298023803242437673012) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912724082885) (lf 1044953870201847820) (lf 114912724082885) (lf 114912724082885)) (lf 132507057873101)) (node (node (lf 96217938911371) (lf 123151745450051) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107859607) (lf 8855446073854818779212) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353737) (lf 134151559610406) (lf 132506252353737) (lf 132506252353737)) (lf 139104664576181)) (node (node (lf 1810573) (lf 7084306415907579953182) (lf 1810573) (lf 1810573)) (node (lf 8389140541) (lf 138003206160422) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 9002947964452679057476) (lf 6510321749) (lf 6510321749)) (lf 3178761)) (node (node (lf 8486322021408760414342) (lf 105564391079976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504384708614) (lf 972858892499451912) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16443580645) (lf 3490125))) (node (node (node (lf 13355786375) (lf 864785697394393132) (lf 13355786375) (lf 13355786375)) (node (lf 7717953587) (lf 7527136373262611120182) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898083468) (lf 1044953870336065550) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298240007368016167084)) (node (node (lf 1225023080250834952) (lf 16107044931) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 35737953558581) (lf 9298240000213807661152) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 114362363281476) (lf 65426780905495) (lf 65426780905495)) (lf 135805189939383)) (node (node (lf 1581215) (lf 98966650126366) (lf 1581215) (lf 1581215)) (node (lf 4362592303) (lf 16846323828) (lf 4362592303) (lf 4362592303)) (lf 15101321431) (lf 3473695)) (node (node (lf 101716168335525) (lf 9298167911833444024360) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 8560036922513145774088) (lf 57729259986953) (lf 57729259986953)) (lf 7986798663) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 138550008840236) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 7674737322161552801800) (lf 119310502109321) (lf 119310502109321)) (lf 132506789404873)) (node (node (lf 109962438189190) (lf 1135006073083625524) (lf 109962438189190) (lf 109962438189190)) (node (lf 99517816152213) (lf 1135012667535818816) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978771065159822) (lf 7674674279463350894614) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1657386792662171728)) (node (node (lf 5838921751) (lf 95663149137936) (lf 5838921751) (lf 5838921751)) (node (lf 106115288703145) (lf 1130504670935449612) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061472918) (lf 135255768875116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020088513050675347548)) (node (node (lf 99517145063557) (lf 131951999451166) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581245) (lf 1130517868967493702) (lf 1581245) (lf 1581245)) (lf 1843409) (lf 3424565))) (node (node (node (lf 4630618117) (lf 112163272884240) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884133) (lf 11677630510) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925323) (lf 114358605185036) (lf 1925323) (lf 1925323)) (lf 16040943819)) (node (node (lf 11610988677) (lf 109964249694280) (lf 11610988677) (lf 11610988677)) (node (lf 1499191) (lf 13422461000) (lf 1499191) (lf 1499191)) (node (lf 12396716465226405969936) (lf 127554355527716) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16577880275)) (node (node (lf 3825393673) (lf 1080976068271767568) (lf 3825393673) (lf 3825393673)) (node (lf 1548467) (lf 1130538756333289492) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 1071975470918910008) (lf 1827037) (lf 1827037)) (lf 138554573062336)) (node (node (lf 96218610196615) (lf 7896017203845363302440) (lf 96218610196615) (lf 96218610196615)) (node (lf 112713432342661) (lf 1130537662458789992) (lf 112713432342661) (lf 112713432342661)) (lf 8929278100447367282850) (lf 3227973))) (node (node (node (lf 1543577607) (lf 1135014319085289502) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971407) (lf 9298059832039456702516) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301381) (lf 90169483231246) (lf 121510062301381) (lf 121510062301381)) (lf 130307900154029)) (node (node (lf 10671480967) (lf 138551552344148) (lf 10671480967) (lf 10671480967)) (node (lf 135801968418983) (lf 138552156323916) (lf 135801968418983) (lf 135801968418983)) (node (lf 7718215763) (lf 9076626837863919976486) (lf 7718215763) (lf 7718215763)) (lf 138554908754100)) (node (node (lf 10551816850382935736334) (lf 92369580261406) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559221) (lf 1130537658029604902) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 8560226107782356140102) (lf 8389369941) (lf 8389369941)) (lf 3375377)) (node (node (lf 22542605918217) (lf 9298059825442386935848) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 7305586267904576503816) (lf 127008023060679) (lf 127008023060679)) (lf 15906676933) (lf 3391829))) (node (node (node (lf 11208417415) (lf 963877534184423468) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 8265042165009354391606) (lf 12282388627) (lf 12282388627)) (node (lf 14966988999) (lf 90169885884436) (lf 14966988999) (lf 14966988999)) (lf 9298240007367613317292)) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 1130484879457419272) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748119) (lf 129755660517446) (lf 119311441748119) (lf 119311441748119)) (lf 1112522164304265398)) (node (node (lf 15033958558) (lf 100066161770526) (lf 15033958558) (lf 15033958558)) (node (lf 4228243487) (lf 138003206307896) (lf 4228243487) (lf 4228243487)) (lf 1826975) (lf 3195173)) (node (node (lf 128105521160359) (lf 95669054717996) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874249) (lf 14496628744) (lf 57729796874249) (lf 57729796874249)) (lf 16577798375) (lf 3539297)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 8264961095818015064110) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 8560226073697495678984) (lf 128107132035209) (lf 128107132035209)) (lf 132506789388457)) (node (node (lf 13624254603) (lf 1008913531129298998) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447573) (lf 8855446067257749012544) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 972891878788300822) (lf 53331750395977) (lf 53331750395977)) (lf 16175194349)) (node (node (lf 118209782145171) (lf 12080021520) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897448) (lf 1130538755796418572) (lf 105565532897448) (lf 105565532897448)) (node (lf 15034163414) (lf 972885284000137272) (lf 15034163414) (lf 15034163414)) (lf 114852565098911132447113276)) (node (node (lf 125905692565637) (lf 6641611585233067819048) (lf 125905692565637) (lf 125905692565637)) (node (lf 614467) (lf 1130538759688732742) (lf 614467) (lf 614467)) (lf 1990885) (lf 3359035))) (node (node (node (lf 9463472261) (lf 1335312) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 123156980039726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710789) (lf 7231952416195958210572) (lf 59928551710789) (lf 59928551710789)) (lf 59930564993069)) (node (node (lf 918828891447050372) (lf 13422362691) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 30239992635415) (lf 131954818023496) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101206733) (lf 135250937036836) (lf 15101206733) (lf 15101206733)) (lf 2007157)) (node (node (lf 153935386165268) (lf 688144) (lf 153935386165268) (lf 153935386165268)) (node (lf 1564843) (lf 138003206029334) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 8781695115361749106744) (lf 1827027) (lf 1827027)) (lf 3219847)) (node (node (lf 127004935774343) (lf 7379517376979811090472) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412634141899923931268) (lf 1130538762373087342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047258181) (lf 3162439))) (node (node (node (lf 2617368583) (lf 878296496611885096) (lf 2617368583) (lf 2617368583)) (node (lf 855780147877691534) (lf 1135006070466052148) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629957) (lf 114358739402766) (lf 130306960629957) (lf 130306960629957)) (lf 139104396091597)) (node (node (lf 9346855575561) (lf 1080981571400237142) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 15033172052) (lf 135801968320663) (lf 135801968320663)) (node (lf 1089988771729391762) (lf 108863999754296) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2023543)) (node (node (lf 86441664369572064459407374) (lf 94568603549726) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 16845930564) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 1062968273274765392) (lf 1843421) (lf 1843421)) (lf 3522833)) (node (node (lf 57727112241161) (lf 8855355982071061905448) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 90169080578056) (lf 15503777927) (lf 15503777927)) (lf 15369543845) (lf 3424599))) (node (node (node (lf 1122313) (lf 13087637548) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 12214501430) (lf 1482805) (lf 1482805)) (node (lf 14966988943) (lf 134150351650836) (lf 14966988943) (lf 14966988943)) (lf 132507192090799)) (node (node (lf 14161436819) (lf 864777994168942608) (lf 14161436819) (lf 14161436819)) (node (lf 4362543157) (lf 1130512367248523272) (lf 4362543157) (lf 4362543157)) (node (lf 119311441649815) (lf 130855843250256) (lf 119311441649815) (lf 119311441649815)) (lf 7986913337)) (node (node (lf 1368227) (lf 7896125284738862252062) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 1130537659237564472) (lf 12819292335) (lf 12819292335)) (lf 193520556818524) (lf 3211559)) (node (node (lf 128104447385737) (lf 100067101294636) (lf 128104447385737) (lf 128104447385737)) (node (lf 12101532530700077006856) (lf 134149546344456) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 16040911047) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3441009) (lf 90119) (lf 90119)) (node (lf 1044936279962468488) (lf 1135001672419541036) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119311039013063) (lf 8560117987306438590472) (lf 119311039013063) (lf 119311039013063)) (lf 9076870068535266164902)) (node (node (lf 79791760605864921497911300) (lf 11678277678) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64324987297813) (lf 131953610063926) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040845511) (lf 972867689532129302) (lf 16040845511) (lf 16040845511)) (lf 16040911023)) (node (node (lf 12147925139) (lf 864783491727163408) (lf 12147925139) (lf 12147925139)) (node (lf 4362543145) (lf 1130537656016338952) (lf 4362543145) (lf 4362543145)) (node (lf 135804653068487) (lf 15973679214) (lf 135804653068487) (lf 135804653068487)) (lf 206716105719864)) (node (node (lf 88253503491431971867082756) (lf 1134993975838146590) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441187619047702584) (lf 118760410144836) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1843423) (lf 3375405))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 7896107279136445759534) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262138234951729288) (lf 972859992279531532) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1049465172316979368)) (node (node (lf 1155085) (lf 1008913531800387648) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 8265060189303468556360) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418129) (lf 972868789983297572) (lf 62127843418129) (lf 62127843418129)) (lf 16175177937)) (node (node (lf 819742003734659206) (lf 918844280247222288) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499739) (lf 16845537300) (lf 499739) (lf 499739)) (node (lf 761939) (lf 8560181064089500958776) (lf 761939) (lf 761939)) (lf 16980517089)) (node (node (lf 8412526040113556504708) (lf 9297942731852075089960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 1130538760359821392) (lf 1728707) (lf 1728707)) (lf 1892547) (lf 3440961))) (node (node (node (lf 11074117765) (lf 878301993499017246) (lf 11074117765) (lf 11074117765)) (node (lf 25841409253391) (lf 100067638165556) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 972886380558991372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 68726792233005)) (node (node (lf 25840603766799) (lf 1135019269370642508) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669491) (lf 8265105227498765598796) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085556937) (lf 14496874534) (lf 123709085556937) (lf 123709085556937)) (lf 7852564533)) (node (node (lf 1548437) (lf 16912449552) (lf 1548437) (lf 1548437)) (node (lf 1126004373065187498) (lf 16845684774) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056395) (lf 8560181070686570725444) (lf 2056395) (lf 2056395)) (lf 3514795)) (node (node (lf 6715398561535624495238) (lf 864783493069537320) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027664485213765386246) (lf 6789041405042750504968) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 7852564517) (lf 3457353))) (node (node (node (lf 9597689991) (lf 1135014319756378152) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 123157382692916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 972878684111699982) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 130307497500845)) (node (node (lf 10035389073414974177288) (lf 15033172035) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651826838) (lf 123159664394326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308434414017740820) (lf 130854232637496) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 7986667575)) (node (node (lf 14966579343) (lf 9297942726354516951070) (lf 14966579343) (lf 14966579343)) (node (lf 2072765) (lf 16846258284) (lf 2072765) (lf 2072765)) (node (lf 6510338135) (lf 1108019663248212084) (lf 6510338135) (lf 6510338135)) (lf 3359007)) (node (node (lf 10920724715757726105608) (lf 1134999473396285480) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 40136939708425) (lf 6789149491433807593480) (lf 40136939708425) (lf 40136939708425)) (lf 7047274535) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3277175) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 9298167914032467279916) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 972885280778911752) (lf 128106595147913) (lf 128106595147913)) (lf 7584161833)) (node (node (lf 109960357789828) (lf 98966985932852) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740197) (lf 8265060184905422045248) (lf 101716973740197) (lf 101716973740197)) (node (lf 1071978771065159878) (lf 114359276273686) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 62129856946257)) (node (node (lf 2080563207) (lf 11274616848) (lf 2080563207) (lf 2080563207)) (node (lf 106115288719541) (lf 16845471756) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191327264458147414166) (lf 130857453863016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056435)) (node (node (lf 99517413531813) (lf 8855446048566051340318) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028280) (lf 1130534361507938372) (lf 175926223028280) (lf 175926223028280)) (lf 15101272273) (lf 3457327))) (node (node (node (lf 2483101701) (lf 107213926793232) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 112161863598126) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679563) (lf 972868788372684812) (lf 1679563) (lf 1679563)) (lf 16040960235)) (node (node (lf 11610988683) (lf 12885450816) (lf 11610988683) (lf 11610988683)) (node (lf 9002839869819446395028) (lf 1008916274136907848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192721) (lf 108862657576996) (lf 62128917192721) (lf 62128917192721)) (lf 16577896691)) (node (node (lf 963870386419851398) (lf 1135017065582231568) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 417835) (lf 1130533258775068692) (lf 417835) (lf 417835)) (node (lf 1007711) (lf 8781587028970692018232) (lf 1007711) (lf 1007711)) (lf 16913400032)) (node (node (lf 88859811120682653817520134) (lf 7379508369780556333096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 138005219836022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1925283) (lf 3547567))) (node (node (node (lf 13221798021) (lf 1008893184392585246) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594852366) (lf 105565196386356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082829) (lf 1062968268711362572) (lf 114912724082829) (lf 114912724082829)) (lf 132507057873069)) (node (node (lf 10671480971) (lf 123158389325908) (lf 10671480971) (lf 10671480971)) (node (lf 135802102669479) (lf 9298167931624653324364) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080987069898653896) (lf 135251071254566) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 139104664461493)) (node (node (lf 1810621) (lf 7379454321087469649950) (lf 1810621) (lf 1810621)) (node (lf 4094074925) (lf 1130531060959739942) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 1044953873959944260) (lf 6510321741) (lf 6510321741)) (lf 3293449)) (node (node (lf 8486322024707295297670) (lf 7527172394363048755240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 6124994647185017716744) (lf 14430052551) (lf 14430052551)) (lf 15638241477) (lf 3178833))) (node (node (node (lf 10134610055) (lf 900827139401121836) (lf 10134610055) (lf 10134610055)) (node (lf 12282405043) (lf 864791189650931766) (lf 12282405043) (lf 12282405043)) (node (lf 14027415751) (lf 1098997065864609806) (lf 14027415751) (lf 14027415751)) (lf 8855504637150434525356)) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 131956428636256) (lf 3825655861) (lf 3825655861)) (node (lf 12617996332616565440534) (lf 14497120324) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 135805928259798)) (node (node (lf 1843359) (lf 7084369466302363254814) (lf 1843359) (lf 1843359)) (node (lf 4362592287) (lf 16846340214) (lf 4362592287) (lf 4362592287)) (lf 1843423) (lf 3490079)) (node (node (lf 92919941079177) (lf 123156577386536) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 101164197019656) (lf 57729796874309) (lf 57729796874309)) (lf 7986798631) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 6715425586424339398702) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 972886380290555912) (lf 128106595131529) (lf 128106595131529)) (lf 132506789404841)) (node (node (lf 109962438189188) (lf 12080930868) (lf 109962438189188) (lf 109962438189188)) (node (lf 134702322573477) (lf 12885590080) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071978771065127054) (lf 972878684648570902) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1657386792662138960)) (node (node (lf 47832447049751) (lf 11677319184) (lf 47832447049751) (lf 47832447049751)) (node (lf 864792845495992488) (lf 1130531059214909452) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798001593970114710) (lf 134156391448686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675347516)) (node (node (lf 125906229469349) (lf 138549069316126) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581241) (lf 138003206422598) (lf 1581241) (lf 1581241)) (lf 106994141370981130044981282) (lf 3506485))) (node (node (node (lf 2483200005) (lf 123151745310736) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 8855401021365870575662) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 14496661516) (lf 1663115) (lf 1663115)) (lf 16040943787)) (node (node (lf 13758472325) (lf 1080973874818842696) (lf 13758472325) (lf 13758472325)) (node (lf 31339772698647) (lf 8855401035659521736776) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396716473473078722576) (lf 129753378816036) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16577880243)) (node (node (lf 3825377289) (lf 1135019264605519888) (lf 3825377289) (lf 3825377289)) (node (lf 1548459) (lf 1130494776001740822) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 1098997068683182136) (lf 1810643) (lf 1810643)) (lf 16107962560)) (node (node (lf 127005338443943) (lf 8264952085320225423400) (lf 127005338443943) (lf 127005338443943)) (node (lf 125907571875973) (lf 1130538761970434152) (lf 125907571875973) (lf 125907571875973)) (lf 1876069) (lf 3260741))) (node (node (node (lf 2617319431) (lf 10940039198) (lf 2617319431) (lf 2617319431)) (node (lf 105015105872015) (lf 9298077846437966217268) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323589) (lf 91268994875406) (lf 130306155323589) (lf 130306155323589)) (lf 139104396091621)) (node (node (lf 11745222791) (lf 688195) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418967) (lf 1008923970718318676) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 972886382303821862) (lf 16309215443) (lf 16309215443)) (lf 134706416615604)) (node (node (lf 10551960965571011592206) (lf 6420241643651337650206) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 12348489755) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 1044953874094161990) (lf 8389369933) (lf 8389369933)) (lf 3408145)) (node (node (lf 57727112241189) (lf 109962437656616) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 7674521149379438624776) (lf 118210990497927) (lf 118210990497927)) (lf 15906676901) (lf 3424597))) (node (node (node (lf 13355901063) (lf 1080971124496269356) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 109963377180726) (lf 16308953267) (lf 16308953267)) (node (lf 16040730823) (lf 101165002326036) (lf 16040730823) (lf 16040730823)) (lf 1957999)) (node (node (lf 14161191059) (lf 756691601501437968) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 1130494775062216712) (lf 3825655849) (lf 3825655849)) (node (lf 122610110881991) (lf 14497218640) (lf 122610110881991) (lf 122610110881991)) (lf 135805122822326)) (node (node (lf 303139) (lf 8265006123018195828766) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 1130531062167699512) (lf 12953575607) (lf 12953575607)) (lf 1843297) (lf 3309861)) (node (node (lf 128104447402121) (lf 9297969755648862617644) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101532530700077023300) (lf 127552476479496) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 15638257863) (lf 3162467)))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 9297978763947629002798) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 1044953869933412360) (lf 128107668906121) (lf 128107668906121)) (lf 128108474212521)) (node (node (lf 11476787339) (lf 12215148598) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 9298167925027583557696) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418185) (lf 1098997066401480726) (lf 62127843418185) (lf 62127843418185)) (lf 16175194345)) (node (node (lf 100615985488007) (lf 12214255632) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532881064) (lf 9530466318) (lf 105565532881064) (lf 105565532881064)) (node (lf 14564376776) (lf 8560172056890246201400) (lf 14564376776) (lf 14564376776)) (lf 16980549869)) (node (node (lf 6641602578041397330052) (lf 6715398561528040243240) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 138003206504528) (lf 680003) (lf 680003)) (lf 1876163) (lf 3391803))) (node (node (node (lf 10000343173) (lf 548880) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674252) (lf 131953073193006) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 7674674273965792755724) (lf 59928820162629) (lf 59928820162629)) (lf 68727060930637)) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 138551887888456) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948557) (lf 972878685588095012) (lf 16174948557) (lf 16174948557)) (lf 7852679253)) (node (node (lf 153935386165256) (lf 14362001424) (lf 153935386165256) (lf 153935386165256)) (node (lf 2056383) (lf 1130531059885998102) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 8781713129760258621496) (lf 1827019) (lf 1827019)) (lf 3350935)) (node (node (lf 100617059360903) (lf 7527091329569755938856) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026930679425286276) (lf 1130538762775740532) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7047258149) (lf 3211591))) (node (node (node (lf 4764852231) (lf 900827139132686376) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260774) (lf 12080283700) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121509793800333) (lf 14496677902) (lf 121509793800333) (lf 121509793800333)) (lf 139104396091565)) (node (node (lf 44531361898509) (lf 14362632278) (lf 44531361898509) (lf 44531361898509)) (node (lf 7010591510958326464662) (lf 16107044948) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 114361557975096) (lf 64327135043605) (lf 64327135043605)) (lf 7986896983)) (node (node (lf 10671546511) (lf 6641611579735509680158) (lf 10671546511) (lf 10671546511)) (node (lf 1548469) (lf 16845946950) (lf 1548469) (lf 1548469)) (node (lf 16980353229) (lf 1098997070293794896) (lf 16980353229) (lf 16980353229)) (lf 3375385)) (node (node (lf 31338833158153) (lf 9298077839840896450600) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 6789140484234552836104) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1892455) (lf 3539287))) (node (node (node (lf 1140924421) (lf 864786796906020910) (lf 1140924421) (lf 1140924421)) (node (lf 29140480991253) (lf 8265105215404137693238) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040730767) (lf 7674674278363839266836) (lf 16040730767) (lf 16040730767)) (lf 16175194343)) (node (node (lf 945853788350218387) (lf 86867055984656) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362543157) (lf 1130517864806744072) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415255) (lf 134154378182736) (lf 135804250415255) (lf 135804250415255)) (lf 7986815033)) (node (node (lf 1400995) (lf 8265060166213724373022) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 891820486613844036) (lf 12819292319) (lf 12819292319)) (lf 1585320401457348688) (lf 3260711)) (node (node (lf 128105521160329) (lf 105564659515436) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614661) (lf 7231952413996934955016) (lf 114912455614661) (lf 114912455614661)) (lf 16040911015) (lf 3309929))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936279962452104) (lf 11543412780) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912455614601) (lf 9076626821371245559816) (lf 114912455614601) (lf 114912455614601)) (lf 1908841)) (node (node (lf 110512261111943) (lf 13087653934) (lf 110512261111943) (lf 110512261111943)) (node (lf 93089501971846011145191444) (lf 138550679928886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14966907023) (lf 7305658333195195957270) (lf 14966907023) (lf 14966907023)) (lf 1080995317913796782)) (node (node (lf 12147925125) (lf 900812289282998288) (lf 12147925125) (lf 12147925125)) (node (lf 4362543145) (lf 1130538755527983112) (lf 4362543145) (lf 4362543145)) (node (lf 135804653068439) (lf 16376332404) (lf 135804653068439) (lf 135804653068439)) (lf 206715971502136)) (node (node (lf 88255274378863047984037892) (lf 10603888670) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 138003206406212) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15101305049) (lf 3391789))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 109962840309806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262142083443769480) (lf 8707538819708075819020) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1080992019110232232)) (node (node (lf 42332338626571) (lf 1135012670153392192) (lf 42332338626571) (lf 42332338626571)) (node (lf 6936804533563976614036) (lf 8855355999663247949896) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192777) (lf 8560036937906308562980) (lf 62128917192777) (lf 62128917192777)) (lf 16175145169)) (node (node (lf 963857191810515078) (lf 109956800512016) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516147) (lf 1130517865612050452) (lf 516147) (lf 516147)) (node (lf 761931) (lf 972891881070002232) (lf 761931) (lf 761931)) (lf 16980517057)) (node (node (lf 1368103) (lf 95668786282536) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 138004280311912) (lf 1613893) (lf 1613893)) (lf 1892515) (lf 3473729))) (node (node (node (lf 13221601413) (lf 864780749256523806) (lf 13221601413) (lf 13221601413)) (node (lf 61027123585063) (lf 864790090139303988) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947084) (lf 972891878117212172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 110016382146554406048989228)) (node (node (lf 9961448981879765196810) (lf 13690830915) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 105015777091735) (lf 8855401037858544992332) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178579145) (lf 127554489745446) (lf 132505178579145) (lf 132505178579145)) (lf 7852433461)) (node (node (lf 1810581) (lf 6420223629252828135454) (lf 1810581) (lf 1810581)) (node (lf 4362575925) (lf 1130511269750145062) (lf 4362575925) (lf 4362575925)) (node (lf 1126021967398977738) (lf 972891881875308612) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3547567)) (node (node (lf 8486322024707362447522) (lf 8265006128515753967656) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736542807803314182) (lf 972855593964519432) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 6778560549) (lf 3539273))) (node (node (node (lf 10134560903) (lf 11275624488) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 131953475846196) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 972886380693209102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104127393965)) (node (node (lf 1225023080250851340) (lf 15033983072) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076653868811560468630) (lf 131955757547606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509764628) (lf 134152767569976) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 13798700558169410289718)) (node (node (lf 105014031999119) (lf 95668115193886) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 16846274670) (lf 1564735) (lf 1564735)) (lf 6510338079) (lf 3408159)) (node (node (lf 10920940896786378440712) (lf 11274977320) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729796874311) (lf 7305658325498614562824) (lf 57729796874311) (lf 57729796874311)) (lf 7449927751) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 123156845821996) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013061) (lf 8560172030501967134728) (lf 119311039013061) (lf 119311039013061)) (lf 7047028777)) (node (node (lf 900812293645844612) (lf 107214463991860) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716973740181) (lf 112163071557696) (lf 101716973740181) (lf 101716973740181)) (node (lf 999913480043151502) (lf 14496743446) (lf 999913480043151502) (lf 999913480043151502)) (lf 62129856913489)) (node (node (lf 3691241495) (lf 900814488306286608) (lf 3691241495) (lf 3691241495)) (node (lf 101717107974313) (lf 828739301008433164) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061571222) (lf 130857722298476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056427)) (node (node (lf 95119098552453) (lf 9298167906335885885470) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223011896) (lf 1130537660042870852) (lf 175926223011896) (lf 175926223011896)) (lf 15101272273) (lf 3506479))) (node (node (node (lf 4630585349) (lf 105564055535632) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 1080959575597416494) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 101164465455116) (lf 15772262603) (lf 15772262603)) (lf 15906726091)) (node (node (lf 13758472331) (lf 13087801408) (lf 13758472331) (lf 13758472331)) (node (lf 9002857884217955877012) (lf 1080973869248577608) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716473473078755400) (lf 114360215797796) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16443662547)) (node (node (lf 1543675913) (lf 13422362640) (lf 1543675913) (lf 1543675913)) (node (lf 94905178124558540946620442) (lf 1130534358286712852) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 680011) (lf 1044953873154637880) (lf 680011) (lf 680011)) (lf 16913400000)) (node (node (lf 88859811120685952352403462) (lf 7527082322370501181480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 1130533264412213352) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1990851) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 1008913529518686238) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218744414351) (lf 7527172400960118521908) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 1098997065730392076) (lf 130305886871749) (lf 130305886871749)) (lf 139104127639757)) (node (node (lf 11745222795) (lf 131954482479188) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 123158993305676) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728595) (lf 972878685722312742) (lf 1728595) (lf 1728595)) (lf 138554908754148)) (node (node (lf 120958896734348) (lf 8264898036627138740254) (lf 120958896734348) (lf 120958896734348)) (node (lf 8389107765) (lf 1130533259983028262) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1062968272469459012) (lf 8389402717) (lf 8389402717)) (lf 3326217)) (node (node (lf 1384489) (lf 900812290088566824) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 82472499068936) (lf 15503794375) (lf 15503794375)) (lf 15638241445) (lf 3244369))) (node (node (node (lf 11208351879) (lf 918841537910636588) (lf 11208351879) (lf 11208351879)) (node (lf 12148170899) (lf 8265006136212335362102) (lf 12148170899) (lf 12148170899)) (node (lf 16040730827) (lf 7674521155976508391444) (lf 16040730827) (lf 16040730827)) (lf 9298240007368015970476)) (node (node (lf 1543675923) (lf 16912769148) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 138553498501216) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856248672278) (lf 114362497499206) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 135805928259766)) (node (node (lf 15101075615) (lf 7379517371482252951582) (lf 15101075615) (lf 15101075615)) (node (lf 4228309039) (lf 1130511270958104632) (lf 4228309039) (lf 4228309039)) (lf 1827031) (lf 3522847)) (node (node (lf 128104447402149) (lf 131952670539816) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 107761266884616) (lf 44535120437257) (lf 44535120437257)) (lf 6912794663) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 15771984011) (lf 98967723868206) (lf 15771984011) (lf 15771984011)) (node (lf 128107668971721) (lf 8560181037701221892104) (lf 128107668971721) (lf 128107668971721)) (lf 128108608430249)) (node (node (lf 9597722763) (lf 900827140072210486) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 8265105220901695832128) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071978770662473870) (lf 9076626829067826954262) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1657386792527921232)) (node (node (lf 100615985488019) (lf 98961684070416) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897460) (lf 1130533258238197772) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509769) (lf 7305793459875714990136) (lf 123709622509769) (lf 123709622509769)) (lf 14020088513050675216444)) (node (node (lf 99517413499013) (lf 8264916056523206393896) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 1130531063107223622) (lf 565315) (lf 565315)) (lf 1892581) (lf 3359031))) (node (node (node (lf 4630683653) (lf 131954482479120) (lf 4630683653) (lf 4630683653)) (node (lf 846771849111306380) (lf 117659421818926) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772246155) (lf 129751768203276) (lf 15772246155) (lf 15772246155)) (lf 9224444023324234301610)) (node (node (lf 112711552835717) (lf 1135017070347386952) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508519) (lf 117661166649416) (lf 65424767508519) (lf 65424767508519)) (node (lf 101553901350691461164236816) (lf 130852890460196) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16309182643)) (node (node (lf 1261038683465875464) (lf 13690830864) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 2056381) (lf 16845553686) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 1108004267937939512) (lf 1810635) (lf 1810635)) (lf 138554573062336)) (node (node (lf 100616656707719) (lf 98967321215016) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026932878649893058) (lf 1130537662727225452) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7315726437) (lf 3293509))) (node (node (node (lf 4764803079) (lf 10603749406) (lf 4764803079) (lf 4764803079)) (node (lf 131404458746023) (lf 112162266251316) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724033677) (lf 972868788506902542) (lf 114912724033677) (lf 114912724033677)) (lf 132507057823949)) (node (node (lf 11745353871) (lf 1597524) (lf 11745353871) (lf 11745353871)) (node (lf 105015642742935) (lf 14362001492) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 1108004266729979942) (lf 14430134419) (lf 14430134419)) (lf 1135041812513980596)) (node (node (lf 10551960982613777399830) (lf 8264916051025648255006) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581245) (lf 12349038648) (lf 1581245) (lf 1581245)) (node (lf 15101305037) (lf 1062968272603676742) (lf 15101305037) (lf 15101305037)) (lf 3457297)) (node (node (lf 31338833174537) (lf 918826688598081576) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503909063) (lf 972859992011096072) (lf 15503909063) (lf 15503909063)) (lf 16443547845) (lf 3490133))) (node (node (node (lf 13356032135) (lf 1135014320024813612) (lf 13356032135) (lf 13356032135)) (node (lf 16308920467) (lf 8265060179407863906358) (lf 16308920467) (lf 16308920467)) (node (lf 14027382927) (lf 114359142055956) (lf 14027382927) (lf 14027382927)) (lf 62129856897071)) (node (node (lf 12013723795) (lf 783713199668314128) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 16845438984) (lf 3825655849) (lf 3825655849)) (node (lf 122610110881943) (lf 127557308317776) (lf 122610110881943) (lf 122610110881943)) (lf 1112522164304265398)) (node (node (lf 319523) (lf 105563719991326) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 1130533261190987832) (lf 12953575599) (lf 12953575599)) (lf 1585320401457348688) (lf 3326245)) (node (node (lf 101716168319113) (lf 98967589650476) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101424440460528091144) (lf 129751499767816) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 15638257831) (lf 3342691)))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 11068316684945203691532) (lf 100067235512366) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262142083443769540) (lf 1062968268442927112) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132506789159081)) (node (node (lf 13624270987) (lf 13087719478) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 123158187999296) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535388905489) (lf 1108004265656238102) (lf 44535388905489) (lf 44535388905489)) (lf 16175194321)) (node (node (lf 118208171532423) (lf 918839882200645648) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 16845488142) (lf 516157) (lf 516157)) (node (lf 123159866687688) (lf 8707746009480191049784) (lf 123159866687688) (lf 123159866687688)) (lf 16980549853)) (node (node (lf 8412526040113757855906) (lf 7084333443002902364200) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 1130531063778312272) (lf 1614019) (lf 1614019)) (lf 1876131) (lf 3350935))) (node (node (node (lf 11074084997) (lf 1597456) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 138550143057966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 972878683977482252) (lf 44535388872717) (lf 44535388872717)) (lf 68727060930605)) (node (node (lf 17043571204107) (lf 112163272949836) (lf 17043571204107) (lf 17043571204107)) (node (lf 93694038668630720082395158) (lf 963882476215369804) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206729) (lf 8560118002699601379364) (lf 15101206729) (lf 15101206729)) (lf 7852679221)) (node (node (lf 153935386148872) (lf 1135030259721961488) (lf 153935386148872) (lf 153935386148872)) (node (lf 1466539) (lf 1130534358420930582) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 9003074058645175894072) (lf 2056415) (lf 2056415)) (lf 3416479)) (node (node (lf 127005875364007) (lf 8264961092519480180776) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878448541828) (lf 76974940848136) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7315693637) (lf 3227975))) (node (node (node (lf 2617434119) (lf 918841537642201128) (lf 2617434119) (lf 2617434119)) (node (lf 1071952929991475342) (lf 8265105214304626065460) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 127552879132686) (lf 130305886822541) (lf 130305886822541)) (lf 132507057627309)) (node (node (lf 44531361898505) (lf 14362001475) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925158) (lf 16912449620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262509879364) (lf 14497022008) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7986896951)) (node (node (lf 12819095703) (lf 783713202218582046) (lf 12819095703) (lf 12819095703)) (node (lf 16980091061) (lf 16846028880) (lf 16980091061) (lf 16980091061)) (node (lf 1810637) (lf 1108004269548552272) (lf 1810637) (lf 1810637)) (lf 3408153)) (node (node (lf 57728185999397) (lf 112161460944936) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 972867688592605192) (lf 1646665) (lf 1646665)) (lf 7449944167) (lf 3359067))) (node (node (node (lf 2751602697) (lf 900827139535339566) (lf 2751602697) (lf 2751602697)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040681671) (lf 972878684514353172) (lf 16040681671) (lf 16040681671)) (lf 132507192058031)) (node (node (lf 1220629) (lf 1134993975837704208) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 138003205914632) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 135253889826896) (lf 135804116164807) (lf 135804116164807)) (lf 7852597305)) (node (node (lf 1466531) (lf 9298077834343338311710) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 1130512371275055172) (lf 12819226783) (lf 12819226783)) (lf 193520556818512) (lf 3309863)) (node (node (lf 828755251310133384) (lf 109962706092076) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119310502125765) (lf 7305739390291907379208) (lf 119310502125765) (lf 119310502125765)) (lf 16577781959) (lf 3342697))))) (node (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 117659287601196) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 7305793433487435923464) (lf 128107668906183) (lf 128107668906183)) (lf 7584161895)) (node (node (lf 110512261111941) (lf 864790095440904244) (lf 110512261111941) (lf 110512261111941)) (node (lf 93091568025198314593337364) (lf 8265042170506912530496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040648847) (lf 972868789043773462) (lf 16040648847) (lf 16040648847)) (lf 1974385)) (node (node (lf 98966046916740) (lf 918826688060915728) (lf 98966046916740) (lf 98966046916740)) (node (lf 532537) (lf 1130484879725854732) (lf 532537) (lf 532537)) (node (lf 135804116066455) (lf 16510550134) (lf 135804116066455) (lf 135804116066455)) (lf 1024123)) (node (node (lf 88255274414891845003001860) (lf 8265105202209998159902) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 1130531062973005892) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15101305049) (lf 3457325))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 11068532865973856010252) (lf 7896125293534955274286) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560262142083443753096) (lf 90169349013516) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1080992018976014504)) (node (node (lf 24740152582149) (lf 12885426211) (lf 24740152582149) (lf 24740152582149)) (node (lf 9002857885867424759972) (lf 9298077857433082495048) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750363153) (lf 101166076067876) (lf 53331750363153) (lf 53331750363153)) (lf 1085498367919587536)) (node (node (lf 963870386419851410) (lf 1008916274136809488) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516139) (lf 138003206012948) (lf 516139) (lf 516139)) (node (lf 778323) (lf 8560226100085774745656) (lf 778323) (lf 778323)) (lf 16980385985)) (node (node (lf 30239724216359) (lf 6715425583125804515368) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 138004682965102) (lf 46734412161093) (lf 46734412161093)) (lf 1990891) (lf 3506497))) (node (node (node (lf 11074183301) (lf 900827138461597726) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 8265006135112823734324) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 9002947933666353479692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104396091627)) (node (node (lf 9961448981879765196806) (lf 13691805772) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 135802505339063) (lf 117661435084876) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353741) (lf 129753513033766) (lf 132506252353741) (lf 132506252353741)) (lf 68727329169461)) (node (node (lf 1548429) (lf 6641584558137745408030) (lf 1548429) (lf 1548429)) (node (lf 4362575917) (lf 1130512369261789222) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 8560226106682844512324) (lf 1810525) (lf 1810525)) (lf 3383707)) (node (node (lf 8486285992611741450374) (lf 9298023796645367906344) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 7674512142180183867400) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906709733) (lf 3391821))) (node (node (node (lf 11208302727) (lf 13087604776) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 138550545711156) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 972891878251429902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007368016167116)) (node (node (lf 1225023080250851336) (lf 1135039060579942512) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1515577) (lf 138552827412566) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 135252279214136) (lf 1761367) (lf 1761367)) (lf 135805995245751)) (node (node (lf 999903581552427150) (lf 9297969747952281223198) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592311) (lf 16375513115) (lf 4362592311) (lf 4362592311)) (lf 6376054815) (lf 3440927)) (node (node (lf 10920940896786378424328) (lf 117659019165736) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535120453641) (lf 972868788104249352) (lf 44535120453641) (lf 44535120453641)) (lf 7449927719) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 15772000427) (lf 131952938975276) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 9002893888271801679880) (lf 128107668906181) (lf 128107668906181)) (lf 108807456308923179341512744)) (node (node (lf 900812293645844612) (lf 1008905279020490804) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702591025331) (lf 1008911876090396736) (lf 134702591025331) (lf 134702591025331)) (node (lf 1071971074081079438) (lf 135249997512726) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 62129722695761)) (node (node (lf 5838725143) (lf 11543085072) (lf 5838725143) (lf 5838725143)) (node (lf 106115288719529) (lf 828739305504964620) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076770979996205891734) (lf 134156257230956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072701)) (node (node (lf 125905692598437) (lf 123155906297886) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581247) (lf 1130538759554515012) (lf 1581247) (lf 1581247)) (lf 1843417) (lf 3391797))) (node (node (node (lf 2483134469) (lf 109964249595920) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 1135002771931168814) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 108861046964236) (lf 13758980235) (lf 13758980235)) (lf 15906726059)) (node (node (lf 112711552835723) (lf 918844288233209928) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424645268) (lf 1135017065582329928) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396644407632368042000) (lf 14496858148) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16443662515)) (node (node (lf 3825393685) (lf 112155823800336) (lf 3825393685) (lf 3825393685)) (node (lf 1564861) (lf 1130537656821645332) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 1062968271664152632) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16913268928)) (node (node (lf 100617059377319) (lf 810740297540993064) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 1130534363923857512) (lf 125907840344261) (lf 125907840344261)) (lf 1990819) (lf 3195205))) (node (node (node (lf 1006706695) (lf 1134996726899245086) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 8265042163909842763828) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 82472901722126) (lf 112713566560397) (lf 112713566560397)) (lf 139104127639725)) (node (node (lf 96217938911367) (lf 138549404860500) (lf 96217938911367) (lf 96217938911367)) (node (lf 100617327796375) (lf 131955086458956) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839167571) (lf 8560118003799113007142) (lf 5839167571) (lf 5839167571)) (lf 1135041812513980596)) (node (node (lf 1302559) (lf 9297915704756752678942) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 1130534359494672422) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 972891882009526342) (lf 6241820749) (lf 6241820749)) (lf 3211535)) (node (node (lf 31338833174565) (lf 8855337967672552390696) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512007) (lf 6789077433839769534472) (lf 13490512007) (lf 13490512007)) (lf 16443613413) (lf 3342673))) (node (node (node (lf 13355835527) (lf 107213927120940) (lf 13355835527) (lf 13355835527)) (node (lf 16308936883) (lf 105565330604086) (lf 16308936883) (lf 16308936883)) (node (lf 14027415695) (lf 972859992816402452) (lf 14027415695) (lf 14027415695)) (lf 9298226494919463764140)) (node (node (lf 10134659219) (lf 16912449603) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 138554572243056) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441748167) (lf 14497136710) (lf 119311441748167) (lf 119311441748167)) (lf 135805928128694)) (node (node (lf 1843393) (lf 8264961087021922041886) (lf 1843393) (lf 1843393)) (node (lf 4228309023) (lf 1130517868027969592) (lf 4228309023) (lf 4228309023)) (lf 14967038111) (lf 3178789)) (node (node (lf 101716168335497) (lf 138549740404776) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 114358336749576) (lf 57729259970569) (lf 57729259970569)) (lf 16040927463) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 819750795330633774) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013001) (lf 972891877848776712) (lf 119311039013001) (lf 119311039013001)) (lf 132506789388489)) (node (node (lf 11476770955) (lf 963877534855512118) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 117660629778496) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 972885281718435862) (lf 1712209) (lf 1712209)) (lf 132507192107241)) (node (node (lf 118208171532435) (lf 1135006070465789968) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717040857256) (lf 1130537656284774412) (lf 101717040857256) (lf 101717040857256)) (node (lf 123159866687688) (lf 7674728341350577111096) (lf 123159866687688) (lf 123159866687688)) (lf 14020088513050138345532)) (node (node (lf 125906229502117) (lf 94569274638376) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 1130534361642156102) (lf 581699) (lf 581699)) (lf 1925349) (lf 3424567))) (node (node (node (lf 4630814725) (lf 138551552344080) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674276) (lf 8855446057362144362542) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679437) (lf 134149814779916) (lf 1679437) (lf 1679437)) (lf 1941613)) (node (node (lf 13758734477) (lf 13423108168) (lf 13758734477) (lf 13758734477)) (node (lf 65424767508503) (lf 123158724870216) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027432137) (lf 134151425392676) (lf 14027432137) (lf 14027432137)) (lf 9224480056519836713138)) (node (node (lf 153933104447496) (lf 138546787287056) (lf 153933104447496) (lf 153933104447496)) (node (lf 1564851) (lf 1130504671606538262) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 8707908139066776682552) (lf 2056413) (lf 2056413)) (lf 3195139)) (node (node (lf 127005875314855) (lf 7084369471799921393704) (lf 127005875314855) (lf 127005875314855)) (node (lf 918844288368394372) (lf 1130537662861443182) (lf 918844288368394372) (lf 918844288368394372)) (lf 7852597349) (lf 3342661))) (node (node (node (lf 1543626759) (lf 13087522846) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 1008905279020630068) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 101164599672846) (lf 130306155323533) (lf 130306155323533)) (lf 132507057823917)) (node (node (lf 783713206178758790) (lf 1008923977362178134) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505322663) (lf 1135030259721961556) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309182611) (lf 107764488110136) (lf 16309182611) (lf 16309182611)) (lf 138554908639412)) (node (node (lf 10551960982613777399822) (lf 9297933719155262193694) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980123837) (lf 16845832248) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 1044953874765250640) (lf 16980386013) (lf 16980386013)) (lf 3490065)) (node (node (lf 57728185999399) (lf 8265060171711282511912) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430036103) (lf 6125057697579801018376) (lf 14430036103) (lf 14430036103)) (lf 16443547813) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 11544059948) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 112162400469046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040845521) (lf 14496727060) (lf 16040845521) (lf 16040845521)) (lf 16175194347)) (node (node (lf 14161207443) (lf 819741997224149008) (lf 14161207443) (lf 14161207443)) (node (lf 466999) (lf 1130511267736879112) (lf 466999) (lf 466999)) (node (lf 135804250415303) (lf 129756331606096) (lf 135804250415303) (lf 135804250415303)) (lf 7986913385)) (node (node (lf 1351843) (lf 109961766567966) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 1130534360702631992) (lf 12953575583) (lf 12953575583)) (lf 1585320401457348688) (lf 3162407)) (node (node (lf 128105521160357) (lf 8264961094718503436332) (lf 128105521160357) (lf 128105521160357)) (node (lf 12101532530700077023240) (lf 130851011411976) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 16577847527) (lf 3178857)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 11068532865973856059428) (lf 8265006131814288850990) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7969930299079227113608) (lf 78074720927756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1080992019110461640)) (node (node (lf 13624500363) (lf 1008911880586788928) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025301) (lf 131954281152576) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192781) (lf 91270471270436) (lf 62128917192781) (lf 62128917192781)) (lf 16175177961)) (node (node (lf 118209782210711) (lf 1008911876090232848) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 1130531059349127182) (lf 499763) (lf 499763)) (node (lf 15034163400) (lf 7674737348549831868472) (lf 15034163400) (lf 15034163400)) (lf 16980484317)) (node (node (lf 8412490009117514285188) (lf 7379481348182792060968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 1130533262801600592) (lf 1630403) (lf 1630403)) (lf 1925351) (lf 3375425))) (node (node (node (lf 13221568645) (lf 774708756708950046) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763625100) (lf 7084369478396991160372) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 8707691942095406694412) (lf 59928820162573) (lf 59928820162573)) (lf 62129722466349)) (node (node (lf 25839664226315) (lf 963882483530252364) (lf 25839664226315) (lf 25839664226315)) (node (lf 93696104730989123407855638) (lf 1135019264605585484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948553) (lf 101166210285606) (lf 16174948553) (lf 16174948553)) (lf 8389566549)) (node (node (lf 253979) (lf 15033171984) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 1130537656955863062) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 7674737355146901635140) (lf 1728715) (lf 1728715)) (lf 3449251)) (node (node (lf 127005338427527) (lf 100066832859176) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 972854494452875272) (lf 1630279) (lf 1630279)) (lf 7315693605) (lf 3293511))) (node (node (node (lf 4764917767) (lf 107213658685480) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664260750) (lf 117659824472116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132676) (lf 134149948997646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127590605)) (node (node (lf 44531361882121) (lf 14362894422) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 8855446079352376918102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544200348022960848916) (lf 127555697705016) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 7986798679)) (node (node (lf 14966579351) (lf 8264925058224903012382) (lf 14966579351) (lf 14966579351)) (node (lf 1548461) (lf 2056408) (lf 1548461) (lf 1548461)) (node (lf 2072797) (lf 1099005866923688040) (lf 2072797) (lf 2072797)) (lf 3424537)) (node (node (lf 57727112224777) (lf 1008898681950863400) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 8560027915313891016712) (lf 44535120453701) (lf 44535120453701)) (lf 7986815079) (lf 3391835))) (node (node (node (lf 4899086345) (lf 1008913530592428078) (lf 4899086345) (lf 4899086345)) (node (lf 64325255864357) (lf 9298167919530025418806) (lf 64325255864357) (lf 64325255864357)) (node (lf 13624729743) (lf 9002947938064399990804) (lf 13624729743) (lf 13624729743)) (lf 16175194287)) (node (node (lf 3556941843) (lf 10603446288) (lf 3556941843) (lf 3556941843)) (node (lf 3825639465) (lf 1130531058946473992) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 15571026024) (lf 118211661586583) (lf 118211661586583)) (lf 1693418338862825528)) (node (node (lf 1351717) (lf 112160789856286) (lf 1351717) (lf 1351717)) (node (lf 864796144030826654) (lf 1130517868833275972) (lf 864796144030826654) (lf 864796144030826654)) (lf 193520556802128) (lf 3326247)) (node (node (lf 1044936279962468516) (lf 8265060173910305767468) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147973) (lf 7674674271766769500168) (lf 128106595147973) (lf 128106595147973)) (lf 16577781927) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p31952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc40b80611d4d3ae601c80889d6f00e404542cd8a7e142214cc2cd06310a3614c828d06853ad621584909c5305d471446458c521912759c6b30dd939962f9839f1cc9161e2c3851e9ccb101c7324e879d0e1efa758c45b089e1512751c5cb1d453abe27e85449d5b15b42a24deb873e17c42038dea9d5717941e24e0f9c1e1dfa16bc2d105ae0d0a0e4c17903910ffe2f983ff1d53172c3114ea78f763892714c5eb1c513a9638d86709d470ffc30f4ea18596072274fc5c70d3e187a74ec69f0c413a6e73b86669d331aac38d86cc9d2f084c1a14e9582ea17b40d54ded8bea37b2749c81d0fce15da748c7bf1d0e06a2747c58f0e5d3a362c7851e9d1736a43dd4e898842147a743c7e30ef93a162fb88051d07169c3424e8189ea13c42a24e7f878a39f670287f69cf705741a14e798cd239de2d386cc9c1f1e743e083c487870e5c1e14511873e1004707450f8a1e14e42884e758d5617542d84e738a3e0f2c28c4e118baa38426bac39d1ae90abe15d82ae9ce317a427483c68e971f8c3a54e6f80ca023a171c5fd00d20f6a170c2e1066e0b8a736c0391c7900ce0b980329cd71b341378670855f05d41574e69807a01a40474e678b5a1684732c4f907b5398e0058007024539860038124855f178c02e81aa85570abc19882aa9cbf15b41e585089b4f01d46d349f386920d141a389f2825700e404480110171049e0958013024d1b5e1b585650a491b46215848c8ce31b5c2cc86d08cdb19c42cb866c9cbb1c1c2a980a91bee190c1118e5b90421e1e403878695231b043628a909cb3124c245809d01ad395e104824a9cab17640d14e538c561a12728c6ab0d9d393e08a80f5055a0c52161c2c705860d0a0e5c37b06fa072a726c37905b539167228d569c9703bc0924e498b2a391e2cb868498d731a437e8c6a9a57349c69586891a511ff63ce87fc989b313437e8c489c8b356c37e8d249c871aac4024e4181de041a71fc09501ad38f604a80b88de71c2439746ef8dde16843794e3b99ee33e43448cf49c7305e471bc5ff039536c61ba8db09c6b0e742aa83bc8f2f203c3cb4e33873a16641de4e31873a17641de4e2f8dda1bac16c850a9c5b0b342854cfd99fa33d26f8cdf119fd38ae0bd820d00451ee602a87b89c530ad40d54e27802a16c2712c5ed078b0e5c1e24d639ac61bf469a4e23872e01841e34e2184d60d0a70fc6f91a5938760bc85fb0b61386e3bb87489c3303dc27884d89c2f15ac246491780c637ea48ace17122e1afc48a4e178d821b1449b48159c0a1f2a3dcc397078a020c3dc88150e91385610582589c27137440f87d3901e1f4a67eccfb0dee33f2708c39d0822383e01f83ba9c1b16c438586b10a89367e207861e903717bc310418982e6367c0c4438586d20e1239ec81b0e7a1f9c2bc480d8e021cfe39f880c9c170d243894e098a9a1c421d4c39507510f061cb83c09c0f1dbc702c8150f7106160b981848e271c1c3894e0380ca022a388c7070e213806383834d0e2537f63858dfc9bff0e542dc83eb075137f63568544806709f42dd8033030d37ee105809b01ad149629285789bf304fc1b7810d02a937761b48ddc9bef0d3c32187168e7315ec292c389088f1fb43f787a68887110c29284468e6f13b43ec8766812705dc01e85d7053a07d40d040918126001c048444b80920eda002c0050e721cda04cc099089602e26fac5010a8937ce3f4875f901e1d7a6f1c58d09f2378a6f8ccdd0df6341a6f7c5cb076937b60bc82c903e207226e3c39f1b8d37ae27b83da8de30b643784de98136093406b4de78b9218826f2c55902e1378e201851c9bc309cc1a14ddf84d60b726ebc15b1bae035a6eec3490711376e02481069bb334946ab86fb1ab9375e00c81249ba70e746e94dd5873a05dc02580229ba70ef425b83ba9ba3174422c83bc9b9f11ac2388dcd89fe15126e5c5d900960ee23dac7e30f6937260ad81230032035a3b8c8170ee11bc635586f09b8f13e420183da9b4303c41a14775808e0a8c083473b8e761dd23b1cda10ec537162aa842b097211826e1c18d0045370623a8dc09b6736cc3b147478ec61d1c3f2857a9b8311cc12f4dbf872632226dec5ff039136ee0bc81ca9b7303d40914db781de048a6dac0d504bd36ce41387e49b63082c12f4daf9b4615ea6d6c1790c02072a3ffc8090ffd36ae35586cc9b53205c3d74da78c0207226d2c7e50faf209c3eb4785903a1e126d1cd6f0fcd368641388188fb31cfc3ec4d9f8f6a1f8c3b94d9d8ab6119a6cdc3531b1936663d788170ff1365e360834d0e2936563c8880f103d364e105825a9b2317c430f46278b2a1bb2312c6250b2a189a402c5f70dd91d063a088049b1f05ec0be83429b1b082c11d4d8b8e120d8433287209aef0d9c6bb47579af20e123a1c7430ead36260c583590469361e3d0878f903a1e3a6c2c3a1074615126c1c4cf09c1360626784ec9aff09ac6bec20b06b20d0a6bdc70705f61b041c287131af335bc3d04d7784ce0afa6bac5d507751ea63b78777902a1dda3a2c7450f511e2e403878a9ae70dd43964789904e1e226b8c0ef004535be40e881a9adb1e7c6b5c8270ec51dae3f7876a9ad30d6411b47f38b261fdc40a87f2871b0c9c111438b871a0c741c5457f885a117a2bec57f0a4215f26b3c2f106ce0e2a6b2c4310915) (ReplayFast.packedGroup 6 0x2022727c06d1c9d3f26021819e9f8f1ebc1d44455881a11527d2c0471f493f160f681a09f871abc13b4f838bb2012c7c14fc1808e175c15181a09f7f01141db4fbd8baa0ef27ddce73084d3ee610b83429f6f18cc10b4fb58b4e165c3694ed3804e013c7694fb381de0a6c0834fb183d2369a7d7c5d900960eea3fec0270bba037c34687fd010513ce23584ef89e613bc2a24fad848e11a27d5c229068539f62ee8e7c9f5301246ba4809808a20227c2c1ed1f093b3623f8ecc9f4f163428f4fa583ee17347d1c29b03413e7613f8f9c9f43172430f4f9f8b8a0ea27cec5c3030d3e6e1f183c48f73179401380df0f713e6621686349f2f09ac16f4f958c02071a7c9c58d0a393e461d48d990c1d3e3e2eb81a09f1b0d646c647b78b9a067a39dc7b70e76061a7c5c03d1e853c8e2f78f229f1300f40454f87807a08e27c2c5f50b9a3e0e0e481c7034235fc0cf4f818bb206827bfc33904753df620b80909ef717640cf4f79881602427bbc56d0a113dd63b881869ee700f40444ef580c63bd222ac45509953dae1648dad1ed63b02234c5e303b206a2231c4630a6a11a27b8c65d0d4d3dbe12b8f6d8bf636ea727c2571c9d3dae0d780d5024d3c467888ed69ed3135c35980fa8de317fc37847b38fbe1eca7b3c62f1ea53d962bc879b0fcd3d8e22e83bc9ec303bc6ed4f5f877e123a7aec68d19693d6e2ff81c69eb3050415541cb842616c2063c5390a7e1242062c1cb1ead000e063800301893d5e2b881669eab18cc7a9c097042d3d461c98f4f8ae605c27a6c5ef0b8e1a5c3104f4b86f605c27a4c0690111205621d8dfe895f389440a84ae9e8f10ac22f4f459afe0c627a1c06501113d063d1838a9e7f17441de4f3d8d623b9a73ec3c50d1a39f279dce051c493ce635884d89daf00c476b4f378d563b9a79ac5c107553cce2b8837b02cd3cc601f8f2f8b960ee2796c67f091d3cae13582a69e5300fc793c06901153c261598f089e4b09b407d4f238d36187a790c06701193c7e2f88ec89e3b09c407d4e5d9cba329a745c0310bc23b5c74583c69e3710ac2304f198f9a1ec24b6c5d11dd9252e4a582f512d93c5e0348e2e9e2b10bc0504f1381b6309a788cd991e153c3e78585b9006a1fe46d483aa9e1b10cc2484f0b8b72183a784ce251e073a1c74a4eff8b8e187a76bc43d1bfd39c67388e249d8717441dc4e918a7214fc2464e758b960eea738c7c10efe06a272eccb103ae327a727c5fb038d387e2988e1e9c6715ac3684e318c020f6a717c5f307b5387e29a848c9bef03bc7274dd79b0a3b5a6e4c5ff1c5d367e0388efe9b2f17947484d77869e3972413c00b1c6520760258e30901f01ac6e4480b80d6375a404c39d1e05201e1ce8e7490030e5c73847f580c23b0a3f7c6f71c3d1fb63838df68fc7172c6cf4151827e05420abc13f02ad1c663838718830705cc0c1418782e6061a1d6c39507591f861748d7682b304fc0ac4155827e05520a9c13f02a506b60ba81ac878f0e5c1e341a982ea06a23d5c7071b2d1c56383871487930e5c1e447178e0e1c5a3b6c7ab0ed91d663d587588fab1fbc3f647c98fde1f523cec7ef0f911d863f787608e9b1e743a647bf8fc61efa3e1c8070f851e0640387808eab201c3aa4791901e1e423cdc81d0f350cb640e832c8f8f20743e347dd904e1f723cac8270f291f7e400880a8f9b20243e645938fea164a297c7e10a5d1f763ee852e8f371f7c297432d8f360cb273cc71b0b9e39e2783c5a70cd1399e0398e669e0b019475c4e9580c23a520e5c179039539560bb8e549c330e8c70c4e2580c23892019c1dd0065112e1ce844a9ba30e746e84def873a37ba6e3c0731b8d37a60368de88d6f1c2c35b421782f6085a0e3c179038d07160bc81c4834705dc0d141a182ee06820cec1770339067e0bb819e838705e40e143b7873a0eda1dec39d077918d6386863487b70e7c1ed427782fa09da26cc3a309b1066e0bb819a8e431c2439043b9873a0ee21dac39d076936f60388dbc892717f42494ded80e237b26d6c0751b59372e1ce8dca9b17156c6c54f0388aa0ee2780c33d06720b7277fc1790386047c06b423f83de369a11cc239066608fa77ec53509213bee33f86a69df300fc200808e85c710241cf84f705c53bde0a781709aff0de46bf4ef5807e0222779c4e70a313a8603381ef1d411dfe3ce877e9de30df40b84eef8076380a776c42b08c93bae2b686d09dd3018c0454ee78bee1baa741c5f71d053b963158d649c1f17847074ee38252002c0444dbd82f20b646de4e7d9cfa183a770c53f0a253b7e0bc82cb0bfe071276ec5711db710ac2454ea182f23a8276cc7e70fa320743e84ed79bfa151407b84d89d073a0c3754ed582ea091c0d443ab872a0eaa0d5c17503553aae1ae83429d2305d475582471d213b4e06c80829c6f01c40bc82d91c6d3a662e78e989da317841e24da782f2369a767c0cd00453abe1c9831a9b4f0b246d34e939d261f42750c5ff1d411ff63a687fd0c1d140e2818eae9ccb01cc7324ecd890a1512249c39f00e6141c1ed448f891e14ec2494ecb82b604923ccc8270f320cb2751c5f31d453b2635586ea9d8f171c31586970cd53b161ae82a49d870acc74a4ec182f2369a75fc03b01150eee1ce83ba9d7b00ec0444ebb8b923a9e2f88620902f14fc29d85088f5f)) (q (ReplayFast.packedGroup 6 0x363c10785b0a1230e84848512f86b244ba89ecd851c5544ee0448420a27301141de5137803204a289ac6b10b6144ce03381c2a263026c10b512f846e44b61458342a2570d642ae80b7029a0a6c11c5129841e3e62893c61d0d4d44962b38156a24712dc776512186be02dc11d511f8e8a0e2288ec37b0685446e0c590d3054944661078634a22f044c2b38154a22b2094889c74521b5406e31d901aa223064c1025103a2061c5a887c3030715443619e823ca2170a940bf8220a213105c5f5510782820a92882c6770cf616c2881c55115b144060c58204a1ff15b424850fd86b2065c87dc20b046d43e603e89eaa1ef02a432050f58796143a33cc6790cfa16c2879c2f107053f1e2548fc68ffb0fc43fe50978bc6425a878c54909c139f61f28e7c9e230fac7884e8b87ca3a2a829c5d520a525b6215896ca1df158c6c04f9b80aa3e6a83ac56720e93f9e1ac8fe69d9701ac7654fad80a63eb2872c56b21c9433e2aa90ce9f3f00dc7cf50a18bee42820d4c061035140162a890049e6b00d479a501380ca392a7e2c34f20251bc627d86f09af717347e2480180be20026b1c3491af534ce6b186f70df634ca870c57121c142fe2e990bea173175485c4f7b80963dea7e6c1f91f993cc62098f309c6301d47184e5580963952876c70906c61c8432f864d21d7151426985b0a1d306cc6c94d47829a3ea46a350e78b22132a726c1af1c99439621584b90921438e1a383828c7318fc31c5053876a157482950e186fa03540b3496d92da118286fc06304b943761368fe0a1b70c1c1c550d9823e3cca39bc73702a9435e2b3810f02a94356215855b1b1619946ce8465047217540258dd280bb0de402e50d3867a0cc40c582369fc3096c12f80951fc13f5e1ac8fd7054d43461a48fd2a19f10ac25c84648ea704340a8452981ca1d443a98d6b0f8e14a40ab50cd80da38e2862d0c50921432e0248ffaa1931d1c0ab50c789763bb2862ce3f00de122a861c2a52183040c71550bf808608cc0d150bd885615142288490a177113422c854488d3014c23450b980920ef285bcc5118a607445e050b589ee1bba74dc5cf1d3542ce38d90b18b161caa857c4b70da142b61ee861e8e77171401b873aa157018c2464e7180c239c26cbc0611b2d1cee79a82830e7542a601b85c50309389e00b8e26a14f08cc0fe50a5890e0962738c5ed1ce13d8e2e880451ec5428e2dc83a8a14318ac34c86849b5f36bc38b509f9b461c5a84ec0430ba608cc0cf509b8f52061284cc03901193c6678c83a8a12f16d40ec860ea12b35b41c34f9580ea3e52849c7870f491ee61f387b8a1230e7c245508f83da1882832c04720c942362d3866ea1171a64334508980aa0f1a843c62b1c39114e1ce839f08450ee62e8840d08a60ee2842c0df10513a762e38e9ca1071df43df83c8a1031594190507f8b221cd283ec5f5038d41ee27b82dea0f30e7c24a4e1b9c36020a83bc36b070d41d608781529f07180403a8f82a0e7192432a85b09e5b12fc1e580d51e5941c61b382bd20df0e1c3cb87a2a0db1c343188544a0d705ec0bc8258a0d3045c08e8022a0cf147c287506585460982831c21104bd41861ce83a108bd1fce32986470b611b7636486cb0b611aee36e86bb0e01190603e80e88c73190431c87f2a0bf158c54b505d8b421654369505b8856414c22f50599b6615f282bc57d01ca1d663ac87f0a0ab18441e8841ca0a717547d483bb20a302cc0a6432182ae089e6d985788443089c1908220a09f02ec24a4ee18ada3b8424a504d89763ad2825c3770e65351e21584669833351c60c83e31aa141261ef83ed17f9411e0d7825c8fe71fcc307504589de1232821ce6b054941060d781fca07f0d1c80a42618bae068a12ec261067209723f6c54b1b5e1fb281ec65908bd40ee7f281fca073136435882e0a06f06bc17050359bfa13627f2c5cd03450bee17d8fe4833b33940ce8ca6a0671e2412450318bfe0712817c54d0f5540b61048d76a057135407d502980da070a813cec1091d4026804881ea04b338438d8ce4a04710cc050502182fe028c10e501f8ba6067a80ec0f1020d406e2a987169f971acc7e550198a9215d280bc5d70ba61c8280ac2090445404e32185530e3140462a987eca01f06c4011500d874a03f426f500b87b2123a804c7d309c1401e0dd8e4c8c97195c32585b0a00b0d343638714a007062c13682a4a003062c1524fff84d60aa229dc53b08c93ff63058cde9ff717441dd4ff9836a0b6a642c5510e02321438a4ff79af21c5a6cac34d1b2a1c520acc36f0ace044c3718159057e3fd63cb87669fe717ec0e24ff183a23312409c74510253fbe11a8fed8ba606827f5c60b0d293fa638d82369fcf062c1534fe58d8a1c027f1c3d50b613f8603680229fbf030c6274fdd9bfa1b4a6cacd95050d3f6e6b787aa9fb30ab47ebc33d046d3f5619c82369fa7154435f87148a5314a42224fd186ea097a7e7c111057d321639f881e8f3b1e74411419d8bae06725f2c73f0e092f4611a8bcb841e199a0cdc047033501760d7825880a3014402e806100be2f2a02ec05117ca01745e8405180a2014c02a8c849f9b173401e819e9e2f102c78b4d7180d635c20d4c5ed03513aae36986cd04d63aaa7e5c0f104ed3dbe0368f6e9f8f128c7e34f3589b63cd2404c5d9081a) (ReplayFast.packedGroup 6 0x227c451921890ff141443f818b03fa05c450cd1e323da227c45192311197062c1ac90c290ff47b42828a1f245e27123b1ca291ead141657683590a0a28640c5816917ee09ac0da8fe7054a1ae49098141028a040c6c48239068238ac31b8e9910fe21346c288cb05be030c2b085510212054c3b1871097ef062c1ac9191040a48ec152814117ee08e291dc18b2322081419e90d31b121a7c05b81411d360aaa8c8c18b02f20d6403391e31b76168c861d2051b120cf48615173840a17d490b8dba983f2f0460f80df18b1286628289a1a3b648f44f5496f8a6214d424a495f834a071481881c3205217d4038896f134228644af807d05e604345e7496fa32245cc061924112dd48a69148620a4731a9434d848ea4530d649144c5d9782317462b51ab95ea2d5c0f08b60a32326f48d58c4f23220adc630521780da485a916cbc1177a036c5f7520d885612528edc067245945ce5e0919118bb078462e45058a0a062c0fe81ff23c6062c1ac91db1fce0a942e481410206362411c86cd02f6083434f85a10b5a45ca8edd1e302fa0cf413690d31b12171c34f80b70156199c2d4859f22e7008c042861e9d0701940914bf78d3e1caa282d23904d60b6c8e88505247a2682282d23904d60b6c8e882dd06b248ec4f59173238e14140358121247e2fdc5f5920d01b230b25fbcbf723b63a0a91fcbe118a6036461451db83aa075c8ed8bf6a2e748fc5ab450586b209ac8ce92131b1e0d0c92186e70dd204642828e2b0b3645ca921c359024a392c8e782a9032e36aa5fbc1d51782091c5fb523f9686075457a523b84d60b6c0ad91d113d609ac1ac830917d62d5c65f8c5703a203641a18ca7045230b291cd23b248648fc0b49239245e2534923c10d05ee315c4078c88a48b37ec71f823aa487268450c924180fa0bcc5f5523f937a48f603e830917d548ee919922d00ca018c91d89a11432257c179810d191148ee91c8c5724760c244de523b98ae313c1598c52a47346ac061922f12dd48de1e592358ada122a919d22d246301948ee522f834e0bcc65f522d86b23af475c8089032a0a94915c33d0469478e0c58359007600e48f151b58ada46d2914c1970b920a9a913c3430a860282912c5ff00da071a911c063243e0222910c5f10dd9487e00480d6a43b069c540521b85220d0a8e8c35900ca474404452198236485608a9214a3a306548e8521780e23d5a90ac359242638ac01183430156150c0ad80a0a4270d640ca8105054948160589204a42300e411a520f98ae37a41a1520d98ae0d0c905c06b1bf51d766c187d10eb93b8e0328ee2a413002c0945207841636d4395520586b20504055915f0549480e0618c56a40305046c451ff98662fc406c8c5aa3fb340c67f86891a0147ee28c8cdca3f308140ff91f780ce38e28fac1ff1edb019c7b651f381fa0ab27fcc11b1ff13f1e01b8fc6a3e317147e351ef8f2a1d6a8f6c3810e5d447e88f8824a3d718dc34a51e99cc63d0a8f3c20b1b6943f632b90fc9b6b0df46da51e5816208d28f1cd89067a0a928f0c07f0279477e05b91c0a3bb018c7ab51db8d362fca8ecc0711dc1475e05b855d1dd94756748850aa3a740c46d681c300e2143a879c36721e5474601d82a4a39f09b407782a4a39b0d2438a51cb84160d7432d8721053a08da8e4c79f0715471e8c183429b6b19fc6da51c58cb6434a8e1c4bf084d463e8c7821ca383062c11c51bf818603928dec65d04714696215846722463eba81fd03f068e1e148d251bb879a107a805c68300463b3c8054ac389462b0a8dcc7210dba46de1099160a36b453c28545298946153c294452b8796107a15ccd6b01860ae429581568e3b1c746c286dca367064415251b183220aaa8d7c17f054d46b638d82aaa3572684061894ca3530f2c24750dd866e0cf486e51a38ae219fc8d151a78a6614fc23351a58f420e228d1c0d5209946860be915ea33f110468b453b8a6214ea8cec70d041e0d0a15cc13f1ad61e2415c8798a33715b48265151a2a2039a8ccc063011928de31e8209043d262e4c58a36a2b302dc8ac4a2981a228a28cbc06303f946561b881569d9f034c767519384da35f2064c0cf0191321635f8c84a0a30414828519198ae40a465f518f82fe0a92892c0c306e244928c6c5350299462e2628f70a31338fc0038e3ca30f359424780cb042d30d60548c34a30b1b3415351738d9a45ca8c1c3590452441a8c0c3590cae065c11e517f80e2071a8bec6cd055145ee0818105004545e66b68150a2ef35b41c4509586d60c1c84a90d6a2eb0d6419e8291046945ce1ac82a70552065c0a28d850b61262e061898aa2e313642a24a298196008a177ca7514520bbc4eb516f822204e2177c1a705de32fa8b6c33d0666072a8b5c33d06660a9a064c0c9004541e61d0907894f729ec087896ea2d309bc35b5167854e0aa48b2c047033d458e3b087a693ff18f44ff5161886218d28afc26d004545761ac8d7d1b1e456e13785b08573092415c8150a1bf019c86f51598aba05328abc6b9055945563af813aa2a706c4067825ca2a31d0c3d3514f8a7e122a8a6c25b2292097a216c42d085e085a8a5c045084d072e6c781cb0685027e7aa8217013e11928a3c369228d452603681c8a28f0d9c50c514584de0d0a8a1c0c302ad450613782aca21b4434156513f8686))) (q (q (ReplayFast.packedGroup 6 0x35ac3c48151049204240d282da8fc718dc24b868b0d1e117c68187e31a1514a631f8528a48f2a044c780c3248d46be15c872515d5442e1ad80a30282442a8a1c7670ebe04e2294c0a90a51440e0a08d478552490c6fe86cc961f15741ad91a52246351c1534b0d8f0a08740bf8b0d055605045874fe38d7203f46c14a378922123c2188fe2904312ec3684787a4863f2415242b985721c660b4872e85730d6c0f191430e62283451c8bd715da0d3c15c826b06e6263c5758ad90c7a154438b8819104235ac3c38719146e1ae48d742b984122f5c1a7898f15d60ae431e88192205450e576924914720d6c5f6834f041235dc8a18ad9159a154435f8fd30aba12ec40f814d1e361f4c07e83a509c9450e104834f17ae09ac1ad8141231e0aa43c187870d7235ac41087150a42450c4c7524995da078c5068a3904120d3c5eb898f15b20ae440c8fd2a4870a942eb82a8a483057c6eb4a998ae2123c2458161153148fe25f851ea38b0dec8194b0d8f0a0d6c8e2821d161a05fc7ac523b886219ba8c7c35b014605048c752338bae1b32282c42b0976124433b85049ff30dec7fc511d84d644728e2c785238a0cb2917cd6b20e940ce153834302fe081c10f4719869e030c104815702a22bac29081090c7a25cc38c81a520662062914c2a70ba6459a90ec34f1fa548660ff820500ce36ea90bc42d068548561538343032618bc33552078ab6196439051e399b6338c3468cdea38718748e151db80d6048a8e3c30900fa04f28e2c265235e087289ec063011144ae25480e8a09f1d7c09b4ff18c121a52778c3090275238647088e51de22b327a2c56f023e059a778c571220a41325fac36d15010ae615c8a8097db078c5064be98bfe1bb25f1c1dd19892f5e1b8898e9533150c04e84311f7120465f18bd703ba2fa2282c4bb092219ec2d8907305eb175422f41e38a0a0d642af81e30e42196c17a41e383c60bd617a873283c7141436586c90abe078c0c582f50e120d6432d91c1046e028c0bd820f15322044173817107161e943aa91e30b62184c33d86a7092e12fc074807f156d2a6617a8a9c9023078c0c585050cb60d6411b91c1238a460a401c7c70eaa11140728429209d1cde26786ff8ace1cda0f2c5ef03fd078e0f182f50a0a1c247a2850505ea0794306c65b0e650a2e37f8cb11fe22fca0f2c2f50a0a0a2c2af817103c61c241ac87212256434c35c86cb053a0a3c0588319046e200c4f582e707161e8c39f87a50f021d541bd83bd01460794302860d10223e5476f87431532147c28c84210ade125c0b380bb01c92a662118ab690230b9436c87008dff476c0ec81df193d079637f86d905ca069403e81e49007057c08d811522791d0e7a18eb900ce0b92145c2f5138a078c17385050e120d6418c817104d60dec03e87430c6e196c332828b0e362a6454582ad09463fac07e88030ebe04f23a1c50503c60bd44e2831902e20dec03e855f05ce0d64895872121a62a2c35c86cb014602c41de8bed1532182c251870501d21d0c4084bed938a01f40b8887f17da2fc45fa843b0a3e12fc5f7495f80c6019c12c41e383c60bd4282870906b23bc40b88d7d1b1e157c4af8295052605348e391e38ae236128e3c7090abe471c327820b2266464c06492050dba06fc12c4ef183c60bd477841e383c61414384855f12be1c6c8e3c35921a6471c8eec33d052608da869c35904720a8c0a6495f8abe1c241ac872112be0cf48698e990555434e1ac829121a5257e1ac834304560a9a0f1c2f51e960ce417a817103c6412a177c0d917d5078e17a850506b2196c54e823704764484183817f032e028c670895f19ae27ac1c587a50f020bbc0d2807d03c50bbe1c587a50eaa32fc177843b19b603a435281d919bd434e119814c85eb141417a83110316434c38d916b24020aaa869c35905ea0c440c590d3046e460c11c42f587260bd243fcf4323ba0222145c359051621fa8edcbd903a62f824afc3bd103a011411a42f58a0a1c244af8d7f05ea27aa7fec10921c10bd64af83750a0a0d6439282f50e1235f4137817d2326082c2af91331ffa17ec0e4801723b608dc3309086a3b709bc1ac81970526421c390513386b206548f24ffd84160dd46d8914d0b463b3a17ac20b1b260bd48998ffd15d547461ac8195242144ce1ac881b1e9a065c11b42f585ea2a024c5c2f71379257e4f5895f06ee262a62ec5fb0d09262e03e830924662faa4afc5050e120d641c7872512be09ac1a1913323b637a48f18c5d1316182c1848cdea26709ac4b991d12479257e54082f31472487465f913312bd47b68ce8684a3c717d49145191815602828aad1550ecd45ce1e6848e8a0b14143974c118c9628668b085b08a0b0e3c2828c1102e1268613786ec8a0b0e4c50c81790a0a082c4d0818b1b1206c447292049343268450c50c380fa0bcc5ff4e99828208d2608d2070a092fde1f08c10943314146c9867f0e5525ce13582da91970e4c39748a380fe04ea282c72f0726141244fcdfb068521fe11583428a0b47b41ac85051146227c43f89730316286413581b5054a04144654a198a0a05c48f6850510fe25cc0c58a1922e525ce8ed897302e2485c135889f1146071c2ff921505bd25ce50f89c5038a070c81485f500e231740618f5712e521fe8f6850510fe29b40b8826b05b6) (ReplayFast.packedGroup 6 0x2e40a651c58b9a172415551b18796465e2b691d4844b0894397514581aa40fa112c3930449261e088810d130d40fe33f825ca04f409c12e50078ebe1d9a0afd03f04d6401c1bc835b055204140818145028243e42cd91671c9a056c0af805d0682361287cc02301920844913503f86f205e4835815b12e5401e08d9006984b173c3344225844a1cba5f2cc21020a040c064906304ba06fc01149f78422408a112c22513ee1cac1ad826b054e05dc154814102060414124837502d223945f2869d0d3630940d78e4d03260b7410186790dce404a612c9eb184a3af47a19006984b23848d5825106852f9613582a702ee25524fbc72b04920d6c1ba822513ee2f9434e869b0d9a09ac1ad82492486175c0828141184a396e0d781fe984b09244f58c250376095c04488e0984b25cc7a1828a97cb09ac355903f161d27de395824906ea30845f289f6984305ec0bc825a97cb16b42cd86cc93ef0924112837504d60d6c12481e313ee041492182a50d9a010c3558b0f029a0b7412685310a6a12542488e730d4a37c24fbc26b06b6255408192430e261b340d786ab05b9262e0dd900700d609724aacecf17c9089657682250e5516fe184898a885f3384653821b18590a4e4aa89f7021a16fc8a242258492089433f88e504920dd4217817d067a09bc87c825b13d6453418485f50bfe0a4a217c35b11ca09241ba8e9705520a9c082810302ee10bc0c991870422008c0d88ecf04b910be15381e322ce27ac3db85990b2a0c24376829399ca339c37b8cde844b092433f816906b623940f18a0d04920dd4112817d067a09bc13682950526097c12d91b100da36e472d842f232e39ac2e78c3f184204bc61251979fc200e410286190d9910be19e825f04b601b4136817d11ca18dc3218acd0aba3f3c7cc90dd085d396e12f825b00da27ac8a683090bea30b46538cdf1d7235de0ef8bea844b23940f18a0d04920dd46bb910b044a040c0a2814120ca396c8cb91c50b5e167436651c586b63a5c01182110686461c2e78b62a32f18dc32190c7159910be0118211085e461c8c7c5d508cd396e0d8919704b935de0f1816906b62834124837513d60c245ab8343040e35dc5668fcf0e2605048328c2d194e086c67086a30d3e336c66f80db03a6483c65f4713854a490c0cf422586b6078c50691b1054a05fc0bb924304920dd474b86b9069e461c8c782070e26396c11251b1814602a40a6855d1599463e124837506b63a5c92182a502ee461c108910b03c6283431b8643159a15740a6835b029202e425d912720b5461e1ad8b0f04b606cc2d8500f9d9e0964811900ea28b2fac8f48c88a1f343e419e826d04be3b3c08291b0a1f30d6c8858e9705520a9c08181931d9e16c4849c1b304b93a5e3868e96a07f093c16e4fb7825a32227b3c6810d0616c267ecbe904b9045608d81150045307e4ca807104b12fd619e825e97cb097483181bb00452c3e3859144961b010402182aa932b097c12c86bb8bf60722317c09b1f6d16fe03e89948493424c0b88b0f0abe078c1ae8709049216fc135830d06f60d0c39986bb0e421a8c7b3862f029a085c008809b1d7a23869168c1f01b2037461846bb849216fc84981e3161e1c24135835d02e20dec1a18733061a157c17386b90e360a7c0a680a31eaa1aec87c838b0f461cfc3d2875501d2125c35386050e091b865f287a28d773d540b889c500fa461c5868bf08b7f424c39986bb00f228e45f682090492424c18c8bf5161e157c1ae82e7153a0d1c87187a10f0a16fc39086370d461a7c81f821f01be03640bf8cfd18b2433410045bf97da28e45fa824905ce2c3c84986bb153a438c3d1873f0f421e141a3868704120c640e6855f06ba09e435c829f029a028c81f821d0b7e00ac0c387710ff201fc54087050e021b8430746bb97da28e45fa9093161e157c1ae824905ce2a7487187a30ebe1aec3908637231e40fa35dcbed14722fd412482e7161e424c0b88a9d21c61e8c39f87a50eaa1e843c283470e66082418c81cd0abe0d7435c86c90d960a7c0a680a3207e087407480e102e602ec4718a8115b2238424e87010d761c143708638a31f028c8c7814ca1270e4c12450518a3e2fc27e7c55d06b64142587c719161d3d1675e8eb902992c3e124839302e12c369188eb88fc71aac31386cc8f070c1c66e42b98dc63f3a124c7830e66078c12482b90abe1c241ad8a3917da2c34135837b06862c3c39092070c6e191c7b3821701363d1428c91c506d20d1c29490930fc5471654591b3815230ca587c2b914721e0c0f18bed04122a741b483470a521e841838b0ea30f15c428f8e73097e461a8d7c4d50a89442e1ad810523652c3651c835b0572157c3c18bed04121ccc5fa8a9d068e14a418387a10f461d7c8858721161a1a8c0518cdb029a037c8c7c0fd0279442e0f1878314722fd415c8bed153a14a43d08307068e0824587cb550d721e142af835b16a640941968265231e053461690650436329a3f1c26b23891e0e0b48249849205c2294c3470711092651c81e305721c945068bd7071e46bc9238249131d10b62b6920c84930ae4135870906b60d0c10481e30abe030c56c8529159a10b412487510f061f8c8858b0f0c5e085c04d8c5b0a32147c2b684b720891f8e2168637161e028c0568f5501ca085c2cf87e28493)) (q (ReplayFast.packedGroup 6 0x487c04552a98ba6068a953ce550346174c22f52a581ea0d0a951d2a123b547960c691e481eb0b4c07a47e186ce1f82950c0190026035a89acd85226a151294fce27003a035a94ec48708f6107207ac0f525371acc13b42bf86de0afa8acc35f22b1403e086900ea53301c46dc529787aa143a94ac14d1f8208d2949c75101cd2b265648ebca5233af4947c03b15910a1e1a28286a51b011c11a528b870205c2944c11f21c14a1e08e83d700ed4a161a28388a5070d2438b5281808a38f293fc4d30a8949f60808286a4f7494475b52798ade1d8c0a084d501f60cfc2a24e0d8bfa383293bc49d01d149d60808d82865b08241a5832ca4e7154c3d54ae98cba4482564c013020d282e2ca85d324311d863b082868b7f15b42df90fe941302c40a649ff93fe2b2c505863f15d127fe504863b13fd28265648a08a4e30d841a1526f88f63bb2936c0f70a891f8617487e0a4d717543695269831e07fa933c2350c561a4e2e986668ceb006c00a80d68c0f19d43038692a4cb1b8c38052638d8a360a930c6370471295e35f8a5695af1b1456b525f8d6a135413b428581fa0a1292ec27305b9496e20b82029dfb14c477e5259835e0de46c9525789ae1ada838c26705d241c292ac70b04ea0d0a6cac6c70aa204046ca525387961092927c34d2035492e0bb817903fd48560c680b5047148262ca8684a30f09c416f5153821e04e281fc0bb207d1e4e0ff879304051b0e1c98c2c8d7b1aac37645938d7a1b0c2c951498d8a0a1a8a2c5f30b61445e36284e0a1f31aac82e86eca0df3fd402e500f86de1e546b582bd02a2069405d82589feb0cf47264fe18cfe411a317c36721c50946128862e9f1f1b04430c30110c11e4e01e82608ec31d843c94bc38ba62f0a7c0c2cf04b1338e0218bed8b9a06825f2c1df19bd2f0e01e81a08fc341bc3f048d78bea4522430c67119c921361b791168f6b1654367477380963e0215fc1130ace0afc7fa81548c5b172436742ef8016004c0444249847608dc112c0431f1d010602180410549078e54086e315c5057e61682ef18ad029e0af80a70e65058e92892090171057e0af822506ba1c2412480a702e20df46c7855f03c618b490387210ca6191c34c915302c61dcc0a68105020643e42d6812a8ee705043b9416386fa0cf4136825f230e003c0b1477386860ab41088191017118b605382250492057c38481710abe1b24365812a82bf029c39980a702e208942af835d0492078c06a90e10cfe18b439086a304ba409c164815e8c5b0894384855f014e05c42b88d85049219fc0f1835d06fa363c38d91b90c5a06f48a2462d8cfe0df418c8db5067a1e1c5f2814c8b7f12541e584ca825715c46c2812a85270d1c11141e58c5a1252095c37d1b6a45140d9916c814f0e4c1248375044a0d743848d8f2496078c053826b1d2e0d0c108855f02d204ac72681af22160b744728293029a040c0f28023054e1c844c5806b00ca064c90a82031e4612dc4704293849206bc472826b05ba3934084910b044a0d74384834304223a5c6c781e30146050405c82a90dba07942f885fd0bee004c101825d00f2022c05d84b70856122c2b080e10ea235ac0a9898e83cb09ac01186dd0bee262a095c0a704d608940f1824906ea0d74384834304223a5c6c78787044a078c135855f02b209241ba812a82b30d749148720825708941ae855f029a040c082826b0492078c38d906517da10bc09580230dba06ec4c585f705b904ae1848860814f09241ba822506ba1c246c781e304f204ac0e6855f141a213439086370b7e0cf4137829302b205341489025185a226465380a9014e0f742e18187159a1dcc32f864d0f6a0ea466b839d0b62461c0d981e482b30a4c2df826d04de08941ae855f109a05a4095824906ea1c246c78141161a0aac0c9833d04ca056412f88e51ecd0a4e2df826d067a08942af812b04920dd41ae87091b1e0a4c46b814d020a403a46bc225052616fc136826f067a0d74426812b04920dd43848d8f02822c347f082ab03263d9a2dfc22506ba157c426872103c604ac12483750e12363c925834305520a9c88592150422050408185bf113230b421584b708c2336c1ce8dd501b6037c7678085178521360f18225141a157c095824906ea0d743848d8f24961b24365871b109a338c5758ce1113218fc46b8acc99c708942af833d0e360924149924e909b089438d86cb0d92078c506855f025609241ba835d0e12363c9258343221608442df8aeb109a02e444c88d799c212dc8308cdb1ece1a2c67148998a3e33722dfc2f715010a4e17b889882c7058c6c280c882570894124837506ba1c246c781e30b7e157c0b4829302561c849148265067a09bc1368fb7029a30b408280a9159a197c46b4fb782824274155412b83c608942df81690526157c124837506ba1c246c786c90d961c6c42681410f0e31cc132833d04da04ac7e788d782b2097c4ca80171ecd04ae095925117d6048c7db484d829a4194217478782821e1a0acc0bb1d9e213444c815911ad494600880070171493e1ae87210d961b247b3825b036646e2926c55b0856448c1dd8d9ca4971c941125249897e18441e68420a48f1c4c01e82a4a463398c701479d88861e7480848d791ae15b46c2522d8cfe4132913c10902a52b263218ac8a41f08440568f14a3ab) (q (ReplayFast.packedGroup 6 0x3d6c14592d317b52a6618c857304d60d742af817102b62a6406a816109fa4aca242c3190ae61bcc3978321090a12ec23c86a308de3746397835d0abe40d400581031ba11216135857306ba2a642af806f1c5e3b3435392ef01e6002c82143218ae612fc190861d090a062c35382050cb60c44397510d86920d1c4ab4fbb992634d415d8ccc9e7f04443718c9c8f930e2c26e87c90f4d1216190861d097e15cc2428421084a3cfc1888205103a10ac91b85189e7f12fc190861d090a108435385730e5e456c32944858642187425f86a70ae60e7c1e6848506a20c4497c82031e7e19248398fbb161e09348984fbb86e60dd46d64f3f8622081440e8fba890b15cc25f83210c3a1a9c23f848507963cfc39786531f753cfe0c8820504020c44978872f00920d7438f871b22e20ab2650c04b22190c8665084bf261e4c4419084210d4e3dc479f43218c2e184434f920526224c3c25f8ca10ae6475c1de841f0a3248dc2a1856d1aca4244392869f23ae2afc05d8393071e05a488c92e922ba430c1908913259e23fa861c9a5259e2542190d0c30aca0c841b783711439430e4bf89710942430a902d31106b24c3c25f8ca125ba15cc397865b0e421b2c902842123ae0ef2902c5730e5e196c25f86f30c220d6496e87210d96475c86983bd083e1b243658573262648128eec35923b922f62a585491179481628c81710ada03440b0909124094c4e147851902e215b40b09091227d4c4698784bf194215cc9888421084a12fc35385190ba248dc21583bca623185c308869f06b64c3c25f8ca125ba15cc988872507260e3c73591850206050489183bd083e14642b690911aca3b3c96885b0a6230d6c96e85730e5e1c84988814d1c7a10ac245857102e14c461ad8295153305c406a8a98a61f15cc650915aa6170034007930386ba46e636e8720a2b7003400784bf25ba0d6c082814d0162011492484210d3e185c8ad91b90e5e0e4c020515b801a003c97f8571153235948ad52dd8a624b72976d1711a8d39ae0cf8e6aa5b732bc66181d117e1462e2ad845ea2e309b48b8508d8b324232329c6530cb20ef28b8c33f04de45c2842cc8d17e204c466e50438abe196c32c8dd19c7a0532650c5731ce632826d9c35b23420aa4153817722f532866d9835b07960f34037839f097e15cc82186a7084e37442e883bd0cb2462c324845d194205340818ecb210a05a41c9838f25da461476792d0a10b0e7c0b8816101aa1d8c7ca8d8f05162c2c57a908516b9410e6d983cb079a01bc242847f073e12fc2b9869f0c2e0ffc88c9042a557157422f51198e4a1a7c1ad816907260e3c8c291191bf64b6a88cc35b230a1edc735810322f63b3c04d92d1260539ae3898e6b0555410e1ad872f206a157c390801f0206053436e9119255536ce2b98e731f9e04141ad84bf26161a9c213881d1b6617440a6855f261e0e4c82182aaa61f04141ad8fcf097e4c2c35384271b6605342af930d8ae61cba985c57308fe12141e5835b00161a7c98590358e5e4c1c2af90350e414c2e082930987264b12917c565210215e41b787e5245e29f2983c72f0de6157c2a253059c6e142297cc17725f14c0e8b092ec933b0dc44ce42278aca089c0a9530186d60e22499c54d0a9624ca97fc009000e035a97ec5d10d4d44fe1ac913ea33f467c69452fb86320aaa97cc17903f94bde9248dbaa5af187496b8427084a36b440e830d04094bd66a78d5707d2305a975d0b9054d3f661ac8fd8a2730b34245512d8ba20ed26d9c5d12271333e6d98154997b15941138154852f0a5c8964ca58ac615e2650cf7b1ee6109a5efc15b01f52f6e975890490232f7c6508bdb03a6077c4084ca197be07840eb881097b72f6c0ec8ca097bf2f7c65281cf03b62042652cccf03a2300a5efccbd194a07545ef4907894e126448352f38baa1b32886c359008a012488652f183de14642134cc5a5e232fc66281e117c14bc69788bf303ae2faa978c1d903aa337a8e4cd6b23914bbe1ed85a109b14bb62d88c21253d4bae95d89ca89fb13f476652e980d601b44b951cd8a9a4732902c0ab06b6363c973822924092a9e2538aa6a5cf0d6c8afcd8f22be0d0a972d04d06b6124429a8433029a010405c4b0d86b6081410181911b5a125429a8099029901060208b0d1cd6173c2e486a6a5c7091c68152e18b421654366518582ee05f48c252df8cba12ec8eb52dd8a6a122a88fc349223e473296dcb0f182146162d7859d23094b666798bf107da33aa3abd0d106921d5a96bc61d0402207421352d59a0230cc10d8caea5a733fc5f883e919dd4b461ad85a722622c3a967c37121014b3625089caa59702a482b4abf8a9a152c2a48abea5930534011853301f54b1e29f8494a58b33745f8813318ed4b0e15486ab22f94b066468bf1025a31da95fc7d50af920361c5880d0f450fd603f84a707e932161a48c84a2a345441c5517da48645f295ecc631802036461e52bb8942415a89bc011226d090e1b8813f04854ae624d8ff0a56f16b42cd86d2a56b0dc486b52a5a54a059a959cf9505c94ac60de868304b9391e40d85ef1c8d29ee087914321ad090e6b587950f32054412182bc930f261c53d52af85ee04ea56bc5d70d9d295e52b8ad714c1295e3608a56a55b37a416b529f8cea4a7c2d852ab8292117c71e521f80c6) (ReplayFast.packedGroup 6 0x41e4247872f0e3636d40bc860100ea03143f9849322d136d66da85730082026432985710d32413434f8203264136d602085710726026434c85730ca61a8c24884330862150c29a848f0d3e1cbc38d835d0ae2413483c91d51b6a0974870837d20d60cf47d8807522f60ab28eac12b042e447418c8201053606448ea46538d3215c435184910862413483c869f22e6194c21393238d321a8c8a0ce73091d194e2e8866f0e360d74329881d001a01248a087f2a06b0d743904f339b7a3ccc8184b0d88661232482ccf319fe2fc462d83f101ba241214fcff3038e0dec08d8f56851f0d6c0a491710f0d02660b49323053e0a3c0208573013104ae6d690d91c610266397835d0de61a94102819122221a7425d85710abe1c8436482a30256053458693110132436481a42cd859a1252991c28f0d4a12fc25d829f0ae6147c990d14d19fe33745f88ceb03c20fbc4e9428f853e01042b9828f25f24c8434d867f0cf619dc101911102d215c439786f30e3a340c2998e1f073e01d470e80c51c6e45a2990c29f051e4be42b880410ae6124424786a70a6a150c21885f30e32340e1ae8d02851f05a4147530ba29a456a147c28f0cee19ec34d829f0ae215cc397855f105315cc397835d0de6361439086cb0d921c7470e8cc510c90a3e2b880410922123c35385350a8610c40b485f3053e15c402085730e5e0d74147930b0e421edc365871d0c46101c96491ff1051340e38e8720933f09746818bf119d633fc62d8cc307de091c0ec899ea63f15f4968c44707150a7e1ad85730ae205a4397855f0e420a7436486cb0de6361414f869b0cf619dc38e8e1d02f6080488e8318853f01042b8904d06b615cc0b4872f0de6157c39086cb0d920a7c14e814d24a20a3c35384bf0a3e4c4496884950a7e10c4219809926164c7c18c8201025638e4284812925814c7e958821722394b462b8846b260e40d41ea92d0a623006400580b8a5a30f6c86c84ff06320314100428fa09a1a94248848f086210cc2f9930b0171010602086990d361a7433f828f25a21c948eb8abf072644047278cc5220202ec0b490c2a5b320747eb52d18ae6010434c84810cf619dc244828f06b2418493cc17726214186830872ea4df157c3904dd1998a1212147c28f008219dc33d867f0d3a1a6c34c8dd10e4a0e3c9378351230a121c24092d1253e444493c92ab0aba46e44b68f7b20a63d6293ccabf0176393c66290c2a4df05a46e851b988420e741d785b09ba3010424486770cf6120433f86990ae61cbc1ae8dd10cea4186983855f074646e26e8c5730e5e0d74379804104a2122433b867b09021a7434c816102b60d0c6c78dd10ab63f3c937906124f245c26e8c5730de61cbc1ae81611b1e056c06893071ba2157c96c83a3261649e298ec81d08410a3e2b98393051e05c298dc28b052e2d8457a81d916850a3e0b083930082094434c8573051e1cba98cc39f262d351e0368d46a62f14f42a1848aa62b15342a589daa62736b410152b382ee05ec11a4bdb879a180a190c3ef1a89010602092df26260c845ed8393071e1c9402083590ae6147c98a84790d461a9423a92b301a6033410590fd1f1a44cc58786cd028205246d982a9067e3612959c359248a01b49595315864215cc28f8cf31b9a4462989c16917b54b369668d4b07c6354a5edc57317b54c460bd8236a61f4b3460592f187c2304a966c3e907de3502964ccdd17e2076c65748d18a9a1524468522f86b645ec8d092c8a29f305c64c81311a49373625384a11551351e8148f5b1f2d24be2a58549125d0a3e1ae87090abe0d0c14787209297453c28949079a8e4bb419f8dcc890b241c9668904808312142b98321008212ec23c86a512964be4101820500da064471e922f0e4a4b661ae870902e2157c065930f02994aee0988c8ca45f15cc3978351040608140c9851f071e05a46f48b0f0d9a3414902ccdd0dfa33fa4a5c04108de11d435286a308f212ec24285730642147c4a5872502e2374406a80d102b6143c7ad92ba929715cc397838f129545366e583b508961754155494b86a22afc2b9851f017605a496c80d325e237a4902826b1b7245342ff850f245e3374969894aa5e309042b9851f25e14c3e0a28d8522f54bc66628cc325a639c467752d98ae6147c96892b300da071c814859504d61b348b352b3a5664a8c95dccdd191a331466192d31e1233ba959c26b25d2035c04d920596be0d0a821d12d0d4d2a6666d8bef03aa3302020c48520860d6c2b983210a3e01047e7842b0aba2a6435382030cb23fec036872f1e360e3c0b481411c7e37a40d78b0f22fa36e49605043890a0c840208e6b86b63f3c215855d15321a9c32c86551ff639ac0a08f1a80830d6c2b984850642147c05d80410e121c942af81710ae2032c06881612122363c679917b029a028c821404186b60104902912d22b539de2e78e770cdd48163538def22b501060208e3ca2bb17242e682a6a2b733cc67592d917e230cc21e80df1245410e8219119925a126449a5043a576129c55444858ae612141888bdb8e5e0d7437983210a3e05c40ad855f0ae2032c06881611b0a363c8bd92c0890b0e4c2424a998d3e39d422f44858ae60c8428f872f0de6121454c84bb0d461a9423a835d017615cc2af8721053e0a740a6817102b6028c92880d50a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x24c62f68e229253060417e8ca6875b0eb4494849912610eb625384a1154906260c483ac9247129425589229d2715242b18e931b053f5e086836f197910e62ac814c86471afc2a98707099e158c80c87e50fce1f446b784dd0e2a1c4419184390fb93f161378f6721b93ede1a4863d1fee14a27acc6910e821faa7a8c64d1f313cce80286c720113bae036907c9da748947994e898e8a0e2a73bc5490a9a278a735c6a3216527de06689f69be309d492b4dbd8d0246da6d7c02b1959333e2af90ec994315b48224c6b8a9a36ba626c35b22f646841564a199ce63a224cfc885259e215a499c4f9090924ae2b6913888a7302c1f58c1a813f316c9718cc2813315944a840978be2252a020c5650ac62622008c0990ae605c404f86770cf619fc34e869b012e026402085730e4a00447398eeb0a3100461c9835b0ae600441358452921b14f424644539ce6147c210881d25d60a92008c0111266241a008c35b071e114c7f98dbb222200447138b0f2202085a229ccc504064c5422949078f9e23fc2bc87e51ad637e448d445392a2114c861490581864b3a3e7c56511fd1c761b590d6892701c4725448381864652229c0c31349027e2b98097247e15cc04b80412281025e0208097013e12ec25f86a30d4a124c6508725071e1a746d88453220245348e5848302821f3a241c96f22020d640a6871d04d6477424191d3133d1c761ac890722f9120e154826b0dde37c2229d10106b211c42358f95198a1f3c05580b1028205241cf92ed18d60f5c8d041c58ada142a04fc09f012e0104650890d0d3219fc33d8453072644041c7835923ae120c7ca81c7038a01c413582df232e3cdc7738fd7161e3ebc114915a88a7025c4868699013e32841c9842508a6109c1e791d70e3a47742ea8904921b027c04b8ca1072644041c78041091e1a9c7b88db11f2a2434241848f073e0d648b984270c9609bc587822b054a42e48b5490d86b205dc0be91072565241690983bc813f025c1ac8099008215cc34d869f091e3bf493c839f0be605c41c9838f120a24340a0809e921b470411c81970c45027e1ac91c5029a14d404f8907a3062c3a482c5730132025c020869b1dfa123c1cf85f302e20e3c1c983590d3e49e41e786170a6a027c587820d2426460c8698db28e9b14e4963448580e60f6a241ccc512090a3e667857a842b18042d8409f82fa286204bc0970cee19ec33f869d0d361a642498099008215cc0b8838f0e4a027c10a835b0856157482d845f218e3ebc7ac4215a3960d6c10a930b1eaa05049288b0f22fa09ac6dc8dbb232e080c242906a842b0d6c241847d042a05240a08907258108561cf91cb23fe242c10191111c3a38c438584d30a8a06460a292c4813f124c04c857306b605c43929185071e025c33b867f0d3a1a6c34c8041084a114c213848308fa0f2c8e581910aba027c1d78b0f2209064696b828f0f9d025e249874d097e12ec8a686a50d46125c04c80410ae605c41c7857d06b61c943f391851ade313410182052222064410a809720f22494495890d12461afc7e24097a3fe02e400e809722c22c3c2d885ff1be108561ad9185073e11c4235860100ea38c450c8c6b258a05148bd9023042a0d048754c6b86b605248814c4d86b6472c8a68c4d121647fc3c39251067a097c0e1899e989b0d6c13587870f9f47fc485474d99421c941a88dbd0082123c24986870d4e1d343e78203222238c42b690ff209a48ea3e7c6a7092639ac8a68e771f6e456a3a6d1cb1dfa0f7421385d11ec605348ff8105077a10dc485820505461d342588cf28e9b472c3e7874d19ba31ac6268ed317e136f6020848f0be61a7c1cf8efd092602642b9817106b61c941c791851b7a3d4430c8a1922160eec7ec814105524b9482d856d24a238ba7ecceed22b53d46020848f0be6124c1ff8e6b0c4647140a0915a9b7b123c77e83cb079e185c30e8dbd024e421250cc33d04de28626dec35b04d6459c3c38dab029a392c16f4d039b7a1422650c0991e9d20a62a5854913a9124e04c8f50853f15cc28f409989261a6c04c857300820a7c65091010cee19ec34e86990ae239cc70f8169105132861ac869924f219dc33d869d0ae20e4c379872f1a0639cc70f471d99420d6440e823721823f6214fc4930d364184020867f0cf60264880829f198a1c7434e8904a0c3124c04c83590d3249e433b867b0ae215cc1c986f30e5e157c681471d89261a6c2b980990d3219ec33b869d084e109423e90610ae205a41ac92790de61cbc681871d0ab64b62830c35924f215c41c9906097fb2fec1f08bfc9a47346c1f18d22a39733fc5f881e119b9304665083b68a6b16c41078c10892715cc249851f02d214d283cd2cd1b6941ae3778dd88a6b02642b9872f0abe196c81a90d30a6a194e0a092c48a6b124c02082e70a6a123c24b86a50afa1fc43a286529b6b302c9788c1a8ca74b4c1c58a888a6b02642b9872f092601042b890790a6a1a9432d835924f2157c81a91cb053a434c0958237015602c41008339063204547ab4535813215c42b986f30e5e010424884310cb614d481a865b06b21a9c93c85f30e39124e2b98041013215c425f9173092214d42a1843102d20d642b8872f0cb649e468140c58b2a0f6a04cc0410ae6026499181690ae6010404c86530d3215c435184910a7e) (ReplayFast.packedGroup 6 0x3ac4cd492595ee03ac5af89251337266c5c349259cfa2e644924dc18dee2c0a492c0eb1b8201445c48e7d01022ec457f8e0f139a01f44924e0f89b60ee45944dc18a7a1b642a083bf0a263e4a5ccc6f716d12bde57b86fb16ad2e3e20b808c966b2cd45b6c709072641fa579c6f70de22db2049c09315e52e2601e84171cdd2dfe0238fa296db39f45d44b358de2421457b4b33807a105c7904af781d62d82047c417011d2bce37b8ba881d703ac20a8b5e81d70144352862481030f7404080eb15e62ccc6e590c3166a2c1457b83e707c62dfa57bcafb07be2bda59ac0eb07ba2ccc6e5808115e6430c57c8b7d07da2c145c84b3395e603ac04083dd1f5e430c5988b058b1a1c245824b3180a2150c29b8461213a117a582c6a50e552bce57980eb01022c12591cb3315f20f8457b4af3810203ac1ee8b2315e62be2591c08107ba0fbc1f4909881d70f7402880908103020412383dd01d63ebc5c34b21848e2d82075c08107ba3ebc3858b85133603ac5c7499b8df61bdc5b68e7d17191df65c28f191cd62e22040c08107de0f7457a80511cd11bc638490b08bc70144047408180a2091c0408aff07ba39a2123c1770b9a43fa040c3ed07ba01445ce8ba50bc61bc459d81f717663b045a582bb06820cec2398475175e098c58f82470102266a378c1f700a20d0419d833f05ca1b566e08f948bc713e47c942a39d8241ec718405185462d6c0bb8051042a175c0f481ed16c22d5c37e8b688b6f00b440a42158e1a1c2c1cf82148547418457a805103da2d8402882a3208a17fc2db86fd0df643045dd45b780a207a45ab42a380a207a45ab85b700a20a8c5d48131167e1bec5dd84f789f613da151c0510bc60a8c0998131164e2c8437886fb1661178e2eb870b0e121b522dbc05103d216dc37e8b6c8b6f073402881e907d2178402a8e7f0b6d13de38584f68b6f178478586fd0d0e2e6227bc5ff0dd501460288b428773011c7d941f78e1603aa028d06100a22bd2075c5fd09ee1baa028c1f701d601441f480531c1d01460288b5e832741142db83b880a307dc02881771cfa064c1ce85d9164516de2db8b6887732d741f8905b0c1d064e0288e7d01d61ddc3fb877d0e961de46d481f7039a3c640c983b907e20fbc5bf43b996b2178c3078053005a428c04184a316b9064e7d3840316b503ae0fb805101d60fc41f783e916be39f41dc819316b20e740bb8b238e1a150c29e853716b62da47068b1d8dee2daa1dccb5916ba39540258341066a0ee2075c1cd00a207dc58e80a58bc6014c0d582b102ea1c2c5ac8e7d16d2029437b8b6b16be1bb485a8b3516b5029601683950ff21fec6d4874b21463cd40418b23008e0a6c08380eb000a02940a08b0a9cfb1c2c3849106963b07dc02881cd0e1a150c385853d0a6e1c240bb839d0bb20abc7068b6b0dee441c5b442af855e41142f1805316b62cd458e8b68966b1c242db86f70c1e2dac5af86870bee2d943958e7d0b162d7258ec5d90e161c24234c29d0da90abe82280530fee38141578b650bf23b445ad42af9f5a2c743fb8e050bb20e742f1805303560ac423482410e1a150c29e853702ee203c59a82af02222dac8448e0d16b524c63a48e051262139c3775107853a2b5a404c3930de50ee640483b9047507de02881f716c12d1638586eb0dda139c1588e8680a301448308202960b0f74582405180a214f419d833f0a8205dc2e690ff168a184c2f882dd22721c24395872d02da049a881c70921a61cac2c88b9a968b05dc2e690ff22062d5c02890610e1a1c2c82285b116b62d141f1910716d60cfc19d82dd2222450430e88baa283434c5a45139a1a61422888c2b51139441e5a283e3039a1c2c37586ed09ce13ec1588b491d0f3c0c4984b45839a1c2c5a285ed220e2e3c37586ed09ce13ec15890c31d2a3a1c8445107968a0cec19f86d9056a0b7444e5103a0c22bd287fc70d0e160e7c8a250ed8bae42ca875c39f1c1943760138029160d43062ec90b38e161c243664e298be6080a5ccd0d316e12d1e38490b121092ce62fc904521652c062398b00966f0e7c386870b02ee16c42eb8b37168e1bd427b8b38968f1bf45dd4b398e1614f42a086ed0a192cde0988b3a96670fa41f78b7c960b3ebc80c4af387c23ebc57b43c982622bfa028c33f06760b6c83081cd0a7a150410190c115e6176c30985f30a2601448698baa80a3014419d833f05b62d5c5ad83c916660adc2748a7c879338a43be87bf07922cd2579c177067e0cec16d906104061734860870d0e1641142d8820316720e7c19f833b05b6437445d8af3166e2c145cc83e3171d2cde44e82b505762cda579caf3168e0f8c5a250dd8c3a434e384858f0e552ce619f833b05b62dc45a48b3905662272861cafd17260f8c5c250c18e164882859c47316fd42667d78b7ca10b1bec5b8506b96ae1bec5b5506183ea07e43848b6116ae1bf45b485d70df636ac5b5505b8d1a2d6c2fc8b64a08b1c343858177073a17642d85019972a2e1c1f18afe9e3316e42db8b8c896b10ec2de8f1909690236033803d03d60232635c49f0c7631aa1e4c05f09d20f22000c3df087616f41e2800107513e0619e8f80a0130d3c31e8c6a9fb304346fc82eb22850eae01685bd075506262e281889c47105c84c4225853a08923d4c7a90fe92a9615887771d29)) (q (ReplayFast.packedGroup 6 0xa8c10a85d700a23b040ec8247000201e40498497166202045ac843b16d207dc8d582cb163907de4e586f7084e07dc5b542a396b2024c0ec808100021b541238b610d1e16dc6d487f90ef907665b181d90126014484e8b59087a2c2a0ecc093092e2cc402889dd0daa091c000817716c22d8c0ec85d3042a2d0a000c00100a20a8c57c803d0112024c24b85430a7a42aa151caf5014b014401e8f488127024c1e48001014a2e540008b05172502961238b6101270004052809316fa2ce45c54093814a0f2415180930bc62c02049c00115f2024c5c942a3814a0f2400082a3172e2e4c34e86f0854702941e485dd010201441518e7d08e62edc15b868716d90ade38482b7169e076484b87f9174e36a420184f707550ade76082cb0dee2ee2151c0a50792191423984030c0a0204028833b067e2ddc0f084691b8e0a8c16d8b3d13720adc59b4645814a0f242398ba688d317f437d8bb8814b0f24302808100a2191436a80a523562d7c20189d2814b1b5432285dd0d121ebc3fb877701022bd42348b4303b202923d7c5dd01022bd4234877da12e2d0a36ac00116b5191600085e30c8a105c5c94645807a19cc02885430a7a466424a45e3807a01a420285e28bbb00045ad824716c211cc02883410676177436a80511686076457a84051cd117765ac8645073e020438685430a7a14dc0bb8b6516c617742e98f0b1c1a1a1c5b58af3168d191604080510ff236a45b1909d161600c485184370d461a4a234c05106820cec36a43c980022e441238b9d079200045c88247173a0e7c38685430e1614f429b870902ee175c706846917461bec5b743c997421bdc5d181f71735023e033808880030f245ac808f16621c3438581770efa00042e685ef0b6219145b1843b118d191638687090d2e199a000cb610efa023c1df85430a7a12340288e4f1686000402881d90c8a2bd2349c70d0e121a4a3bec3bf011e4c5a37ec543121919160318f728773016c768419f8bde4c5a000cb59011e2cc4028877d0c8a067c2e6877d0002023c598808100a205dc859870d0e161c245d086fd09b60ee44f1885f0c7616c430889e0833f1df40008035011e2cc404080510e12067c2eb87b10bc21ebc5d084db13c6275431d8f0e8f5f20546cc87ae8f632e745d8843b09b627520cfc77d011e2cc4028819f173a191621d89dc833f067c3be808f166201441e4843b0d1e27620cfc77d0b7a000401a808f01021c2c3848687033e17843078f0f0ff2136c6d488151001067e343877d0b7a000401a808f16620efc04080510e1605dc5ce843b139621741d484210f6200f43ff819f043219148828bae8efb00040478b3101021c3438587090efa2e7c2e986670d0e1a7c5ce85e11e1e136c400c6cd17411df6000808f1662020402890ed100220243be84db139a217c5b180510e1a1c2c3848177213a174c58985b10c22199a404c0fd066a14dc051814c9003023c59890ed00020144400843d13aa136c5b448018002023c59890ed0bc20204028877d09b6275478784a312111fd670e93168f5f17843478f0a8efb01445da909d162d1bf638489cd09ef1afc4e8400180020f260478b5c8773276c35f89d48003000421d843d00a203ae585909d16c50006075808f16620efc0408051139627540008fa507721082000c08f1662014438489db0d7e0002140c5430a7a42ac044400181d601440478b310e1202047e0870d05022ec42f08001176a42742e98667162e1a1c78840018b721784347860f0ff21fdc6d48e0500010a065bc805110ba1c34385833b067e05dc2e685b10bea17c416e8b5117760ad44dd40eb811e2cc40288b25050203ac4ea80510e12276c73e86bf165d0a06028843b087a2cac84e8b0681d7023c5988b2501d61c2c38486cd011e2c941df808100a21c3438583350e120cfc0bb8b2f055220040d0800f007a010c2d88af108422c1c3dc85ef165903ae02883350e120cfc2e985d724862cac597843b13aa276c36389ac811f1df404787af0dfa2d5a049c0511ef9023e04980eb17662e943d780510e160cec19f808f0b2a1bac37684fb16760b6c1408b3315fd0a060988b72811f024c0758bb30f5e2dcc5d2877d00a21c343858281008e1fd42ff84f71c4e2cec04783c88feb2dcc040805116961fd47be8afe8feb07545a285f7175e365c58f8131167613ec0778eca85032dcc5c386b900a21c343858335067e05dc1548b2903420a0426d800f007a26bc2d88aff0bfe07545a5477d81d61c2c384877d24662ec23bec7f50b7216d43be47f58f5e014440487f70eee38144cd90ed16f22e3449289ab16062e2459f87f516662d424d5c5e11f352026404899ba1da2ea2404c5e10f5e1c2c384923301022de4404892583c2075c5818b8f16a1202630786870de11ebe3d7858b10111ebe04983bf01020144385853d0a822e145d58e7d17521ebc5938b7f0b2a1bac71686ec8f5f0efc38585410a7a37245a487af1e6920064e889cd0d8e26aa1dcc03d05362b22049c0eb077e2bdc49283b9174a024c21143b9924a2bdc0758e7d082e0ee46e08afe87732bdc4cd8e7d01d62cd45cc805116fe174c2d9802d01022eb41dc8b3b10021eec6d483a9088205045894b35966a2bdc492899b1cfa13242f480eb0102383c5d88b291e6a1eb47028ef32111383e73e8b989337) (ReplayFast.packedGroup 6 0x1cf441b466f8d3e1fda2cfc54d0af11606007801d017220f42c08879186202a44634581873e00841d0848b0ac2067c47285810e4a1ec42cf8578880700841cf93170e12067c39584bf0976100c1578709116a21ac2d4859b0cde22bc3218b628d1312dc2574403911a2c14378888d0e1216a42cd8403097619a2201c6f1111a14dc1cf83a1073a119c5b18403086e0e745ac839f16c22d6c2de80010042005c2f08b4116ca00dc3448f91039a077c7118af48de3223437885a90e12166c3378b630d4a0e4c42c8417048d216600087092356081442c473d8a9a0d3c39e8716911b008498c486d868221b2431c3e507e2301a42eccbf03a6337a42cc85d10c6190c42c402180421266472819f8b1e067a15bccfb056e31d2010c021112a2234463869b0d320e7c1ce84991176108444b8079073a33dc674857d08821fac3aa80e9107912661cf839d093233d467483e119d9225e250883c912b1a74010488d80420e841ce888d0d324aaa446c4bb004112c6258899e910b0dac29448018b52166c400866a895f12bc47388750c7e230a404c5a30b360e7c00b800f073a2022439cf590af9217e193831d04450086010858f10bd21b6000823690bf1cac2f1856b0ada146401048098c4244ea201c3dd048e2c8c80c414b90121c243d840218042125c0cf88e5055e16a42d1859b0d0a11dc2f184030cce217c6c28149029615f46c6859e90bf067c472802108ee178c15785a90806166c33384970e621ec40b484890b3e15ec421c56510ad167e3f38d6f0b3e23c2244c00106820cd411b4403896e22ea0fbc0b70469008601085a30b52210c3424021833e16a42d1859b073e008400b839d0992107c20e862103e607ec342872b0bc615b424481f7024a41bc2018c9d190e4444649484987420e742ae80b708c1210e1cf83a10ae2035424648018ab619a22c0c581100120d60998c6e8b03127c2c048318692406a40ac71d1ada41da201c403112e043c42148098a8e3612400c8c1094220d23ffc7ff106a129c45947ff8956129441743ad875a127c49147f7873e0e743fb8c1907c21fe61f48c088fef0e7c1ce8d3f053a35423fac10f19791d2e1ee874a888f111c1c347b99fb61f9a3d8c54d0a96230a3d7c1011fb11df62ae8d84898f156c263474b8a3e0aba3a4c13d0ebe1e8c1c342ed85da348c60146fb8e3a043c8a146d5820e0532350c65b21f51a4e1b1814c8c8b0d2484a45dd86a21772176cbfd07d20fbc68a42bf84ce0bb437182be8bc71c242af8d848bbb09ac18582a88b6f0d24879458984d60c2c1b982da8b0312ac418453d8176054a151c109025a059c05d80e2833f0a8c0cf8588898f0e841ce903c854715642c4853d055e003c1d083a3003a0a8c2c086a1098e20bc45785450e120cd41a08001116a08dc43580b90c8602a458a42a38b1214f434d82a28b6b07e40d045898ad616242d687091b0916b60b7872c8b3f231c80888788a7b0e7c1ce84c909ef12f420e44c9855e22ea258c85701862212257c4af1182190c43944af8c7618f44364093812633ba1e4c5690a150eae1ba8e14855f003c1ee801701160abc1ce839f07924b34352839d073e0f241d592cc88d33b6426f4403821a044442443c9855e0f243528402831300dc0c44403873e0e746da43c9873a0e7c9878c1b0757166c2d190ac856f136c141888c855f0e7c1ce82af1816304c1ef8c16855f0e7c1ce82af07ce0fb46a042af873e0e746a283e31a9d0a3e2b2836f051d0a8e2b59090853b0fbc5fb428184d60d648004247802e003c045419f873e005c007839d0992107c0cf841c842b4afc41141f78b4616b437541d98af2158c46f419f8c3a02220c9c8471bf22252052c0392295024e68384e91919020e2ca859f0cd502061a7863d0a9a1c5a028c5cf0e363942014c62b2412199a013cf830003009c5ae8001009617646e94027814a009c0ec802716b605dc00085d9042a2d0c000904500a21dcc57a81770bb208543028247054614f41ce85370e1a150c706819f053a009c04984970bb60204029802901061d2c3fd8192833f009c0cf81d996422d6a0cfc02716b600042ec839d0e1a150c29e853702ee38348354027877e125c3868001073a1c2c2ec87f515ea0a8c0138687012602045b18693086e2d0c3438709095e03ae2b9872a804f00048228081004e03ac1518b61168638943de87cd09622d7c21b840f1b9503ae1df8497033e2bfa013c1d915ea18141df8001208a180c04980510ee6020402a824703ee0a041518083004e03aa151c09300a2037c07542818e922a9449841f7812601445a68b4f213a1ee458441d995ea2d0c02880010ee618141238055208a17dc1df8093010200a45b18b6b213a1bec5858b5701be386c15740298c0a00042ec80510052076484e8d1116561bec5bf8b7483b300042ec8051004e43745bf81d88127024c57a80a5892e0294000805100960a020eccb1316321bec588409383ee01e424b8001208a0a8c5908093084a0762049c5ef01250a8e0fb8079092e0004822860503b20f3421241f7800241140fb85fb03b20ff420785db00a21dcc04082a30d1e16d4123860f0fee38145ad8e2516850a8e00081d9081e2d82123c07906820cec98d91aa83ef00040ec83fd012507667d780008127125c98b40018daa091c5b081770daa))) (q (q (ReplayFast.packedGroup 6 0x16bc4e887090d9e233e4678b68866b274419a8709072646124e8c3911b1d273661b821b196d272e0bc817718522ef40e88c26919f272c44886c5119d272e36086bf111526e665b8cc903a22fe24d7cca717d6074465f49ad8cce49e2166cdcf0599267e174838a9337401441287452509255638483631b1d24c670182e092470cbc16d43a186f2082c12f835f068609c413983a1015602c401148f1835e377a44bc89717a632440998c6c912f225c5e3813118f5225e097812d17fd20f612f883d04b121b649188f1112e21b411991ac90db0dd41a8889710da35f48ee926e912f248c1ba886d1afa0d446c7820b126235a40cb8043112d24c6478892304660aac2e7837504160d4458786cc924721b46bf83751afa082c1a88d89046a06544918875019a2652492c0a7124d248e1a8820b046a0dd44368f8d0ba62c3c6c7885b1b6201b428b48f1841621b41a88375028245d41a14403880623c40ee8d7691e32f640f08ca690db0d4419f87090e16000415388f110da173c36648f186a20cfc00082a502820d4419f8001054a04141a8833f00020a940818351067e0004153870b0e1223c4366490d84be308406448f186ea0d4419f8001054e0d042a1859d22ba173c3a588f112be008c06680a091e300048d58205132d23ae2b683cb215d239e332912091cb0dac8bb848291bf084c7a848d9894e15f2073c75901cd23562b188ae91a3135408b850c919b00640098894918f159424148c386923fdc1c448c188560d8c2af86651b1602dc89190531b3922fe1e581c48743082c12c8d8d074208d245ec20b0156033481143f789d20fda39bd14302a9014e0878736805700ac0e88053213606aa118c22b04620d0a45dc5f10d6616c245ace911cbd22ce31585f90b6122c61a49300915f15242bc48ad876202cc23045b786923f4c6bc85b6913b01147b183bd0baa1c82007c00f1ae1225e0078fc4912b003c6d9488d801e313243ec00f227d14d6007853490f3003c9814875801e4682438c00f245d21be007915e90d7003c9734867801e45ea08ac00f02292176007895490b7003c7b34505801e141242cc00f146d215e00791048ec7003c3b14851801e3b3a424c00f1451211e007900a8193003c06441cb801e072a421c00f22d920f600790868c97003c3254837801e333a33cc00f0cf120be00790688fe7003c3f9482b801e41ca36ec00f0db920260078e2a9003003c70e45b1801e16c2011c00f00450596038816505aa36da2dac03d0b691ffe7468b5e8fef154479947b1807e0eda3becf5b05be070a3a5c00116822c2c10d8b628e7b00ec947808a8e73022c01d814c8de30cb43d046eb95fa0fc45cd46899dd21b42337c00116862d040e88af48bc70e4c39645a980d23ada2d1c5950dd5166e17c88148b0312ac39c4561801e08ec11b80951b85131e105837906850cce19e8333054912c60c0822089330c0418389a887473d8c93587208743003c2e99086873f002c730439d8d56497200bc017073a311421d8c40873b10fc2208d44802f3564625843d1a99003e24c800f002e22b2157c5730e65067e255931e802f067c47883070a9a4b4400b41f7829615f20cfc83d0bc615840a585790afa152c24b84ab11d6131c463414ba2261fc2010c6d921dd005e010839f074215e42be8561092e122a007c83d001e067c47283a1073a0e8c2a3854d0a9605a400b856d118e02dc42484b708ce147433282af1169005e2a3800f06a6067c4728021073e005c1d084951b0a052c6fd800103ed0e8e0b4819f11ca12c442185810fca35ac1d188568b03067c2bc88e48747067c47285650042003c6d880bb0a2e0d4c1cf83a302ae054c1b78109113a41d492c88df10ce15b42898309255a0b2c5ab44b1833e12c4472419386e6064a298c30b1bbd145e1ba8d9289931d642bb44af842a02020c9c30b1f2d00762b68512801f0d54257855f033e1c942d4859b099219ac39086b911ca22f42f185610326125c007801d017205342b6857b01fa14642c087e70fa2360c46a44c9895e178c0cf85310ada145c26444af833e23942578193092e1d2c2be87e71ade12fc43588b5243a22c2257c19f0e9623940c984970afa1f9c6b784af10ea21ac43786bf0d123822257c19f11ca064c24b857d0e961f9c6b785a90b3619a4007801d0b4620dc45a84b7095e02e461a88c28b4702041a78fd3119916062d4859b0cd6236445f88710c7e3402298c4b70325100e1c98cb117e6076c66f42b787260812123c6371b39076672e885d039e2f8a0c9c87900420e7c96e839d0b023d1c31b848f01760e8476e8193246e091c0cf88e511d61c9415b88510a9a0d3c84f81d8856f237c08788d1044d091e0cf88e5048e12ac41e424780420e7c1d0848b0b021a1c33780a3073a0e84298845f0282091c65681931012100c95b839d056e33a2201c3111cf20aaa123c637033e23940bf857d0fce1e1411041938b02100c0cf88e5048e19bc05185a3105e1ffc3be856102d2211c0c9819f0afa23920c9c7eb03261d548df887c832700843f287eb1ad61d540c9864101ca216c05d90468b471bc4123819f11ca168c2cd87ff0c3e1fda378c581048e19bc00b8eb68cdf0e841ce84611002118a123c58108061df42b083a1073a4aac31b88bb0e4a067c47286f1094e091c33746f19056) (ReplayFast.packedGroup 6 0x2fb2415d1eb1399201e31d8afe8fe715ac25c8eda83cb18ac0f2400d801a22ca1d0c00d074115860068560801f00340074763801a223229ac00d0a691b7600688788d9f00348dc4679801a21c2337c00d226919a600688668c9700348754115801a04522d8c00d10b5141600685048b5f003442c45ab801a215a2d2c00d0ec5167600688508b03003442440c9801a032219ac00d0c950b1e006883682fb003433c417b801a20ba0bcc00d0fe505de006882a8217003436e4023801a201a00dc00d0b610056011800d803607340bb8179001a0054044828b0b0205ec391800d002a006c0e680890b3a042a0bdc17d0036073419a8179001a0054044831b0cde0b1c0bd817106b644722cec3351d1d0b1e00d817d039a0cd418c417d80360c240068015003607340448a368217006c0bc817725b5006e0bb817b10ca042c1af823524f205f400d89ad0d3e232c925417d803605bc2ce85af02fa1b3c432810b0b56169433488a5110e2c141808b6919ca0c540b58af7105a21141bc887b253e0b1a334c17d160e2194085835f154a49e431b88ed0cd235e44494669a506382c2a9888882fb2194085817b02fa05dc6b483590c6e19a41738b09055a1ae4454838b0f4235bc70588ec9153219418888a896132194085817b240119a6432817b021636240a08668960f21940858b07135b16ac2ce835f016e26b2583c865021605ec0bb835f04692c163608886960719ac4e64b01820e204a57fc55311852bf62b28af091270e2c17c889295f3359c086917895ef0d7c6c74aa5816e19745524af38d82447a578c4ab20112b263af8f40954b05ec0bb835f047920e62a688c28037006c41c4a3782f205dc4d74a29831e43ea505c1b101a609724f1cec11a05276e2ad872093ab080c01e81fe93a30b541678342939f09c481548db80ea236a3cec6430f3927361b1926e845f08bc11482d69397002c003812885830b2416080fa933b162c20a851c92ab31f40968c0090bb0de442e4231800208c2456c55d1159166e1a2859a853b0fac14e48f1866e3e0246dc0011f0922ee0be88ba91a300ec7a148cf8ade2342466c00b119914c61b9853087730f941dc48438672210a2dac5cd0b6922de3289128916b00045a0474380721d0a44dc35f25291e1e1ad878690bb308442e4163a26e058a42cc56d10b122468968c108a6b215c29a47e1868a1f82445c34520e1220e2e38a0a85730bdc15c487785ee45ba423c5a5108d0a5e000829690d3034494348438682210a429c54913c9213e13986b6909b129c25589ce90833f0411c477b817615b491646a184162ba2223c4470af11a4e1b5899c8ceb1c2493845818b4a1674310437f86c21a8200dc70900360d846c7838f06fe006c1b0865b24f1007e1a2858080370cd433a800d003602e41bf801f0ef619640a484bb1e8e051c4aa81410b5e0dec18c869307451f7e00880a686ff0dfc0b8837f209625523bdc37f02e119d60068015003e022433a469382fa05dc76246758abe1a4c00f833506fe05e40bb877b02e225540b08865139642dc06c8be117b2073c33a477b866a0dfc7a589548ceb005400f8ebd0ef50dfe3ef895506fe0df41bc830706ca0e2c3cf87a31ad61d7c33a483f8a2a43d233ac5af0b4a1bb444d8853021a21340a888db0176228c45b8515097a17ae1e588b486ff25541bf837b0cea163c44185eb10a50dfe3ef838112aa05ac1bf47df8e4e22a23bdc31902bd19a60be817706b20a92317c30d11e10cb66d18ca4851b266c1928d9484f715946fc41ab8aca167a085c839003f275408581ab13b6007c43b827b05ce03f444d862f0f461d7c429810d027109ee0b5833502e2050405382e702f60e2c3d187a70ebe1f5407e82e7027a15f403c849701be238458581610519007e085889b065a1c240d5835d1b1e05f40bb82ad0d72276c4ea810b05ce0cd400680150036157c0a680b9101a1b8c00f816b02c2029c46d88eb0116004413d401f802a007c0b881230cd11aa647584d88cd3214c086858f19190cb60d5859d0b5e05f40bb86cd06b60ab213dc5a50b3a05e4006801502ee022c30f8200848b0d6c21c41ab8216275419a83148217275419a859d02f205ec2d7830d021621a444386a912aa229436786c1048a21ec12d827b02f605f40bb8b6903560cb213dc5ab0b3a422a122c70712aa0d2c2d5859d02f205ec0be81770412332465b8b6716d20d0c0a38143139a0cb463c8e010cd21a6413d88191a2609143cc46a9802a006c1bd837902e2211406b887b0b1e17ae0618c5a865b2734687410b839a2754186810b06f60cd40b589550e5d06ae0a3834282170b9c08581ab10ed0b1e0618c5e835725542ce85af0d9e06ac1638147119e363a163c36b058e22443ab888a858f0dac0bb88ed0d8227346b141ab92aa05ec0be8177107e210442786c107162da43d083431ade051c4e68e0082170b9c00a801b06ca0b14163837910ee438c06b879f0f4235ac0858c6110a6030c441410b86f2220c00a801b06f2035c1b282b102f2224c429813f0e3a030c4e88b1b18a6042c19685eb03561aa43bd87df0dc92786083843893ab27544edc3351151275618392f92496003400a808b08363372409c55f0d250e1e1c388130e05274644180150036035c7ef8838866b0e3c19a48898d82222219ac3350b3a)) (q (ReplayFast.packedGroup 6 0x22dc00d4abd8a92152c55e4b0981d201e400847b3952e24ec5848ac68bbf27dc00a42fb81620052134c2f9050e1b1408082fb09c609a413382890e0a47842ef86e59f3e1ecc3724b29820204e2593c6c5020243c2592c0a90c7e088a591c07f17e12c8635880f709b12c7e03e82fd0275079e180807d0c16247c0f382830e092c76330864f003526764ce925a962f0c340c5826b223a0ccc7fc9213041a040c00a42878d8a04041434a278b323c1a4bcc979118e289a57cc60b05fe1c12573c34f11b91d1e2b28747118d2b0e2558ac28b270bdc64a428d86d62be20d5cae7051a06ac2c98a07162614a43d08d6f06923f4c56a4ac58aa24a0a0d5c1ab051a2c5c5624b1b875e3d1a58cc70b1bc12c5e0b58b1306920e243d08d6f0972475c31b92830aa22b5258ac04703412b161468593158e2c4c2a98ac5223d2c4e1b5898895a70d6411d459382d606aa194c3290b2518e61948638800b0ca40024ac58d7e2b52381c6090e052a568678ffb1b89297603f9276935b1c2c2d8484580fe44aa26fc4bd084d0a360d5816f152d08761e78844814b029405c8e3d1e1906ae0d589ad12762b8454a80a714ba0be41468ad283572b9c0d5893b16262c540fb84a1043a468c563421d92762c5c24b8571158a2c643d087a70f0a1f446b787d5146a15742a692830c6e3d1c1d290c70146473435c842b0692082410e817f0aba153456a9005115e137c52f4b199bba28d2562cac512752c5e56292df140d137e293835b22e247cc26f4b15935a1cd2589c9ad152d243676e8511002109b6105835f06fa43f4587913302fa097c4868103232609b42a08bde962302dc8de4b0b88664642584c4a103ed2b162508ac6954b0c4488049ad82d206aa49ec4ab09422b12477c34d18d506ae0d5817091cb28d44728a96835706ac570893b014e29741c98f8e8e2345ac19986b90282498438848e9918e12ac82c41ab91d22b9c4c4893b0aca23bc4f3807d035629f40868df905e645520d5c8ef13ce01f42a68355061206ac3f387e91ade1d7c3d591c70276297c07e8109061609ac15492431b56064a477c5650a9a3f5c0d58a7d0fce0c3c6b787ab14be21b4503834f11ba2b52474cae7131228d42a6890512751ee62a687b90355239e19a888691c7040488b48dd9fa6368c45748d38416239a464c5731ded23161ed801309b122e6269916891571984390488f879610ac25b923490ab15bc25b842b11d6151445684d50b0120ee17c828c906715bc0bd81668f9317c41cdc59f0c410e5e1b1839b20a60e5c409476d815a02cc00a459f8b92171c4e6452f87ae07121fac72502e10e6e0248fa91ff627321ccceb111390e5e7b189cc872b3b3428943298eda0ca42a488d28653167c477852f073605a442a883b072a0e5c2b283990af20ca43f590810f8602ec1fa88b9079623ac4258b7a87370e6c45543f3893e4c7a1cdc307072a0e6c1f988e9107620cc35c87c911a520ce1b19207118a1f16250931e87e70fcc34387328a5f14bc46e459f8f8a167c42a8169161222aa3e2c3f31066029c44787c511910e661cd8399027e15947b248a189aa045c0818f248b3f15942cf479ba47210822cfc13f07320e6c383854d0f361f9c2cf47c58aa21f12196c54d065a1eaa297c52f11a5212e1b1855f113a204c02490b9077a17444e647dd868a040417c87488fb705a4399452f8a5e1f6c47783f311421f7442548a182d222843eec5630fba22ba450c3f3154a22823eec7e70fa226b23edc76d0ac6139c2a483630abe0fcc1ca839b073222bc28c87e50fce1f4426f84dd01fa1ae40a689cd1ec62e0c5c087dc8edb0fcc47144e38202138a297c3f307360e6409f8567021e24f43ed87d90eda0554194852f0a92238a4d6c395073626b21f9c58f07e52c1e75b8ebf10251d5e1eb808a87e71d5c1f988aa8eaf2c2c3ab88b90b2220ec03f84a9160d2c2e39488e889c71b1427143f38eae22e41f9872311de2c2655288d287e723a441d8609072a0e5c25483f2960f0e541cb8b06890b10ac2aa856b21c2035487288450d06121427f87ff0a892c1e60b8d4f1e523512582c44b1f7e10e23e2c395073640143638e12818b0edc1da800701890fce18383f31d121f1257fc6370d72273257bd0db22c6228a51bc1010e911f8608887e08eaf1d5c0b5885487670f2c0e291b5232e134c26a869b253a16ac1d985808eaf1d5c51b858f15ee23741e5839719dd1d5e3ab88ee95ef159c38e87670fb224f23abc16f11560dac183875711a52b2e1a49076954f0c1c3ab4aa5872a0e6c35f85511c264342089c6e306de044c37f4a378e4e22aa4d6c6bf0aa2137249ec39b072e043c27549259e86169248fc07d05fa04f2272c3511c41138e271852309c923b60a0928d020d232e0c7861904090a5e1148296916703240b348a9814e247a452c6b90e09224e053893c911b09ac186910b1ff20052444c26b1ffe0ab41868fc8910f082c1988271046e3634021801490f72a9c565487986121262438c18b23f1219e1df8865897238ca42dc64d0035216680287f71046149c3ea88ae90af01bc7174851807e104c73a46418e821e043aa860b00fa19041848feb0436079a424c39310d9211625c86d0906f272c73741d5924a293a0e8c1d51802074465d41d5839e07545ee482f9946076c666482d808e) (q (ReplayFast.packedGroup 6 0x19e40ca82ac83330d7c0a68537102609b44598a071afe06540cc82388eeb05742b9817100a2228408285a506721dd43974989951a2b445538ac08eeb22841af860d0eea08d2467c6bf09c12246269880490ff0f4430a841c8ff30d7c82988908933000490d440d8d4608ea1e1c417081a013214acc19053a1fe469f41999d364bea0aec0510ae605c44508199023a057414a872e847b1a14014823c852b204c082860d10120a5433a419981562b52028c573162615cc0b883c30332014459890e1093207dc2508a550f4f0be41c544998f421e9c6b787d5166615f41b484a114aa262456040519ce605c42b787090abe212c30684990a8a144c87c86e721b20dec369805108de167c50c8ac310fd1266306855f0e12147c29f84d309aa1b4c2cf8733097e328450c8ac30b0106662b9872f0ae605c41e190e106be1c242af860d20ba066486c837b01a22cdc02880b10636071c0a682db008e48aa0ccc5730c1a41742b790f9119e143428784d307ae1b4c58e8ab3033202c411c43c38ae6047c08e815b0f660f0c397815b0f66147c27c884b15861ccc25f879a878715cc39780b1062a0dfc3068ac31026417495e80471b760f0c51a84988f67047408b87b2966f160426a8ecd03891b5629984d50da92cd66ed803b08452cce51890d1147922ce1be88b29663292c5498aa1165f040442c4b1391822c2e96f873095cb04740ad817b15bf202478a4ad5816205ea503c20b140d2b0e0588abd8076204a559c107002a02ac4094a5f963a273211ec20f04790146306855f0e1215bc0ad8a5f09aa1514766846f0902144c28580510a3e449c3994a7d89a61ada52fc581146b1ccc519c65b144702c40c68238940f0d7c8f2437f84160df4306837f0cea3f0c08b90e093cf1d340e249b1a046005217dc0ab05f50dfe1af820b06f22c64399865b06fe27342eb86d2857b152415e499b84e219d2306c60d1399262694287a70faa266c2be84a115a125e61058234857b152c56041a7834e0af249ec335145214d248fc8090685226e11a82390b8e2f2a3d9c17b10122c2a1d9c4bf0765147666e8cdb00fa442428e478186663fa415542918316362411c871b22d5015e0d580570e4a079a146c013000e041a02bc1e702de24ec57187b3127606ac0f3805702de2b8c1c98813014614642be87eb0eaa03a40cdcc770266337202bc1e700ae05040b781ab0abe0a340cd871b0f0214647e0829083370a340f3839300ae05bc0d5891f1136066c28c929119ba341465792c904fe26c244dc1ab03ce015c1c9828d139a247c0a0816f0206041428c901f1135247e1ba835710da2392146c28d0356079c0b7814100ae1c6c28c8d9b20ca0a4696a8a06851b06ac0f3839300ae0dd40b7828d06ae0a44472891f035e24f410181fd0b3e011c0d1493da02600ec80e82da923f14643778cdd1a0a1be468348e5841623b407886748523079c0b785190356273431b839300ae0dd40a083570e1224ec0538103020a226c14883430422225449e891f11ca167404291fe923f15f43f58ae50e82247a49ece4d25d201948ff491f8dde34cc34a489b83ce0dd449d916b13ee167444a895f23fd1e06105889a80af079c1c781e7051a06ac49d878100ad239625584a715651e060b781410a3205bc57187810f6712ac5724781885615f467987e50fd612dc6b58741072e26246ce88c70c6e28cc7f88a22830b00640788fb880af015c0f3814102de0a3449d8ae30082061428c8abd0aee281c3f28d6b236625e202bc1e7028205bc146893b00ae00ec97f851923fd14866f9891e878707445f38c2b01b2315202bc1ab03ce23040b7828d12760f0c083801301de015a1e1c185014e010455e89890aee1f946b588c71469015e0d581e71182212c0b785191276061410c8141051a148408392a123fe3af402b808a830b2b0c49e8ade80af47fc1c983dd039a30cc6798c8d18b633ac66e8031080a106402b8cef19fe0f0c78485b90f76330c3b881eb030a32ba290c66922ea083433a428d82d2079a130c261217e27320f3c1ab0f661c8c0f38ae484d31e7c86d421d8d8a1c120f3c7b303ce2a5c0d588c102d60c1c4c48a07110a1e8c39f875f0f4a1d543d087d10f1e1e143cf8789068e2c4c215856b06c624ec21b85570e122b541348a5f1f9e45c429088e5043a028c14683431d2e081c14986370f010a364c484b906f2049c53e828d021a04ec06e8c8a843b3f3c2b5881313ee040c334859d0439239655a8a95101b028c42245218356230450389890f6615ac2ab87090856151426684b9127628d447280c30a42395c33990c5102640346e247818dba0f3434187f283cf2b9449d81ab0f662a5c597816b158e128c183838b0f4a1d543e1874116622ad425e8b3514be2b54183838b0f461cfc3af87a50f021e843c786c502020a1c40681e7166604e413286d913ce0de408481af05c92cd6183838b0f421e14251836302d61c2459983791afe09ac5038343068e081c5924b33931229f4093810d0b1e3262598c4a30c124ae403f884508820fe2597cae5158e2a5c3d98a35127605ac4c480c309460c1c8a8807f156a12f4596c58f19e51ece3d98ae28a0b10ac6fe8504965712fc71847b383561ccc3d9890d82e20e8e32c89cd06c6156c25d90c7085615c47a38dfd0baa16ac48683a2916f) (ReplayFast.packedGroup 6 0x21444e4b4988124c4a4adc5730a3e23842048085010e256c33c820d1b11256e36a801c90e32afc438895b09422df456044f5970215cc28f81490c3a008c3928b7309f213ec278808509ea05041a9889d85f6400c3388df1091e3db45a485aa89eb2e042b9851f0046052430e84f9172a13c20a4cb810ae6147c5c68149171206d4090808507a601da0a4cb810ae605247398b9082932e345c08b730292008a278d31d056d052627c84f109ea434c2b9851f071e0d4c0b48149113a106c0428db9068608a48fa848e913b0d4c075889d084218545b3848e971b2e045b9802321a615cc28f88e1081202140438b8d172e2e6e2b68b93091e3a4428986e916cd2e5e1a984fb02322d342988f01156610d411d8b590ccd2e365c085730a3e23842048b8d172315b42478e911d0a144a5c6cb810ae6147c0118b9511c12e065c08b8d016e197411c846311d63eba5c6cb9700462e041c78b73171a2e240da812105c21ba45cc4b8d972e2e045b98b8d00722e448d8808b00d2465a5c8cb8d00720194045861d0bd60f2c8fc881d08392e365c8861d26262e325cccb4905b609cc29a4b97804623845c0838f16e60d4c5c88085010e2e5c5a2833d1012046416f82db0dce1ba40f5833504712d1611a823b163220745a24b97972246c401188e117222e56042835302d236dc0a68b938796387a5c8cdcd19e52e3e9528b570a112e3620f8425008a2e2e30d83bc97130bec0a089cf8232273a5c3c50f0e5643e46c5491f831a247c77f8238970b36ec56f4b839c522b7a5c0cb69079605745c04b698ada123c246881708622da2427c6e7109d2b7e1018adf03f92e061d68cf296ff080c0fe85cd1e452df652a8b2f15a12da62fb8684912322442874a4989aa20245ab495b92b61d1c524482fa54622fa0e9ccaf1986074c67f41d799ba33fc0eb8cc283a32da40e8882e96f70f542f7923496f33e546624b7780da018c101491f831a07fa1bbc35306ee3d5c08b8277123d2dd61e588eb103a108a5b9c39300452dbe94d8faa96db2f4411c4a1b831645ac6c44a178b4e09dc1c7919c825715bc0b3811d0256080c509c1ff031a022a095c56f1c6e04ac28441c39b5a40a47f981c3206247624adc57d0fca35ac4ad85651bf2284c50b8b2f1435256e4ad895c96472c8c4e94b6b98ee33740978c8c96d307445f34435841e005421a80a083cb2d6411d81e50ccd2d9e836868496cb25443a389a496c738fc03583d70a1d2d7e11a8b5916fd2d6e95092ff020d2d6611d85d3046918b66fe862c967f041c59f918684db2c641364b4b96ae15b472f8b4b0ffe0d0a5abc54124be0d0a5a8c543246e1ffa050c01505f602823abc8bf0eae07124adc963165e256a5a7c4d324be467400d4b4d823220244e84b4ba4be142428683d71b71276625584a113b12d2630c92688a4304042908576968f0a346db4b458d46415419a4b43883a00fc2124b41a35e167259fc121023202ba59ec5ab07aa2b5259dc5f10d792ce61ac911a96670f2c8da4b3186ce25c2589c5ab21892c362ad86dc96170c0493e4ae59f5e08e256fc5cd0c3d2b5621584bb09152b4e30c86a69523134c29a4a49930a25a45978992876712fc1e5856d076605ec0658b0c948b00fc7614a3588fa13ba11ec6d30d5a1422057c23d015e00524d0c425083e22ce2e583bc9143083c11d415d82ba4562434c6a5198921562ae885490b301ac6db47f98aca43223d9ce910a2505762ae80b7085605723d3c76f2151193e3278fb513991836183860c8eeb048408c80148e8709ac18687428c1b0bdc1808a3e87e72a4452486bf14890dfe17b89b680a31e9c48c40238ae605c4011893900a224d42a58921261a15cc18383f312320dfc1a2891306d24a1422387a10a4e1f4459343f392420c1c2b9860d0d921b2c3ba83f312811dd6450856d0ae6004429a85ab15860f542c090d90f6616bc25f81988cc73ff409c46518b4209da2cbc047029914de0ad83b288c316542f883bd08450f0e49c89190202250c49c885912310ce613582e484db198c328801a847b2b7c00a41958a9a152449b4051918215cc58540238ae605c42b780511142008c05b91591f9e2b940ca816706723c5433483d70046456402880b7032a15cc0b8856f11423f3c572816706723c5433490d911660d7c11e818b04da147c04891d300ed09b6011819511d508f60b8856f02ce0ce411a419580a2008c7e7857302e222842c0415d88c2432c23240238ae605c402888a10ade0d7c0ae8023028202ac05888b3002a16042d283d721b20cdc0ca860d0d921b2c0cc8733097e16ac24741998a3e419c28588050e99065686c83d70ade066418c818b055a06543f19066833345f496184d30a25065686c83d70ade0ab415287e306323b84289808509a63a4443486cd097e165c62e404d8dd2180a011c15d0ae605c402888a10ade0d7c3ba8813029a14cc0cc8537017605842c080cb032a09b428f8e730786144c96e85f7047a19dc3fc833d055a008c026807901ce12844c48a8d111b0da451540e781ce15f23fcc35f161e460429a426d832a0d7c0a68533114215bc285850d117e0f543fc804d012222344d0826c8a6f15bc450819906be053440990d902ce0cdc19c902304da147c7398e1f12de12fc0148ad284db0d7c0a685331026142c28683d70fc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9431383ad0cca43546c5855b1e8e02d46ba4627809a0784313802307262132429c85316c92136048856d109a2a6443d48cba5fe0d4c407920b00d613949228e3f1fdd189e011804d03c202442b9839302b6189c43dc57313a601fc28f8c16853f0a7c2b9872b25be373214fc573004601340f080910e561f7c2b68393053e026454c884d9f2a393c0368e588c4f2a647ca922520cd0a7e1c9815b0ae6147c8a7422f8b32189a0f0c04d0122078204cc0991cee21ea0f0c04d004615cc1c9838f109a1c943ef81e1092e1a7411788691f2a0a7c5a3422f9cee08bc04c887b8af61f9c6b7887b205e268c3a3894e90f726643a38946845f3d5c86c89d3021215f43f4875f0f02228a0f0c573109a1f7c01187250ffe013447081e10942129c4e9822f0d3648e42f98ce323363e54311887b149a172436089b8845f0e4c2b68cc508063e540e18e91025608bc28941e1909a008c1c9804d19b6232c54c81e11f2a48e467a48cb809a15cc28f8b22909b15cc395884d1182439a426c04d0c4a008c1c9856d109a15cc438c51f19e521361d6884d16f21b420f0c1e117dd1e0617b8301134d16d671c8dbb0a5f17ec770419980d215b43ab84d3033105260c69210815f2d5c297404d815e05240318023071e0d4c2b9840525fe487c9508917248a38fc2b683cb16b2362411a81eb0b6a08c43c08b1915661cac19a85ab00991e064078b5710e11d662be875901c5158637482e08a6b37c429a41498ae6052496f8b8088c3134c3764149829202bc011838f16e60d4c23088cb0c3a2ddc15b820300021e0458081b716ea2c641a1833504e215823c0c0230292118430e82b7103a2dcc10180af16ee4bda230c573029202bc011838f16e60d4c230816925fe4a845488adf21a61cac3c08b130c2a2dd458c84e50c9e4a7a589cb7722022aca3c0c59f0f012b7e1e588bf0a1e1cac2a0884b255a108c4b982db0c36193c45d4a91a5424bfc035920b113f38fc6c48ab30e55227658c8b1d0e5511862b98149015e008c1c78b7306a6203c5be840508c2062c0fe806d12b5118623090d3079615b49508b5b0c2638fc0368b7703fa185430d8229169e0d0c438d29b0a25184e409872a88c30f2c45f850f219a1184101889d03f910160b48022812f15b4278840500da01ac5bb8b7f012e2b7a202c4f1170a39642fd8b7e82931ffc0578b7300460d4c2b9851f080a232c44f88711602184c0b4856d0fbe052429f84d316261b52309c18d056e05243098a90960301ac0ad8dfb248a274434f8202913f008c20285730a3e1ffc057838f16e60d4c407816911964a843ef852f169e2d5c3098b771bf514be2b6850d0a5e4a6c44f44058ae602bc5b980230e7a147c202816925421cac59f829116012cfe71f8b6300da1ba456f473d82d24bfa202c4f1101e143c86682030be22b7a0a4c56d038a14341ea86e70a6904ae0908b88815f2dcc0118573029204ac0578405167e456439e84c50e551cf605b8b810cba470439e4405825623ac2024b3f8cca48546c5838f016e4564148864f0472417459f818f169110160958573016e147c8ff40af825605240118573168a2e0c2628417080a021404380af02d245640818db7170d2e0e5a2812b0ae602dc5c0865d242a4704045828d22b12e06460872a968b04ac4758b4496fb001c0c6895a968b04ac0a484bb02562dcc2b984f10ada48345bf8e850bf62e140389066825705240118b730ae604ac1c7835316fa2e0420b8085010e2e245c186a3168a08e419e880903d6046416d4b8386a61cac40982911c821b543ab4b818a3e439c351869d1446022c70180690e9a1d5a5bec38f06a621c450986a30d4a232c2448a23040606dc0da8b4d171210345bac33d041e0b7c5a4c6e70035284e1a9856d0796284c8698415056e080c880818d031e06dc0da8b4d17121b54289872b0dce193c00d4a1387960e3c50986150c361cac3848b49041e13943274b498d0a006c2df86e7102d284e5ba82b690e3439c39286a511961f7c3388203036e14d4427c4d3109d04ae0a48573169204ac20b851e8257008c5b9814910e21a945a4869d071e12fc509856d0e9a04ac918850a942710140348dad14252d2643881490d3a1a945b98573040636b491f8b478ada12543a688171c6e142a438c5730292008c1c78b7309960f2c43890d3082e105415b82032202063439583770c9e31747708be921f21acc11889cc86ef0d4c0388dbb0b4241742fd837712de36e4118872090e315cc0a484cb079615b4011838f16e60d4c2048b4708320214043872b0e1221c40a084f516923a0c6dc84d50cea142411491f89693045c4048b8e90e30a444384b478ae605242658409079615b4011838f16e60d4c8ff81410e56212c21186150c3613d43278b4f003614243558e37214e27324adc2b703fa18546dd489d8c36062c5a7487182d22d1c40944098796143c45f8e850e9905262b98b81081205223c0c18f056d13d60c5878089e336b45c1440991d6147a0a4cb8100460e3c5b983530ae6147c0a4861d09ea21c420484f1010a2e2444e86e70dd20cd411c818f0a69227617082df03d648aa204c3d308122e24470487186a613e4090811909e22e2404388091b1223b48c680a089eb2e042b9851f02921874011872516e60d4c27a816910e2256c0a08b4909e2) (ReplayFast.packedGroup 6 0xc3c04c40af8ae6132c0148097036e008c1a980af1f42187c0c6c5c71c921cac77e8720815f1ffc0148097036a06dc0118353061e0dcc15b818f031a2d345ba88ab0686006c1388434812f008c014830f0ae607f4101818f031a02bc04b40f581ea1b9c00d8b1d114103d692e8f0110d102be18782030c2a026650981b8812f008c1b98d9105ba3c041708271025604844d84029880a008c1a98099254200a40368de9248a38fc4658dbb1b12168413b838f046100a620280992542008c1a9809700c6245c71f88cb1b12000407a92a30052105c1c780ae8053035c04e8353248a4a8497f9237156600a207ac0230132101448b80631c7e36241a988cb16e64914441856d254202ec026857309960ddc07a85a104ee08c44978365210223fa1bbc0d7013a008c1a988cb248a4a841ea85b5142e199a04bc40501322dcc0fe82030316025c30a8377082a13c22dac0010ada491458e871f24fd13c61e592a308c220ba1bbc40501322dcc02692a316b626e444b40f586a649147298e58812f101404c8b730ae6132c04b409996e615cc04c80f51b5a3db40f581f323ee48642ca8377059b15b4247896f0b7e3b8420b854305990dde033802306a6022c01c803b10262db207ac09906ee2dcc20280230ae602140438353071e13c420b841903fe00040c58a491cbe22fc4a580f5068608a430944f187961bf41e5808517262da40f0841b1b6e36e454c81fe8813167c30f43778ae6132c04c840506ee48c45c8437781322dcc1eb83d5011602c448f41b9879615b48d48b931d222d9a04cc4f1079615b45b9802306a615cc1c78b7d0132276424b910306ee10242da8415002606e415b8aa5020e063c5a7872b0a262dbc409437796fa0e3c1e5807112b61cac0c5837693b30f2c2b691a917263a444ec409980462dcc2788b7d071e0d4c0fe82030002063c0c58615169e2a4420a80990812397c72080f515333eac0a64a9180460d4c1c78b7303fa062c0c784f1040618545a7856d23522e4c5b34a4d99ca04cc63c44f196e615cc265856d09e236b470f8e91091e27668368c5c89e32dfc27849b99282127c49a49a3a2b202dc5af499998b603745f8494b810a105c6db875689e3132c278848e88c3118428748e787963b4c47384170a1d251e420862091cf15b47698f951295239631585ef0d2e1a12465cdfb1c7e08d2455c37316311b5628785091cc61b52429c56d09022d02139c1bb04e60d0a1d0c3ab03760e822b0c1bd0ac10136011804d0a6715cc202839310da22f429983cb1156214c39548ab879615b41ba820b06a612fc33f92dd246e36c428b8b510a7e034c1a182731b72232c359839490a70dd410583530e1219d42af88e5102602c4429856d06ea082c1a98b570a8a22ac06984810b3a239c28b48ab8ada36c41d5868325323acc2894533917a0e4c436837504160d4c3ff834311561cac33f8db10a2e034c139851f0a65239e92a88ca84e709cc0de88e6915721b445548cb9b722fa428948ab86a60dd410587ff0686239428f8813016214cc429c2710b3a0bec0dd83aa8a6715b45a58b570d6603d437683d50a15039e17b8b28816b143c4f382d10bfe47b204cc3cb0a6625bc7428e5e809b0264429804d0176125c073404d813202d442980230726013420b923c809b013405a809900460e4c4298573097e1cac1c788cb1156157c38483cb128e071428789e709a61ba48508e49139a2dd4755494780460d4c0958121128d165e09581210b2e2d324a3cf4523fd22ae2af8709097e15b40e188ab23d2331420a87c90b3e206c16648cb9eae436408e81c310f6331420a807d06123002073c07d01cd22ae25f81c30812105c20a8cc490f710647b981d890d32c7411d48538132125c026840510a521363a68e5e90830f442f8850e905333147ca84248f0317c475d88ab0c411d6633288411b1517de75e8f73055510367a191e904d6484a176c5cb103507861e585f6813302d4026802306a602640f082ed00c63ae47b98627068208d2176c02305da1c940f08099071e0e4c05a83cb009a23ac2478699081a3d5c55f8759094228ac482897e8efb25fc7eb8a768eb30c2466d42ed83c2026401180b5009a15cc176872b0e12189e031838f07260d4c75c86cf1ee60a7c20d823503b20cf43be45f797362e420f0c099009a17dc03187591d723dcc11c865d03c2189a3acc04d0c4e12ac4f646cf80c60e3c1e5829f1d723dcc599850f214208e2313c0990bee02ec03c80e68bef0264011838f016a0f2c02688eb091e0bb439286991cee10347ab81e116c910367828f871e850bb605a83cb1d22123c5c980990ada01342b98b670e5617dc2898ac31e850a7e0ad88ca8133026401183932479026601180b5079615b40268573053e1f7c04c84a113ba197444784890cee1a6c33d84210d9e1dcc2698eb1047102662b987df0e4a05a404c429f809a15cc39588c113b2008c0b4882916c9078625089dc816b008c02681e101221ffc2b9856d053e125c23782ed0e4a189426590d50ab6025405a91af0b0200540368393198a214a176c1e1053e11d424b8023009a02441a9857307261cac3ef86a305da491404c806d10d10bb62b9872b0d4a1a8c1c78393092e02ec1a9815b20ce489443489d300fe1d64051840d04720cf43b982db0f020bb214fc023053e)) (q (ReplayFast.packedGroup 6 0x18fc054885e84e715f43f5874100520f2c2b6854b04e6123647f899112b2075c31f80a902c319cc0b0446b82d20042139c37103c1083650e8fd712c900461068273002222344c4443586be268a050c809014110361af8b16850f0c1c14344038726100a106c43704190a8632b8ad284c30a8424c404380860982202c37309c90b3e167929887870dac598439d8052015a1c2c4011e510dde0318eb88683082c02e42d986f218ba0d0c489225d032e17b926480470d8432d87208023008c10680111b9a24d2008cf4f055e212c1b1855f002200a41e587090ada008c24b80cb06f643640d092490842187430b869b0d3e0c6c7758d650e420e7400d420d84e60834166854b0046128401487cf0a4a0d1c48742cd86d20dac4b2420d8046128413982cd00520ccc1068942859b0b3401184a104e60b64199c36912250b6613983070052152c01184a1121e0e2c1a387a10a4a1f4429380111232238c49c401180521c24065801106f6068486c42cd80460a7e25089b8851f15b43d9427384e62a3210ec301043909ce01184a11241078665e9081021202ec0f042318d322732107c10d0a920a3a011c0231e9d0836106890e804707dc01180cb21b22a3405d89fb25962482106c643107107961b4852883af18fc34841c3868e0e120e0d239168506e625f91a882c31f9c40187ea81032b3c0408ad0822f074479340cb8ae605c408b80290ae6058406580d1055e00443978e6d031f19a44094161822e063c1e58573055e12fc2478e1f0e5e19ec34c86770db9045e2b98171031e15cc3798029022e0abc39784bf0796056c0b0884b0342108434f81c28343157c1b1856d03a239b42c08813235e10c40c24117831e0f2c2b68573022e1cbc39984bf091e3a4434c81a10a25045e0c783cb0ae61bcc2b68029022e1ccc25f848f091a1a6433b843303721cba0ccc1a3008e010c409418f8ae605c41578573031e0704008872f0332034458341998a3e07440cc808a83a300e455e41c38ada157c4e6859f038614fc23f8b3b0a25070e2b68fdc83830c5430685731131068672189cc831f203c08e82af0ae6063c008872f01163bbc01c8812831f045c15785730de615b4014872f031e1a7435181a1038212520d0c56d0ae613fc2359306831f15cc157872f023a045c379856d005206840c7869b0d3e12440e0c433086206e610b8363139a3f0c73d41a19b5a36ec33d848e831f0c540c78149012237420c7c60d062a336a0a4c1ff1f12080a05ac20b04e500a60118533005101362f9850880531014011838f0726052405a80290e4a0d4c02681a1081a488c048856d079612fc5c98e911e8a144c03389730fc501362028023071e0e4c02680290e4a06540a480b5031e06860a480110051063e20685f700ce25cc48340b5804600a439283530726052405a869f2382050459c40b5831644040ff8067016a4b8490c826b17120a946c4820d0cd102d60c59101016a07fc03388950156286a0c6c51f1a090526026802300521c941e140f59a66357a05ac03b0666474204bc8ff012e0dc448940af807e0ef2014c0f50ae600a41e5872b031a02bc0338f5b038e022475c85fb001243541668d9f11ce035a057c18d0ae61cac38480f507960524011838f072600a41a980b5015e0a7c0368eeb1a8e071c20185950e7a0682057c1c30e120f2c1c7839306a6276420a8403015e063c00381c103720b4416b823116ea175c4e641b99dc2064c72481a0831f3d6c29781c6816b070c8e58eeb20fa01c405a418d8ae61cac384814901ea008c1c783930052063c0dc8f7d0836189c0c641b9804600a41c9838f0ae603d40a4872b031e1c240dc806310f61b3a0dcc02300520e4c1c7857301ea0524395818f07962da420c81d6831f1c241e5856d06a63314723818f082a48d424792dd0a7e0a7c3c08394831f33141e581d10b9a188442085f1053e21320c6c1e11f1607620a4c04d0052242a07ac04d0ae6008c1c980290c4a024428f91cb121502be7ca81c30b2e45fc2fd896e81333f5c48d40978ff223fa01ec2fb028240aa014c0290ae62e02014c02306a615cc202802906e60c3c01e8097013206dc0368de9113a491204cd2a125fe02640318917113d026609581fd0406063c0c586150036193c3954097880a00f4011835300520c3c1b9857309960eb43ff809700da37a446589d109ca07ac5ad8896812f00f4011835300520c3c1b984050ae6025c0318917015e38fc5ac86e901ea1caa04bc405007a4a8497f802300520c3c02681fd0406063c0c58d9105c201ac55983c2807b008c1a98029061e0dcc2b98097007a021c0428b89029206dc0f5823504720d045a6809916e905261a9830f06e602145c48087025605240c783cb031a1ba416e8f0104e226c20c6c56d025603d400d820f03c905260ff82391136185458e40af9e020b840a48e02807b025c011835300520c3c1b98573007a06dc0da81eb015e3adc0dc8b6c815f3adc11c80998cc21caa01ec5730996025c0118029061e0dcc04c818f007a04ac2d780af0dd224c2095c6e724b902be0118573012e15b426583530d0a18ac318820f047612341eb8eb68133132c1a9830f03fe02643748d911f42063204ccf0105c204ac11a4097804600a42b98097013202ba0dcc23504720cf45ba871b163a0b6453e4099836e) (ReplayFast.packedGroup 6 0x290c1808dbe80f71c240b48057041a152c2b1857909420cb43f4875f0fca35ac139830f00f625a4180857323f501ee1878573224a043c83a80bd018202ec1a08a1511020c0409d9153114601e403d80d901fa03fc5128cdb258a36fc3618005082a378c22a87bb19be33644d58cd684e7158c2bc87e51ad62544321867c842f0044106854b0ac615e43f38d6f0cd609cc10b432d8fd21d7c3f38d6f00fa193c2fb8309027605a40878990841b12842a58725065a147434881690a96049c34e831110da083234ec9511fae26fa348c5630af21f9c6b783550616149413581690cfa062c7f382a50d7203f40a08e931b121c4456e467d934a127c4a8451d865a158c2bc87e90ebe15cc03e8677061204ec0b4810f12e20c2c28e467782220852196c7250cd619dc542832d148519de2b185790fce35bc7eb821782d2085a335c5630af21f9c6b787e90ebe193c33387e51ad605a410b912520ea02ec1a08a3d065a2852333c9b5065a27ba321c64320e9193e03e830902d204ec08782168ba7152c00880570ba626e4331866712861c243274667864624e2331c169120d193e2b185790fca35ac0b488ff093e41d4489864381760e82318c81302d203f48a988fe8ba71c944a1832d123205a42e9461385722a1228ec3090a39174e47f8907093e149448944f5828213d2258c43f177d0a7e5418fd713210a162a5829f0759087e1a582fd030212c410f80a306560a122dfc1e113250836106849f12e2044437782f70b2f1b8c1c98c948a67264424f8a3a8a5f1a9c32d872e853f127c14f452d8222043c4b844fd92ea288454b849f86e21fd20a9d28902e103962cc8b028023054c2b9873301ca13f4183849f002243847968109126a2bdc55444fd82a60394546449f8ae6054c0b8421580fa0bcc09d415382d203944bf821501ca2b3c24f84ab0aca03942be87e51ad637e453b857d0fce35bc3f28d6b0fd61594014821501ca004450080810c82054c4ee449f81ca24d210ac16900520394500821512fe0d3c2b282a391ba2b020fbca6f1526039c52540e581ca12844dc849f01cb07dc15180e509f705a415742a38546127e25080e500223cb488c446d8ade03541ea8494854711b401480e5002205a44fd8a6f12420bdc2be87e90ebe198c53782f70afa1fa43af87eb0eaa02a42b7837d0546228c7968a8888f70bdc1a5826702024522236c0e525120042222c0bb20dd10a633e909285a736f400d40e58a5e0394299849e81cb14bc014854b0ae61f9c3f587c70eaa1d041698429094225640728990885323fc169c57302e20b4c25087e51ad615946fc87eb0e821d543f387c70a5e00a42a585730852165c07289f88853004401487e70aca1f946b580eb09421fac3a087550f8e152c2b9852d02a611b4072c0a90c7e11140728691085202ec33985be88db17dc4cb41538ada157c3848375061e06bc29e812b0dd2184c0a9846d09fa3b94335859f0ba607fa236c6e9035e017412e906f10863b1c09084fb0a0e174420e814882a714f40d7846d017611ec0a9825b02123fd2236c1af0ada0974837846d1be917de3f4873f0fd61d047f5860b061218dc2fb452d8ada157c3848375094215943f587550fce1f443e387e51ad6152c50780a921ee27b418781af0a7a04ac37486130c6e1114214852d0a8a2b6c2808b270b122992309c9cd1b7a042c00d859f0f250b4e2b981710a5e26e41aa801106ea03ac38487e51ad615946fc87eb0e8200a44a0891b121e18fc7f5890b061e06bc095853d0db21ba4309811902420b4c1a181cb0422167c00a81d10405184e0d787e90e7e162448c83010e021b1449c453d835e40dc16e81090a7a23c2297c52f0ae605c430987e71ade1c9401483ac8c2715cc30981708c4f0de471046138c4e128430946278e4a184c1aa80110fca35ac2b28df9005215cc31783930c4e09ac33f87df131618c48858e4d02322172318cebd248d18be54287ed13f1189e3f38d6f06ea15943f587550fca35ac2a585b5142243dc4f781af0cfe096c823833d0176489c16d46138e4a1f9c6b7802908d514be29787cf094215f224fc57d093e2642142c285102517de45289cc8be3000405a45d7868e28422dad0110f5627d22d7c5650f5d165e3f28d6b1bf22a0a299c5650a5f152c2bc4525861621b2272c169132513262648a5c812f09446b291308023025c51582bd012e139400844af895612ba272c935120a12360b4897e842b1c945684097891a086410a84a1012e152c008846b10461f5427284f182d223fa272c5650af1123610a84a10052243a10ac48d0052025c10a829e891b00440b4857d0fce35bc01480970a9612343a383ac891b15f43f38d6f0052025c235c9432022243a1d6c9932022256214fca3d202227c2139c5650a963f5c5428a4311de2a0a10bc9930f5625a20f0cfd71509075e08f89cf0b49025e0088725012e0eb42b984cb10e1058698281c4812f025c3928010812f0a7c01483cb0ada152c2be8097122628ec4f8863f01520584439409788d607842be87eb0e8200a41e5856d00220d5c384854b0ae609cc3a38371197a25044878097120e04240eb863f017619cc34a8ee10b7e279c302860b086210cc20b890b042e0c3c16b820284e71fac3a0848c83c315f43f387850052152c1398913147625944f881e10933))) (q (q (ReplayFast.packedGroup 6 0x99c37881c2844712442478433079e19a2110c4bd0a2a14aa10bc50b0a1e134c4028cfc842b0d8433085c90e4107de10583791335052e36082ff19c903961a08a070b3901461338367133e01443cf4081842a148c7eb405da6224944092402180420044563805d151a0af40a5405d804201740b482bd0ef90176008802103ee02042468ac70ac62b3c087805d057a2b04652849f099e1f9451587d709da1b6449a82d9095617dc4ee405d94aa0af4563810f0e120dcc2b18ca5093e089c3f287e9145602ec6b5875f074224d458f89dd061e06bc02e853d04ba084c7738f3701c902060088021158e07dc568854d194a1f9c6b78081140212342a68ca50fce35bc3f28d6b021e435c24f8227063a28ac05d87170c6e12241d041f7857a07da10ac36f0dc61bfa106d1ef042907de0088021158e32943f8874503ee436c54641f78e4a008400881f7158e2b4465287e71ade434456041f780422a34568816900220084563856312fe1fd418e82a283cb084400a41d38cd205320d3c111021e25aa0a5c563029615e208ac30d12e5033e1868ffe819301f477840c18222043c47b40bd86da0302055c6c524e9010e1c08f4e8043008418380210f8a00840088043015502d61a3834513e902ae2a580ab0702079c48d856305e215e422387e5063e01463ca82b8808700842a58011008601441ad80c91276158c2bc87e50fce1fc46b58d6f0e8a1c7447f846b0e12447410880b501790326021854b1276158c2bc87f10e8a243c0f2891280a30044010854b1276158c2bc87f10e8a0142021c54b06be24ec2b185790fce1fc43e88745008624e405880bda21e242a058c26b061a062c1528fe31fcd010e49d854b0ac615e43f28d6b0e3a1fc43a287e71ade02c41bc820b11fe24641a28043128619d4138910f1216281c06483408087493c38b8043128102c649d854b0ac615e43f8874512320ccc94240ab86ce246a021c6370085008601082af004224842a5801120be12842bb80ab016227ec05487eb0eaa2c22058c021015627ec525834b124212842a5801103ce417c2bb87eb0eaa43dc4e480bd0fd21d7c18080b11e9e19fc06a90e1208e04240fb40b18942152c2bb87eb0eaa27ec87b80a90fce1fa439f8785114e288410484c9044618dc4e686b90e021c1436f86db0c7102ae05e87090a96004401081e720be248425085770fd21cfc3f387d10ae60d8432d80cf1526146426789cd0d721b2c36480cb09c2137453780fd074e09ac6bf8813151213f405880ab06f64474206811510fa08a44e4861103a60a9476f87432581033e32d854b20be12842bb87e70fa2292c4e686b924ea2a4a05ec0110042079c49084a115420c8c54940b584d60c3488581151c9901ee6d081068087082c1bd835f1b1a122405580b5068609640678886804305a405e80430a96004402b8563034e12842bb87e90ebe1fac3aa807b042e03ac106831100421bbc14f8127044225c408886e30b2508862a58563094215dc3f387850fea3f5c193831d164a27e2010c3110e12152c2b184a10aee1f9c3e8878506aa09ac2028207004225644c88985015218fc110817f22d63f8c152402186e6152c2b184a10aee1f9c3c287e50fae35ac89287f5021e0c741398b25140a00844f84273821e0dcc2b1853315b60086010853c841b152c2b184a10aee1f9c3c289ed12a20e344cb40bd82d2004402b81a700f61c94250854b0ac615dc3f587550fd21d7c10b87e71ade1f946b583ad050a3f5c83a862f01763f844f787ed132d010e0088057034e01ec106827302d2152c25085630aee0cb43f4873f0ebe1f9c3e38785088a010c14f8127017a25644b880a90c7e032c43b84430442132439d44458a96158c25085770fce1e144fa8a6512d20e3624c87f480870dcc2a584a10ac615dc196838d0fd21d7c3f3878506021114021895901520d2c31f8b2510e6405482b82070ce6259405d825e80870c3c2a58563094215dc3f4875f0fce1e143f28d6b224a1fd40879153064e0c7409d80fd164a01e440989f100864102222c30f132214cc0879153035e04ec07e80791026010c0fe438d8a96158c25085770fce1e144f68997136a254431f80a906960e343fa42738022015c03d81a70e4a083210bd0f700fa2564184810f027508362b9872b0a96158c25085770fce35bc3f4875f0c9e199c0b4854b0ac612842bb87e71ade16d43f28d6b075a0a142df9075035e40fa0d3c07b121e004402b85630a96069c4dc89410aea18fc3f587411fd6242c10689190022015c2b189b90aea1f943eb8663127213c4087849f21de244c36c82d8841b069c4a0807b121e18fc4dc801100ae158c2a585750fd61d047f5890b0fd21d7c3f387850fca35ac3f6894306960c0431880a324a24c4480a891302d223fc483812520ea0c3c22241a780f6004402b85630a9615e43f38d6f0e4a11aa07fc7251285030617981a680f7004402b854b0ba6083403d80c101fe03ac0b483550d3a0c4410b40ff8022015c2b985250e5603fc1858355042f13d414840ff82d219f2060c07b0022015c2e9820d0942152c2b185790fd21d7c3f587410cee030454185f71fd618ec54240c18022015c2b185790ae614940b485330bee1caa03dc01100ae174c2a5821700f61bbc0b48127017a25a44b883010222165a05ec10f1fae) (ReplayFast.packedGroup 6 0x19a444a887504260944152810b04b2022c7e68bda84b315cc28c81270dde111c1018857012501de7e7855b093e09e4040920f04ba09643418681067a1b74085865f112a0aa42d880fd22d201dc03c80691d22125c2be87e90ebe14b409b407780ee0f3c5bf42918ae61cac2ad818f00ae1bbc24f81270a3209e4040837506a20e4c7e782f505223b0404942f5819a034c241429184ba09643418681067a1322125c1b10366092c9078499112a084c085418f84f202041a8818f0aba3f3c21580cd01a606fc33488750e121c2c38680010ffe0ab425b8c2505ea1b32125c37506a237a412b81b3161e237c125426f8a922b6a0f2c37506a20c2c97481e50c4d06fe2b6842b1681063e2b9872b0ab6118413c8081031e06fc249856d05220cca0dfc279010215cc24f818f241e3f3c18881bf112a23340d8825d04de3a0c03480850a3e15b410b426f91d62dfa0dfc5730e5609e404086cb0d9206fc7e8825d0366210a0dfc5730e561b2c13c80810d9216c20c7c5730e5609e4040837506a2063c4ed865f04de0e4c914418f8ae61cac230827901020dd41a886cb0d9206fc135830b241e1e1c0e5818f024215820dfc3930ae61cac36486cb04f202041ba8fcf0a0612bc2d88fd104ba06fc42145038ae61cac365827901020dd47e7871b183e0cf43c3924c89c30f9c6a944dd933233ca264c2e90db912be4ca833d04221e1c33c449f804213ec13c91a3010112667e7886a89270c34837448d8c2a186c00d4483831e21d43c344618e121caa223c1b30c2a080a216cb4322790cce21583328523156c384842b1b9e10b42a286830d02134c125cb0d0cbe006a123c4610a1508261088f14832b16642ca86f4832720d45ea40818022147419382af00420d442b184e7048e0dc408790d7093e1d9c6b585230fb21f9437f84eb0afa1b641df849701020dcc135830b032a064c29882a5073e01c40008125003221bc185826b06a2139c104881322b2202c7aa848e8413151c8ac82088103091c24f8549010229e2123c021048e1c942468ca50fce1f444c98563130a2374142834f01fa45644ac42478ae6091c387872a848f092c27385730a3200844c2899305220dcc135802106a2126446a87eb0e821d544c888ff09561324123424b930a158c46a84cf0fca1f5c2708970841305348be85a71ea5065607e83710ac6139c24f810f0a461cdc37f82e70db23e5c2498dde8023015c104851d064e00441254099885612ec2b68ad5218a0f54014c177218d00460088725064e0dc42b684bb085600a40ca8cbd2102042405d88eb0da21ffc04c81930aba140a014c01100521c941b885650906030c3b48d6b0f161f94482857d115e15342538a03155e111c72b424b802212bc1b8824b0a92065426e8524849700442ae802906e224148408cbd0176042447587ff049512be0088371095e152426e89390a4b15942418d6b0fca15f425384ab155913762b288eb0176055c6b587e50afa24e42558ada895f0044384855d00520dc44828cbd21020424125c5250131082628e8327055e0824157802912b20abc125436d8a1e1c4a125c24b069e0db447d87cf11b90db6008824b069e153425d836d130a1afc46e8fd30a4e207c2ae87d309ba0e9434c8f4686db00442b9919b111e487c3ef424b8e4a264a104c209005225644c98991095e23fa104c02912b2004421582090e1200a44c888ff095615f43f287eb0f121d543a0824711d6223c05d82510ce6092c202836d12e1091e1cb8977108a182405182470d2913b60618e56891b15342a4898287470f2c29588b308490c9e50a82af0a3a0084193896525be0e8c2b289f1069e12321d1c72514790c9e010832709da0e748ac8563074603f42bc87e50fce1fa43eb87d11ade1d7c29983a3021e1fd48a9831d0a961be48778a308a97360c38a8a2e8a67258c142895c89db13b42b2891313e228ec5788a3c8103043c04043a38a9a0e8a276c96311ea25842578952864f0c9c148d159016e0a443ac432792ca159419388af0afa24442558a2c864f0c9c2a48a30864f1fac193891313e228ec4d284ab0c810c9e3f387850fca1f5c6b589650aca0d44188853300ae043c86b84ed13e228c41938365063a43bc36c85311f2e06d40928e4b239e4084409453386221f946b5827b0fd61d543f387851f9e1c241a8853306ca0c7448989f11476287413584050a86152c4ed8b0d0d9618cc447924d101a28922a5c7090c6e193408590328a871ba40db85308a6735ac13d855b0e1232f48408109143a149605d835106e609ac20281930b1212643738503085a3924319880085230c4405b82908a3b0abc7a74463845608a423144ed946213b450e450f81fa471a27ec5a10f6909de35a827689eb07fc4ea92a889db133c270c1110dc613b2264c4b719e51286371891a855f05a41578169261912662a19216891b237451843a38a9228ba157c2af07460082235c3490bad11562a4893888a719748ef44478ce6223a222cf95038e01b4247444388a6305a206c07302490eb61988922874326cc13389bc871b167c40d43338a8a13fc368432d8d9222e2191c3070df506661b1855f202e0662137c33d04de20f217fc67f1ebd0ba638d9228857b251c31242a384ca455a14fc049001d0a1626788ce815302a43ce42738bde10220e1c36905d2)) (q (ReplayFast.packedGroup 6 0x8439281530856129c55d8497002219fc91b805706a22b720a9c725043e004401086a10e4a28441a581691326159456e857d0fd21cfc3f3878f06020044080821d0d8a0bd4144860513de05fc1878e5a81d7039c0108aa10ae62432073c0ff0042157400880e701d6125c25584a715de10ac55c8709115a01dc02b835115b503ae0758153043f2a1427285af15b9054e008802111a6054c02b8169043e25c44ac857d0fce1e3c23d8984843f15f401087090aba1f943f38d6b0fa209ec215856d07ee29e20a9c57d0fca35ac0a9827b043d054e1a88a7881d703ac0a9805702d20104008802111a6066411b89910aca15f43f28d6b025627b417a8ada846f054c02b81690082004401088d3033215cc11b83010afa17dc4a8830f035e33740fe81ff04df106c28f42378aca0104008802111a606642be87e51ad604ac2be87e90e7e1d7c3f387d100421c242ae83010bee279408086c5164e478409c8701099a274c08486d905d223aa0a9c57d0fd21d7c273801102a60c040b48991021e2c7c45189ed074a2ae20a9c57d0fd21cfc3af87eb0f86139c008815302d20c042fb839512a20e944bb421f8afa1f9c3e8821f02d2261210fc0410a9204040b4829082a715f43f4875f021e2c7c1a8857d09ce0104008802111a6066404089e481cf03fc0088a9f0956054c53788c912ea2a4c2be87e90ebe3ff40734153802215cc10f815300ad087e1a88a9281ff087c07f8920843f087c24b80210aba00444a189410e121294215892d115a09bc03b893a843f087c490891b02d223fc2d78938843f2484278826f008224844a18941073a24ec48781990aca0084008857d0fca1f9c3f48d6b0f0a1e3c39f812b121608dc10f426f86a224e2109c37906be082c58c9159016e08d45ac8001008e3684109412b8e4a0dd42ae830f035e07f40ff853d0256167c3748d9110861234209841904b618ac2bf423795fe2be2040c7eb0e821f946b5801106ea159418781af03fe14f43028f1f105501ce1af80728053082c1bc8b1902fa00a2039c8bd0cfe00a610583791632364c0de85f1066a08da00fc56d2336034c56a84bb0aba10ac5a891af07aa15143b684d300510046157801f010225a40088993165e261200fc01100e6007a04cc42b0ada2d4493f809880e701cc1938a3d165e28c2039c8c71ad61f94040807314b61ee456e40738aca22ba00fc0111272250c0408b2f12310046039801f13220dc41ce8011004210dc137801f12ca26144b48959095615f43f4873f0ebe1fac3a087e70fa21e3c080834b0d8a2c9c271847b0602181c8f0828909a21b9438043718082007c4c2835112d109be47f801f808209bc1b88021147628c425583270aca15242bd801f0fd21d7c17a81010f5e269450e830f0602478466d84b7144909be1b8846104de2412230c8e906e3244c010891906e211564a18b2f12710dc61b8893b0ada10ac2ad89390e12159445787e70fa20fde2a284cd164d0dc61b884550fe9007e19385650496007c51043a5861e06bc66d899d19b909b6105835304da366a1cac07f114618241fb8702837319fc0dc420d80ca049205ec20d01790db63718a6e86a3158c45785490d8a3b6493a43338c3a338a142c55105090c2e341846c83af0dec0eb424b86d6092a040c2790101004613c801084ef03e413b42ff839a20a217ac5490a410ba62b68394854f2cd408342a58d3e494a148c96924c6261212cc76d0bbd092e1b88a208107020c77f4227908618d2109c5b10b3a097a108c26b25860b620f2c67f246d078640b85fb2469063e35187208083127c2b98171008209e442480808083010401040738ae60fd2020c18f03c201cc13c808100820844185854d0aca15e413587e71ade15741a881e500ae1fd418e87170e2a18dc35c85dd054e05048d241e58a9a15942bc87e90ebe1f9c6b781e5140a237418e877b21010796185826b1f9e0d441a781e51fa61c4c4f2850f127108460f080410a9a3f5c2b28a7915ce27e2020c07304f202040f0849f11fe25641a789850422208c46e87d50082236433f888f12ed08464c2921d12b1078603982790102084439281e100ae084c2a48adc8427043c2b28579044e1f9456e80bb0fae133c27584bb05fd0786039821103c2159439282790102084c457857d126e129c557867f111d084e185826b1f9e1c941a887e90ebe28444a181e506da27ba0f0c72515ba152439281e0842301cc392849f13250796185826b1f9e1c941ba83510a8606bc16c8e4d02564b0c08c8775028205dc907874b03c906fe215859d07aa15b42d88494831f15cc24f817082b3067c47f410b9ada2212039c073004101de0df88ea80e7127c2b981710ae61cac2ad818f00ae118403b830b04d610ac24f80410a3209e4040837506a23f3c2028211021606bc16c81150db2042403980bb25d2094444a871b1e3e47f40ac826f044d05664c08d811b4a22ba039c279010206bc1ba811505b215cc202821104d60d4474b849f00ae0c2c020851904ba4ac47738f370b3222542ee866f00e6019407e814108ee2dfc8ff841f074a24e42a488af099e11a2085cfcf0ab60ba40ac87870d96493203bc573093e3f3c1c9872b08c209e404083750522092c24f8573031e049c377805705223f3c1c9872b08c209e4040837506a201dc06680d30932) (q (ReplayFast.packedGroup 6 0x1043f04051840e0a8428784af07ee029c25280510046138a150c14f02e2081e2e9839c827f0dbc09f8799040e403a147c06b1c95099697a84e10ae6304a118c5990b45075e7ae8cb083ab13f476441c78d361caa0e1c301061212520c7cd090d16342a075c555085603aa0c2cdef208505ee2f38ed482f3080410282cb2199047e6418cbb02622f7208ecd171a3e0f8c5ff40d186be2822011c5df02d216fc2b787330e321c241b1855f1096047c1e58f2d097e03440bc8023062a0c6c1bd861d084207442c081d7235e368421884810a5e44c2068c11d097e0f2c2af870902b63a04219817b03a21e6a011c35102d21ccc08f84bf1e5a0f2c1ee85df0e32212c02185bf09ce05e406880232492108430e81c716a6335c66c8b5502fe2fac65f8ce300fa39c479d8ca708f6125474381c30f4d008e0bc81690e661c642ef884b023e047425f8f2d0796157c1b187090b7e15bc0e8841b0b0244f426a91af05d210c4240802321f21aac1bd81d70da60a840c240238abe0d8c38480230332025c0ff82d723f105e60b48733023e12fc1e587190b7e436414791a921f208c208ec4bf0796157c1b1852b083a074430e8f45227a04748d8411f8a3e1c642af836302d21ccc02185bf03aa2734011818f0c8e1a6466e831506f64a2486c811f226246d458c83d502f1075628f85df0e32212c0b4804306a216fc38d905d03aa3464697826521f20c8408e832700fe2c1c600432182d2010c1a8856f21c2091c08b8dad18023eec03f852084cb157c38485df02d2010c1a890d9023e2cdc64981d11802255403f81410642110461e41d58b7e3ed428f85df0e32212c2af83630e1205a43998043062a0c6c1bd928921b2047c59b8a3303a244c458c8eab06860b0c2cf826520ce11d40f181d5095613ec1c58d87050d177e0b485df0de621522efc42b02d21ccc25d872f0cb20e5c8c5418d8a8619c40c645dd8caa2cf40bb45d78b7e127a2e9c72506e1173e1be89f7106516fe04083508b6b197c42d44f589ea3382140c30d050115d61b485748b5f0dac8e490d68b2f18848dd86248b2734ac2c98d3b0d1e34e22c9cd2b0b261a3469b45938d1634aa2c4cc67178a0fc4634457387ca306a270c3f109c10dfe183837e853b334c66a84e9190d0a562b98295053a218a2bfc0f7024915f637189be8af73474694843d187d15e627792ee8aef15dc18182f314d115de4e082f1137515d61b589448ae70a542b983ed07be30522b9cc0d07ce350a1acc30114f502c61ac80b08acb135408342699ad609a21b6c36d152d158e8968ae48ac3182c370910e8ab70be408086fa8a9b05a4249454b8aaa3d1a0c9c193192515260e6808102d20e9424f82fd0a96074489e85490a9a06641a08393125115361d5839324060d2a2a5c07d093e0bf41c98bea8a9307440474527872a0d04816837082af35ac293815680870c1c1808043094d12d6087849287430fb425a401180220e820eac01103a912d600884b48a8f00444c345438022295a29ec01113fd14ce0088bd68a6300448a344b3802212ca292c0111481148e0088a748a430044538451d802229b2287c01114fd140e0088a8089f7004455544f180222a3a272c01115b1138e0088ae089a3004457144c9802225ea257c011153512b60088a8a8957004454344a78022291a252c01114c1127e0088a62892b00444d9449380222532241c011137911ee00889c488ef00444f4446d802227aa234c01113bd118600889d688ab004425644438022287a1fbc01113190e96008898e873b0044575439580222b321b8c01115d90d46008893e8697004451c434180222832193c011156d0c860088aa28617004449342af8022293a148c2470cf646d2144cb6103be2bd2014c02924b20abc1af828880530d0404a835f05ea0a44514802885eb1cb40b7872a855f19fc92c42918cae00a2144c20b24ce363213dc44b00922a5212fc17d1086097a11bc70b0e1a006a10fc5cd211d084e1978f7e841f11fc27740f581ea1ae43f78d331ac1078e22181e31aae0fb46a541e387e20c820cfc011148e1b14547417f97d6336c06f8c2c82b3037462b415386be202417d8234825701cc33f84c101a6282c81340ff8aa23eda075c56b0a8902d65298a59074e2942053c0111125020600880a68087004445440418022078a010c0110e462a72008c021002201048d184fb0083010c02089690082010c008802101021a840758a5b016a152436b40eb808601044b480810aca004401086a1008601045258a5b13ea1c945738a66810302040218041002203ac010896914ca296c2558afd041e27d41098a4281d7010c0208918810315cc945808081cf10ac7564081808601040108011123225a45258a6514ce296c255856511a6066410788af148602042fb89b481031f946b5856500420044095808080870084021801101ce0e0407f404381ce010c22a82f902a6067c5978aee808705fc07382f9008605640088021008203aa0acc159132103ae94480ea82ff039c17c80570ac6054c96888ae82a72b6c0cf89388087039c0a7804282931a940a4401f8cfe007a07fd1a31e9d03ae2b7837d06c61c242ae842b10aa438418591af0a8a0e5c08e82c71f861db426991a70b9e072a073c0e701d605a459787b9130903ae0738b2f1525039e07f80e701d6) (ReplayFast.packedGroup 6 0xfa61ee84b287530f741d443c787ba0f1a1e2c3dd07890f061ee83c087cf0f7422a402587f200921f2c3ef00490f8e24e802487c312a401243df87da00921d3c3eb00490e861f48024864f0f9c012430587ca0092181c3e300490bc61f0802485d30f7c01242d587e20092136c609004909861828560849f0dd4136421f8ada1772104cfbf0ac505ee01683a080b301640bd41cb8bea087a0d1c5011641064e1749034831f0c0c17c82f1134d059613282950a2a0ed207cc5cd22c901fe105835306ea0d0a025c59104c9009e03f8024801f003c0b2804b0bb20d4401390e50779009e07c818f18ba17640c7881d02ca0d442b5804b1c6a3ebc1fe800f004e07a446d847d0a0a192c07a418f903a05941a8856b0bb2012c71a8faf07fa003c01381e90a22169c83686a901e603dc09740f9801e0594000804b0bb203e41de807508ba08241a880150ad642ec26b800d21c903e62ec804b077a17640258faf11b6003c07c8255049e01d40009121241e126472a40f987f60ef40c78192801f003c2ec804b0002059412b80f9049a20747cc86010346006a0c7ce3b074e063a0d1c59d09ae03ac1a840f9801e094c40e80010096176430084591d9a167426b80f90842072c1ad8e54801f3ebc1e5800e81370cb42da400f8002012c2ec88db004e3ebc0f4881d001e026c76683fd0a2201d40d180191e72136435680f483470054079812e81370fec1fe85110aaa116424386a7073a0c442c9400f9b5a3ebc1fe802703d2176428882d5258a012c2ec8001001e026c4e8826106be068a097c12f064d0b5612982d51b59108626b8487116d0e9e71d868d0d1e34320c9c6a721ca0e720acccdb02b22faa0b2c1651f5e0ff401381e919b905967d783fb07fa176428884dd03263ebc1fd802703d2176428888e102fe012c7d785d90a220ff401381e9258a0c440ad81651c8237a41304193809617641d383bc825f04bc0c943a780ea012c04a801500023ebc1fe802703d21764288845b028204bc0c9839981ee3b321c8c20f07b50e3e183891c86ff14b45e742738d2e09ca1bec0612105047601288790636024408e4369804a14246c8907886bb0a8c6bf8878864f25540c943218b2e078a188d2bb17e10c2e30085f505290c260fe8ea705c1078e0f1842700490bf624d8024825f04bc0988bc885e710fc8cf42e98aae16fa172c36b0e910b2e35f86c114b50abe250893a85470c241bf411d823a41245fd83e71a290996212826500490a862bd8c39087630ea0b3c84b02371c3c343802106f6059c00980070236169214ac421052a00920b3c42b0cb20d8c903855f0b7e1c240b3856f235e37f43b6918f0da5059e2df8363240e3ed482e870f0d0e00847648363240e0dec2af870924820a840b385451bfa136407980f9102645641a182e5049a3d4a150c53905421db40a08f1c854319642af853b08ce13141cb423fa0f20092103c3a70049074e1ad81d283c30e3c1c88342837f0c0421741a58982123a012c32702de2a240d28a2506d20c9c0df80251576201c55484b902ba2ac407f89fc804b24b40df8025060e0e2c3d08785064e155c25c842b03c20e5c22f41e18c6e069451283270cca27f41a3901501460e5c6e241bf864e2ae439181a5144a2aec5588369154d06960d281bf040e2ae20dfc1e1047e2aea0d2c32709720c9c0f08abb0aae1c240d28569085646bc1cb85451e8e3714269865f016606fc2da41e183c20dac5538ab083c30784193423f8e460c9a103c0251259069619381a502de2a220d2cab5034a2aec193864503c305ac4bb41a5956a0c9c0b5897706d60c1c191871d01fa35ac3cf892d21c627f43919159157200960128aa8830723cc48489010ab6240a0b6c2fd05e628fa094c12906060bf4253412988f60be424a402587021a1c39984a30b222cb2001c23f025237b492982c9047e04a46f681a504ca078c27f80030046398c01283b70aba039a012c6eb1749000e11f8ded034a099409484ff03c60b240018e63076e1ffc0754003847e37b40d2812903c60b2403881e1039207a40e68dbb0482053c06a816d090a162410388e10b9e000c012874f0ee244b418a827925aa060c6574207890a3efa0d2c2c9025201c40f081c9034a0c9c27f823f14e6081c1888a89156216dc55d85590e1224b476684dc840f05bc18a41a5859201c40f081c903d204a40d28e6302460a8400c832702de0c5435e8762834b06940b5830a834b0b240d2810902d205ac040820683c304a430085ff03c10a8609180f70a1215a4193423f859201c40f786bb047e04a4750892a840f1484255888b055d04a615082a3047e37b4718842705923ec403882070e120e4c094812713960c5407b835d01d63ef46fb420785420a8c11f8ded1c62109c2f182c91b5a37b477d87230ba20b246d68da7024e3dac8d191e7211a081a151c2a1047e0b246d682a3073a0d4409380d52346479c0b188e085470a841648e31047e37b421380710d0e0d4409481271ed603dc2b8839311c21cc438483630abe0e62150cded05920a8c165842505421bbc68342cb859207bc77142a39bda0b241ee826503de20da150cab50dc629ca12fc089012201a420e420786fa10a412f40cb8726336a028c0cb05460ae2010c35100a2081c1ce8021014f020424f402182e20084281802303ce))))) (q (q (q (ReplayFast.packedGroup 6 0x315a02ac16b0fb5004602a818902d605a4397816902d604a4055831b06a201f4008837b17d60bbc0e88924815705a40b5812908f6015c1c587a10fa2118424a80ab02d611a2008c16902d600443438021017a11ec24a846109060d9c0bd40bd82d6008c0b5801102d2015c1a88313025202f48f390e101aa3b8c0b1815e817b0d440c780c9094e147422182670179063e343802102120444870851d0a4a148c298817b8aa62bca064c68700421c3c094853102f61e8c3af80c8802305ac1a8839d0022128c1ca401182d205ac094831306a2004403e8cdb17d63df466e418982d6008a008c169025211ec241801107161e7c3ca816908f60d9c01182b900ad04b60c7812c83030d042368181093d02d61f083e3159d01661e380590742171c2c8858f1ab1016630d8e8d078e16442e683a1195a0d5c2e4861b0b9609f41e385c70a96167c30c80591ab609fc6a2872d0ffe062437c8d5d045e02d48b58404831318f431d86bf03110f1e30c859f0e550d5e02c83a10b8e172430c861b07ba1cac3998357078e34921eec05907420f721dfc21b140109f602c83a10c320e7413e83bf07bb1644692427d8c320e742e385c904fa29940c985ac84fb18642e485c70b9617341d0839d0b2232b42a5827f04fa2b3c6a48c7f0882050462343bf8b1e0e721d4c32f1fa90c0e1cf8e0285d7300468c83031a4107c675f8eb7087105b66a28c170606353a02cc1fb0742172c30d83bf19d233cc5ae83a90b0e0f741df83a10b9607ec30d8cf319d20ea40e685cd000a172467d85b30b8e07c4660858716ba05b462c8cf705d6016467c43dd946a146a1dfc393077d0f1e4ed84ca877f18641df859f0e690efe2c681fb0b96186430d82c90b221cca1d4cbef060633b21d0c3a10c32186c1d483b9959e0f8c4a043b58b1e33aa1d4c5c70b96125c30c83a10a960e721d0c61b07c20d4430d82fd07c2125c49a85cb0b8e152a1c1c06d03f90df61c1837d07be0e9c60143839a2e2ffc1f28d2686fb2fec16a8d1a86c3163c0f14329983a0c9c6aa4317883e2e2c13242f38ad23b044f183c885d732b46d78037181102ae2a780aa854315ec17982a085c7305c2588c1c85a31a6c31242c999d633cc1ef8bf084df009c09d41bf82e2037606e85bf03320e4c24f8341037e05041808c730493040427240dd82e20d2c4e683631b7a082c2df870906ea01fc06e86af145216c4874801a80f7082c1bc8d7f00f5083e21584b9246e428441f41d799fe33ac1788cee835b1744057417ba50a0e0c1a484a482f303dc741417586f2082c4af4173828204ba0b6c20f10ad04ce4e186bf138d04b60b689b705d626a2076cc6718ca0c1463440dd86c21c6c12440bf8be63a7a02cc1730bce016431487790efe0ca47ba405b9e060f1a02ac16b0b7d00b60348eb8803b17b41be4005995e00742c7817b000a105c01680810a320f9c01182b702e100d60bd8005082e2f6403e801d800a16341a840058b1e00147398caa800b146400e802d077e0a546548cad02f632c42738005039a0214043835100aa016c3dd8da91dae309c04a80150ada00d202dc5e1078100d626a817b005a32c42f083bf0b7222d43dd87bf1b521fec1ee868703ae1a3c2518cb31bfe00d463880ef0a264284395871f10a501561a8802d196217842dc817b18a20ee478987bb0f7e05046d487fb18e20f7401a84a31bfd0016273801d005a0efc14a8cb10bc232a4656805518a2016c1dc8e8b0f761f04613877f0072023c64f817506a20224177808100ca041c0e18c8118e2329c01a80ed062e001415880bf035901560bd84e7005a32c42f08377184e3b5c3d68e05078100760bd841117b2007465381310266320463885bf1ec100760bd841117b20ff46558055005a32c42f0851909ce0f1c3e0877f04de0374168820104ae3dbc0bc82c9061a32040968c710092159400e42d1805a393c64f828b1d2a0ac42df831681bb2f646568c5101ba0d42137c17b08222f641fe8cab00aa00b465885e109ce0f1c3de87cd195a3d741ce86a707d23d8c06f8c2682f700b465888b502f62f641d083e505aa32ac6548cad04de3204733893308e638642ca847108ea42f41da426f82f600b46588bd905aa32b41f28ca9074232ac45a826f089211442778f9284df00b4658817b17b20f94654844b085105ee7d3802d196232b41d38305195232ac70882e3196e1bdc65c402d884e32ac0168bd9083605ec65682e910a232a20bdc58d005a09bc5ec402d805a32b420a817b004e0d420bdc455005b163c2138cab064e10ec30a817b081e32a40168055073a0d4406e84a30102314416883c50f7636a41d485bd0b8232cc7528cb685a322d42f485e50bda32e465a8c9f04ae3dbc399868505a218cc0f0443b8b1e16fc1f3c1c31d5e329a0bdc42719560c9c2078ca90d0e18740bd8c5108b23e6c3de87cd07ce10ec34f8cb288b317942f68cb51c9e327a0bdc687064e015406e817b07d232cc3e586971c0a32d42f283c488ab163465644278b1e109a214c12d18e1109e203851e868b0d1451b4425992634842748d34884307bc0f8826487f7078c024812e84bf097c0f143f98c7e0fe204dc09b0dce16d21fcc2fd04da1a521f8c4d1074a4ad41a543ef9e060f121f6c567021e35ac3eb907509d602ec43343eb84da25021eec3dd0c1d) (ReplayFast.packedGroup 6 0x67c39385bf033200141c98169008209040df871b0c6e02ac392839d0abe0d5467285c301ba018c0e880c90112057c65f84f5082610642058cd701963f1c66c415f84ae07cc8f18417240903760b48727008209040df871b072633942df8199000a1c9406e8181056e06cc24f8409050631cc0a0817f082a337206ec00503fa0602020c0ab0e4e16fc0b480410e3603740cc8005068206041c9819f085e38fc031838281bb1c9c392839d02d202ac46085bf072a128c1aa80410e36491403592ff0abe1c240cf80cb1b7e11e42378545074a127c08780570aca13941c9810118e501062af83550e4205a439385bf008202ac950819f01ba057c0d4806d034601ac1c986610e4e16fc392870906aa06d40fe81930c4a0af40f08415045a05fa0dac5bf046608ac476881283470e4c97f8b77034506a695092ff1565068e7f68195880611b20afc04101ba05a439385bf0e4a0e4c33080ab2542157c38483551d96057c0a68e3f217e08b403681e103fa064c145846c832707f41cd83090ca1057e2df8b5a81bb05a439385bf01564a8497f8063156501060b480ab0e4e16fc02080631c7e0372020c16901564bfc39385bf008238f406e404187261c9439385bf033205a405587090cbe193489881e1008203765ad8812808310ac71f845708ba01ac037806d052a07f447283091176070c91a804119cd02ae3938169015603740af80c30749057e39385bf0726067c62b40ab8e4e05a41d280ab0cc21c9c2df819f0326030c0af41938726315a0afc7270e1215241a5846d117a36c403f83ab023609d42d8411b940e06c400a40ab8e4e16fc0cc86370e4a00140ca8193033e068c1c990250506046c05180ab02be439c20b84192409068e39385d6833f0c0424f419582d21c9c1d287270b7e06640028057093e060418082bf0a060c3c8fd419388561c6c393855f0e12039c2b688eb058e0e5c28f83d503ae09cc3a6418f89aa0f220c6c2fd07710626374929682f34b5400b8a0082cf189402c8d9082ab16d40c941498b1a0a52085c36b02160552071c59d1cae244a046c36f0ea500ee260814f02e21c9426083510976052401d8527069500ee0a7803b09820fd201dc4c1097e023404884bb06e216fc1a880270ce2082401d408d811a12fc2608351004e05240b3814f01c60d2c06186a306aa0c3c3528203036a1c940bc9245178105e626083510976149a071c4c10b7e127c2608351097e009c0a4834b0d0e008424b834d0e0e0c0428180c3021a099c1219292811b13041a88167029212fc0a7921f01c60d2c0618189011a05e40869231189d062626085d282f31304281808d8e1e0d542608351097612fc1b9830f0d46149c11d823914460cf40468e0305b5038e2608149097612fc051927b1d6e019403380690696059c0a484c106a212fc013814f092e14cc06180e30ea235ac1f88151021a140c1b9830f17321ba4833414982f2059c0a484bf012213041a8802720a1052633f84bf035e0c3c505814882f313042df81788077127c01d84e50d8e303a0bcc4c10d0e008438784bf0319059e2608ef681270434957403b89ca081c1ca4033806204a425e841d16863d0c89e919700ae024c0ca80ae805f04a425e8031168600bc7a1913d232e015c3778092805f33bc0188cff0bc204a425e841d02d615ac0e68085005e330c030803b078a1f043bf81a9048239640198e83024e05e472f805f904e2012019ccc3191a044415d80571a0e07143588804805f02140e685e103de07ac66e800500662dac64681412172017c6198d05078a00bc7038f9c806717840938db709ce31dc1e08e07006500ee03083ee80633cc41da8129081633bc0948167006200ea0b3c40b02de12f40b5856b05de059c39186110c2e1a6c91c8d6500c644f41bb818900363af47318245041a19c4427416782de059c2cf872c8313018c1bb8ebd048a0c6c5b5416785de102c0b58ea702ce015c0bdc20d0125059e25e883f1cbe17ac40b8f4309a64bfc2d89236807707ec66e40318252102c798855902de12f40b5856b006201940bd803b010e01640fc86150c3a08dc0b38125024e09c407b854508621cb41b188132622131c3428e5882cf08dc173855902de12f40b5856b02c6068c2a2843308621dd400d860d0d560aaa0b1ce5f0bd613542ce8b6310261cb201dc0650ab205bc7a2835b10f100c61738129081605bc25e8b6b007605046798c33087a00c40b381f303f218740b18cc282f700ec03290131b6e2344273887f05621dd40e6805903e607e411b8433000a15142e280370aca140413c81870ede1ddc7028e95078217a46654167811e44f42bb919724720b841188ea682c700141c791f1159d04a60948cff0b2233cc1d38305076a0e1467741299e6233ac0948cef05d21644679412980d23c5c75f809102d6022c75b81fb03e610e45b58331065e398c28382dc823730b40a08c7281933adc39c404382d21ccc0b48022804b136c01240238b7e127c0b880c9025213c40b884ad0a9e008c09485bf033e010c278810103ce1d7408d412985f20e2c3d1875f02e213940808023023705c400883510a3204f43978079004e059c8e140d59e624bf4057405585a20164791401182d616fc008816902d604a402a811b063619c42a18ce48193046c39740bd863602ae6168cdb01b6)) (q (ReplayFast.packedGroup 6 0x1564000860d16fe09748ed839905d5047e48c859b1241018e2b2850c806705046c6402f8042163c010802b01ca029c1af816b0066281c031802f1d060194077808b0872456425e83cb0196107430e872c81973d8c40e90fa805f018c0198a070eae1594010835f22b210e403180e504ee00f4034802e80c700841058033140e22f4015835f0ab2018c03480cb0116005419d83cd023e097476684d7029a0cd46b9414d94520b4a0a5cc971936136c637411f8416032c33f8d7280c70084072803306be018c0fa8979016e00ba031c021014e03940b580c880670084072856b06be15640488f45097a018c03486d100650326306813e80570084015816b01ca234c08f80a70262051474180c9139a03bc0e880650116164439190f902c503260108e8301de0c54064813106be10e485f803103fd0516010816b11a6047c064856903a2051408b8ee9042d05160e8808500422acc1e5818e819300842b481d1012247a4044851500d2091c420884b0191047e01080a7062a18340b580d983ce049c2968c88805704c4010802b01ca029c18a860d11a605ac2ac813f01b2047c10a8a0703fa0514010856906be390421c8233139a43e411e41458042063c083812e827f079c09386ef0849047e01087230ab2036410a814c81b3212c06c402b91a6212c010813f01ca029c18a860d02d608640a285db0b2a17cc2fe83d10406079c093858f025e2c546968811023e15f42dd8c95180a3344088802a828b008409f80e5014e0c541af872302d604c40a2839b140e22f41e78221002a049c37781731b1a2c7438d8df0818312840608c94828b008409884df027f008407280a7062a18344698723109604fc204837d0b1a34b41f58027180104fe010884b062a18342f9859106f90436341860281cb043409f81f701c904fe010810d03ee0de410588d30e460d7c2ac813f029610e406882fb1e8601ac131838d0289052e010810d027e234c391855911a2052c10a858f029b212c2c88320829704fc468810d11a60516010884b0b220d8209fc021014e0c6c086872305c21f2409f81d10b22163c1fd413f821a0d7c384807b00420434053831b03ee0d7c21c82fb02ea008409ac35f0872163c0b9410d86f2043417a41318b1e008205ac0b5031a24d2086c67f1b250366211823e8197429412d40c98b22097a055cdc50041012e010858f00960082053c16f004300841a840818c4a016430f407f821e3232036c005135e073c0ed8be0808707645e18cc48083078c7bd828a80532fc41938cee80471dcc41681e2804300a404080210302008404081c30046010401480aa80773e54775848e8043008c010830f007602042a18861093d00ee02080228053008c021804100fe4b7c01d80a709920324939881f0ebe008c0538043060200a409e8101130900ee040849f0042010c03f802300820204039834b00da0c3c061803b25be00a41b98353072a150c1808ce501962fac62b83e3010e0214950891702a62c6456b406d80da0e4c011406d80fe008c01080810386010c039834b005201b40618beb2446315a036c02301020104053854d019219c40a5402181b20e94011807f0d0e0084040849f0a06099c1a6802900da0434098875b049204d2098c10d0e0e008c121834b06ea04fa06cc1690047008c03fc07f008605c2064c04307ed02ce0f185c7064100a60b7802900fa02cc06c85bf019205a41cf849508d239040808c7681b300a40b48131024e03261c980b300f204bc0a080d9019104c60598079061e04c432980d9816601e40cd814501b20c42098c30f016601e4064813103220362098c30f016601e432940d9816600a41aa816903260a3c0a640c99b7e02cc0b7802900fa01040d581690262151c25a830f19b902ce0b780290a3101b618082f70a49011e102815902fe2ddc1198efb1c7d00a60b785bf005205bc02085430ce20e4c62f80d9186e05045264029805205bc0b48041017616fc0e1807d0926125423b84690202365480287f7064a055c40c402982de020401480790a3e01b4064855d008e050421584b7111e25b445689ad10a5011e2ae8355029a02cc02340c982de00a428f80c9097e18740b78079056e207450c40c982de01fe020872a80db05bc04080410ce2150c0b48b5b07262932023c55d00da456421584b7111e4a9c7b7839303f900a60b7807d08da05bc0408027019201fc03c8169061e00a40ca8047035e4bfc2b683cb0aca0582023c1fd0406011c7f24195861e066a014c07900fe0324013816f010201b4020816900524bfc1e58317097e1caa036c30f02d201b405b915916b6111c127406d8aba0d540b4830f032a273c0a6876d016601b481d8b76832b065402380010aca039a0cac30f03fa06bc5ad40c980f203220c9c07923fd01fe03c807f019303240a091fe80ff01fc064c079261101fe064802702de0f2c2b6808100f201041aa81690282051442c86d5117e3f2c29f854109aa134c6ed8b5b054e01fc20f83750c5a12fc74b85430a7a19b42468393038634f20afc0df1865037603c92c0819305bc03c8041004e12dc44781c724a502ae1c985430339010638481690e4e16fc055804104820dd40df871b0192198403f820b01a6037485f82fb04ea297c2d8825b036617d41bb819481bb16fc1aa881301e223b2064c7270b7e) (q (ReplayFast.packedGroup 6 0x3c2014035839a070c03a819d1df206040078f95085600bc1fe803509de066a0cec1cd038600bc038807503023c6c0988eb903c500d61448034801f070c007819c837706ec00281db03ba2fca0ddc1bb0009070e0958e4f025906fe00f83970e5906ee5f28bea836b0c1c2d741b3826205b620f816c836304c40f141a9a5fe26820d2c1e5101d05ee7bb817b035503160f180c504c9057e0af8cf280074b0400192c483472fc416a8cf2833f054c679419d831a4274055419b9c6204ac12b812c810317cc04041999bb20754722413982720c943b04191847210bc0c84177810a09920b7c17702dd064e11c8192832b00bc86386990259064e96a890e801700bc02290bb1ff6064c00580070af103c647280f0832711348964191854228020c7c43f077d063601780711e8d061e0388021085600bc277804581e203ac02283bb0b32165446241818be601c42158e9d07fe4aaa0bec31b06720c6205fc0bf19fd058e2f78080809701bc1c840298262054c02580291bde058a05fc3a719d5012e05f8153026204a489681e28053054c0988159148a012a00bc153026200a400b817d0f62012a014c02901db054c0988cf2805300a449a8153026206040ac803f030e036c77480ec830f310c1828c48830300a40a981311e62058a014c131005224d40a98131004e305a0becf311b96054c09882e302fa31146568d59043608e4013890e82fb0ca4193843f188505e61038d44807305b401c816d1dd204aa0b6c16d02f2302c1748c1282f305b419383df1a8105d644881c482e31ea40c3416f803605f4113416b9f760acc15a8c9c82d308e40bc40e5802e24d2026c04d010214fc5bd404d81ca02040b3804c82cb349468c83df1801058e6778cf305d233aa0acc1591a8a35041828d4a82b305646a782f11aad056617483a71aa500862a58020806300c40104129825200820abc3ed0041053610780208293385c01040eb81d600820a2c27b004104d654a8020825f2c14010412d8fe60082095c8650041048e1228020823b20fc010411b88720082083d0e5004103c6867802081df38d401040e58ad2008206cc5150041032e3918020819305ac01040a18e520082047c4c3004101ee260802080e312e401040678b0a0082031c5830041011e2ac8020807b155c010402f8aaa0082015c0210972155432f8b1a802700842ac816b04160d7c053802b005e004c0318f45007a10e48ac80d105f6011c1bc82710686150416088790042163c5b840478042072418981270b2a05cc2c683bd061500f60108013005e00ac053816b063604c401e8ec1025a04fa01ec35f041600f41bc8da1008d00f61af833f0676050401e4063851a0084015806700e2029c01781bb062604d2009c021005e00ac053835f0ab2004c21c915901a2023c031807b037601c418981730a2a16341db811c80f7008403182fb171213540e482f30b2a17d42c6816480c73b0403a8b888027004c023c35f041623b201ec20b068600044bc4013805e00ac1af800b0026135407880ef008e072403d8001007a25e2023c0210ad217fc3008512805f0084015835f041606bc017806317d21c2c359834304aa094c02390b50349011e01581b1035e00bc023806317d202845038107004200ac0d881af02d600bc023806306be2fa40508db709a61a84503882709821d5c0a081e31af625e2050c02106be082c21c82fb1ed24954283825504a60692031c021008e00bc391802b036206bc503816b0142018c06481b306be24f2064c02106be10e406582fa80c700842b48db700c50286010802f0e4600ac0d88a0706be03643388df105f62782023c021005e00ac0d780a706be05ac05080e512f207b40f481eb0b1e049c0f3860d01820324595804681cb0084015802f014205ac0d781270362029c1af82fb01ca046c18a8172823706bc09381b303d643ec19a84d704ea050407d40e580421c8c06580d983660cd487d81ed145200840be858b0d4d032e26b82750ce21ada050c1af0ddd022e01083cb09ed00ce25e8020805f008401581b1035e281c053835f041605ac3068315006600bc29f85410686094c05084d501b100be010816b014e00ac0d781b30362281c01786ef045e032c85a85150776022c040814881970084015820b06be00cc0d7816b014e281c0d881b3005e2fa4385834304a609543778569045e032c2858db702464564413848f097a07c41b440cb805606bc37780a700660c540d8835f0a0e046c0a9872d007a05144bc81cb03c500be01083150c1a0d7c06581271b6e15a421c915901ca142408d8591005d046e00783851d460812017c3cb005d039601085151c0613e42c68fbf01020a52065c0210ab203642b4850d0a26145404587ff01021514102842b09e620741be4033804200ac0d780a7062a18340d981b106be082c0b58337067e09dc16780331b4222f408d40338042281c1af816b0872456417d82750dda03642b4850d0b1a1454065802f811602041be402b806603940538315026200bc105802b025e4b14010816b01ca04ac6db412f86be04bc0a980231d3100ae053802b0e5900ce07280a7062a00bc01582030066187417a403381ca029c18a802f040600ac1af820b029a2dfc12d8d730d3e00ca0a9c59100410536010816b01ca04c401780a7062a04bc0fe91591b96) (ReplayFast.packedGroup 6 0xb40f18f7b0142032c000867f007a0c6c43c803b18c500f6031807b0246088c01e403b80f60c6c0cc8d2d180232ec6988c3d0b76077c02787fc805b0244011800f080201a475c80ab01420f2c0f382ef041a01ec6198cf319d601fc21e897e801f000433f807b001d008e050806300f6032c000867f0d3e008c91c92dd15aa00ec06680d3005a05b494081d3011100b603d83771e62074c18d88790321008e7bc83ff00f60b2434f83ff031a0f2c037807b02d21edc07c839f2581002e000867f00c601ec00586110be6024456a8def02d9002e000867f00f6002c2fe800f84ca123c21680908017028400880010cfe018c03d800b021a122c0de881706320a8c09f400b814200442ca85a100c601ec06580010cfe18041e683d507b202443ff81e3001e11fc02092f301ea002c18c400f80c601ec75a80c48003004400040038262305a000c06725be0284098800100f6003c34d806703c60824000807b001e018c34d826508fa3e540338699091200b40659253079e06ac03682ff063637942a28f3d000615fc0be40038752084c11281970a6a0bea000c0cb001e01d40508131010606ac036800106320a8c377812706fe01f40604001801e019c03a80a100f600b422281310196020c0d5806d00060004042400386be01ec18d800300ca008c08d406586663312001c07b0005000603d806301060f3c00084910866031c0338de5019606ac036800f044609ac0e982fb01f64b14162829725b50006033835f1bca01ec00792a11bf6202c71f823500ca0004011829b20723b32042c07b0352123a041c06300f60f2c59991a91cb20484407406d93920b34036826921ad01d6098807b00ea00b40078ea9059101d60988067001e01ec0f183b700f6012497f8efd01a100b6007807b0cf6020c03a802d07aa04c406240838cf61654007807b22e6492497f83bc80eb17cc24792ff1e5e06ca033c0a10196003c031807b00ce01d434f86990262078c2e8923b077a4bfc248407580ce04c4065800f00ea022403d8123010a04140818083134210341888cdd05362fc40af8192811301ec18d867110f233940bf8914810b048c08283a3010705141644075801e01ec8c4814100de4b0496282990bd63efc164406fa4a24c440a081252581019e0658067000e01b434989ef000e2a9c4f2406d930a253c4a48575154d019e00389c8801f04c400740658236048c18d83ac801f02840328091079e3ae475e807b2446003c09188790179003e0488065070a0f3c75c80ab00f63af47ca840b01ca242c091800e80cb488c048806505de01ec91c841d1d22018c857805b019605ec11880ae80cb0bbc048807b00ca083404483cb01b2070202dc0d9236100f60a08144804b021c04280148043032c01e8709068e00944a0830701920e2c47f879f0f421e943d1836b0f121e143a0873f00b60e5c13683f9070e1c1410e89350db21ae448c80eb00e2008478d832d02aa3f3c26a8637014602b442390151225016e384803300b223ac44780eb085602ec33984d5115a038a012c709043203241b1802501b200cc02c88eb111e03ac21580bb04a219cc26a88ad0b3a0b34294879f1ad61e2472b8965011a05441838a1d02123374161811c80b300cc06c884b0a5600c4045402581960d1c1cb8027004a2644183836b110a0b941a287a50f4603f453287550ebe048c049826f0146054c0988a83021203a40c480b501360082012c30707161e943d187c30ebe1cfc01383e104da04f4012870480971c2c26b80ea808b04c46464043821e042a020c39f024a03bc936403b9f9a3dec0b640378bda016a01ac81d035a08e200bc091006a07cc01b8163008200ec28b808324f6005a01dc03502ce058c01d809103e607ec181921f00ae0a7404f816b1439010601a8163025900ee048803500b207cc0fd8303007500de1818091006a01640f981fb006e00ee6c882e0806f024401a81f303f207ec0e68127191a079c0d3800519ba33bc6758cc30b8a0be401b8170806b054c0988158805b04c4132401d803a3a52001c1bb00da17d40e6802d007600d403a8ec106f2000c03384071bd639943ff82df00962fd2001c02d00da07340dd803b006a3b041bc804307fe01d4050869f000601cc0204043819a418a020c0470022010443c826b0f0e074a020c16503220f2c05c839f02e500d603681cd037600b401d869f1b7a17d424788d704a60934098816d0b96006c58c8143258900b634d81ba801f073418d804280170de40be4007806a00b4005806f020e001c1e7804101e60f6400783d7008903ce2e8800c808316641dd400b805a073401a83ff00160f3400780eb008203cc07b83fd03024b02020c071005a00d40e683ff00160ec41fe8003030233140208809086901060e6804080171ffc01680350856018c017819d09de002a0cec071039a00d401681810337068c67f418180d23be2016c03500e200bc0e68f1b005a060403881b0830307340c680350be63a7201ac1cd025a06040c68f4d00690606098812b039a3bd4038812d039a099434d82ec806b04ac038802f1e360ddc14a4003839a070c300819d0006003e11b83af0ffd000e0e681c3001e01d40ce8ef9076200d4075807103863e5403a825901e6000a007c00f039a070c0ce8f95037e066a007c1cd038601d40ce8ef90302)))) (q (q (ReplayFast.packedGroup 6 0x2449d8939099e032447f8011118201a44a1863702ae206456240119276159c0048043121d00260538920800b018c06c802f085623ac44783cb019246bc8ed81748003002400081310f0500060648019001200441a4800500ae04c400082e7061a205437781271e7e25c200dc30d19b9006600480110692001402b8019102a0324016896880330c1c00440118196001402b801114ce00242cd80c913250046004800500ae032c00083070192264c191836b21ae205407e8767063e11ac14087970c25002606580a11542004496f8011001209040028057014203241af892112ea2a3412591250aa61d943b387d11ade1e5c39f87ab1496006407e82851525006600880010316001402b80a1050201445374011814227ec00280570012032c050801101922a844ba834f224a1d946b78fd31525004605089208013028449080a11442002405089fb000a04c405080730dde0db46834009801219fc00c8063003e0044098821900f6029405091b315190066031801f0022021433f922d08562b5432a8649079a006c025806d0b3900260508a20800b018c00280230262007c03d83cb0522203c0d2867f0856013a002c063000200140db8023007a009400c8009008204c4023801f002201ec1e5800d00fa0184041803f02c210840f585d5003a0a9c5b5850101e900761ad8f2a800b008c01e8025012a0ac42738131003e004400081cd0796003403e8195103a00d40d6800500be30bc00e8c2880bf007c00081cd00f6017c01b8ced031e33c202fc07b1982063c663404f8262007c008807b083a022c1324025804a04c400f853701ad0106012801f0a7e027406b815b00dd00f600f803d09aa0464037403d800206bc01180250b3a04c400f8011000201ec004808703c6375410040258262007c008800100f60f4c0bb4023804606e400f4023819204c400f8011000201ec1e5800d00b601f4041807f029223ac5a18433004a1dd402f401f8142032c0118027007a181400f80c9130a01041b58307009e296c94287a30e7e1c1416580cb15b9013e00f8307019226141b5860500020d6c0658add06922b2c3a487a301fa1d7c39f80930e0a29e435c80ce8083007c549403d80f604c4076819b007a02fa01fc063046e49fc2d5403d80c601ec3d88385007e1a2200fc0cb00ca013c01e80230192029c023807b0082023c048921d103235ac3c490d70356007c04c8a210ce613b2048c065014e2a82047c04100ca029c03d815d13f501060328023014e2a34550820700820f8c1af80a913f5023600080b2811701ec06a408980020c8203bc02f00ed018606c83b2806f018401b408580f63bea03fc0330bd501f606c808a80eb00046f3406f81b222fa02dc03300b501b604788ac80d301c48eb406780e23bb2032c03d0046009c033806525be27cc3ee83890f4235bc8688a6680cb008c02780650186019c013803d00f61f7450a867f030a01a2032c023007a01b41f1806480db009c183915080cf0d6c03d8067025e01a609881290591019e033803d0002114c5538a1080cf008c1ad80410ffe013c01e80a70a521e7c3d28d6b0eaa435c0f380651f9e03ac09a84d300ea087c0c64065954e2b42027c03d0046009c0648985009e1f74034835b0082019c0324069954e259a033c0230192261403480670a521e943aa910d0ffe009c037806d00eb018c013807b0146117407080bb1042061c2d484dc80df018c01180c9130a01a403385290f4a1d54886802700da028c07080bb031a1a64826406d823603f4183874880d303244c2802300f60d7c020806516222ba47d7846280cf2a9c4ab4065954e25f2020c07b086e0f8c0978040809f03240538974808304c40bc403d814e032401e898512ea032400083c3059a264c1838c8510761b6416c8968807b0004053836b06de29bc12581af15262a84192831d06ca1afc7e9881f0ebe1e4401e8109022a2c2c525403d814e008c0138001027604dc173830101fa292c1ad82108047029c0648023007723fc1b589208047029c4908943004600ec8688938807720943a288b08047029c06488fd004623e2016c83b0b362612011caa71309005688a883080270c041ac810f063a04e2008c61d0001003e0a98d56801b00cc929400b825610ac038802f00c623ac1eb802707c2002c75b8afb235e1db2005c107025617e42158071005e11944b6800d046e134c073400182620044000867f002a002c86f8f731d720d7c4bc400b802a008c03d800f00160a94014400b801e000400a80a100c601ec065867f1b7a3bec0059239091605b48da80cd102e172c14f88bb0532004c1af92c280170284000867f00f62d441ae800b07fe0f2c311816521fa0c6a011c0010cfe018c03d8f710cba06341ff8ad4801f0054007869f0142000403980130632049c0b98f8c801f000433f807b001e3dc435381e300520f3c45e80131ec6010200ac00b00c6000403d8023001e00b40f1803b245a10ac06680d3003e0f6c1d883af002a012c0b7403b80f6008c01681e3000219fc031803b014a3efa01dc00113ee00b4011800f014200ec1e583d7008201ec18d88791a5a300416a8d24807700044fb807b004600b40f18f7b0142032c01d80d3008221e401e4041808e074a01ec1e700f60c6c0cc8d2d180232ec61e81df01be060a01dc07b0046) (ReplayFast.packedGroup 5 0xac537888900250026001814f0066002400780a7036a0064009ca931496040436280128033139c1cf812706b6048c02e82811e8600747de80190d9604c404440199e86006200ec28104d60ab4154909d04520b140d04019a5c23ef403a81b0801f06d4087800e802304c40a08c99006a308a007c0a702622a340188c98801303f4001810f09ce00cc0a78131001205041e78e4b001d002607e810f09ce00cc0a781410012003e6118c99004600d409b900720e900261cf90131341000e02b8003014e016400a4003808e015c053801701b20f2c01980070856223c004800500da005433980bb10a60d8c460824b0082000c183838b0f3e35ac0a88109023a0534161806702822daa001c24b056203641e589fb1442395c3c68cef0ed600dc0a88cc302120b5c08e4001801a010c0a78027001e013c02a812d0022139c0018f3102620002001c15300050046006800f00ae054c098804c801f010c1368131001d0036053800d0e1e0052006c0290096029c02881e7002e03641e58033005e00b40088141003201e4006816d0b9601241de807701e2223a00cc30700a50046053802f06d601440f3801100b61f74012801c8023029c017805103ce456400880210031012e053805103ce00bc07e804b22b2004400c80210059012e02881e70096016e06c83cb006601e40b6884b0021012e07e802f00a2079c0258025860e048c051838b0f4a1e8c3aa875f004a04ec05d810900b500a60538027005e0c1c0148053959204f2014c0fd0052012e00e8101005900a609180a3004e00bc183838b0f4a1d54014804b00720042028c1b5005d00e60988071072e02ac01c8117009e078a00bc7090029002e1ad8047028202dc2278f7b007a0ab2004c00b001100060008016809f0004040404d80020132025c0010169010e1f08008804f009c004404180c6025a01fc001144d00f603191708077018c6eb403581b60022018c4a3001100be0008a9e805b000456d402981d20022012c0e10011008e06f8008803f00044c8401d8002299200cc001141d0056000872c802300045774009814e24840008009126a250400a870f002224e200ac015126e004606488ff0702032401d8009060e24d42a78011003224ec08f88150e3a014c48583470eca0abc48787d1016100660008009060e250400c86b91286212c1c587a30e7e1c14302807d04d900660048943139a01640144011800200244a08381039a182c13086b902620004396819f19fe212c4e6849700620232004c0c91272004400483810076006448780011282002407f80211285006649c88c1128600241c0803b0aa2230c31b80688023)) (q (ReplayFast.packedGroup 3 0x1e8c39f875f0f421e3c3c28101050e087409e832b0d1e008c149400580121c2400280388013000406481e70dde049c4b881110dc6323a001c0c912ea00060068001001210ac00184e70066053c005800f1c960f3c0358148801f050407e810f002204c483a8c9918461d9c011904e8017029c00181b50016048c009400b8012029c2158003021e139c0238017001600ec022400b80060024053801701d613340898131028e456421581b5021e139c0a7800f00320ebc00583f31a09002e0a39159008e222401e82ad0552002c09381f501ba2f3200cc00709ce063401f84d901ee326c0a5813307e6033c535400fa2b2) (q (ReplayFast.packedGroup 1 0xc0988153000a33cc018897e800b000400f40038002000c00280c9130a0004064801f060e04c40cf88c1000e25644a88009003625a2004c3070716) (ReplayFast.packedGroup 0 0x29c00a80c90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31952 : (runProg 6 (evenMask 217) (s31952,get4 s31952 0) p31952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h60 h63 h64 h72 h76 h78 h80 h88 h103 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1038 u88 88),(R (R Z5480 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1848,(R Z6832 u44 44),Z1848,Z1848⟩,(R u113 Z2617 113)⟩,⟨⟨(R u12 Z161 12),(R (R Z4417 u63 63) u127 127),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1323,(R (R Z5701 u63 63) u127 127),Z1323,Z1323⟩,⟨(R u103 Z2019 103),(R (R Z7308 u24 24) u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u12 Z475 12),(R Z4786 u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z6016,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2231,(R (R (R Z7668 u24 24) u44 44) u88 88),Z2231,Z2231⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z894,(R Z5294 u106 106),Z894,Z894⟩,⟨Z1606,(R Z6541 u44 44),Z1606,Z1606⟩,(R u80 Z2470 80),Z3512⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1118 u24 24),(R (R Z5541 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1867,Z6912,Z1867,Z1867⟩,(R Z2676 u124 124)⟩,⟨⟨(R Z244 u77 77),Z4535,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1350,(R (R Z5752 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2045,Z7490,Z2045,Z2045⟩,Z2878⟩,⟨⟨Z558,(R (R (R Z4858 u63 63) u72 72) u127 127),Z558,Z558⟩,⟨(R u29 Z1470 29),Z6172,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),(R Z7698 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3209⟩,⟨⟨Z933,Z5335,Z933,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6620,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2512 113),Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4202,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,Z5593,Z1148,Z1148⟩,⟨Z1943,(R Z6994 u44 44),Z1943,Z1943⟩,Z2753⟩,⟨⟨Z305,Z4608,Z305,Z305⟩,⟨Z1388,(R (R (R Z5801 u63 63) u106 106) u127 127),Z1388,Z1388⟩,⟨(R u103 Z2064 103),(R (R Z7570 u24 24) u88 88),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R (R Z4900 u63 63) u72 72) u127 127),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1497 93),(R (R Z6356 u24 24) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R Z7734 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3335⟩,⟨⟨Z982,Z5364,Z982,Z982⟩,⟨(R Z1786 u39 39),(R (R Z6736 u24 24) u88 88),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u49 Z2530 49),Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4296,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),Z5645,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1972,(R (R Z7116 u24 24) u88 88),Z1972,Z1972⟩,Z2778⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4706 u63 63) u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1410,Z5855,Z1410,Z1410⟩,⟨(R Z2159 u44 44),(R (R Z7638 u24 24) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u60 Z3008 60)⟩,⟨⟨(R u80 Z758 80),Z5231,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1535 93),(R (R Z6472 u24 24) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2382,(R Z7821 u44 44),Z2382,Z2382⟩,Z3437⟩,⟨⟨Z1009,(R Z5399 u106 106),Z1009,Z1009⟩,⟨Z1821,(R (R Z6806 u24 24) u88 88),Z1821,Z1821⟩,(R u49 Z2578 49),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z5499,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,Z6840,Z1853,Z1853⟩,(R u60 Z2645 60)⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4434,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1333,(R (R Z5716 u63 63) u127 127),Z1333,Z1333⟩,⟨(R u103 Z2023 103),(R (R Z7332 u24 24) u88 88),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2841⟩,⟨⟨Z512,(R (R Z4792 u72 72) u106 106),Z512,Z512⟩,⟨(R u60 (R u12 Z1433 12) 60),Z6052,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2236,(R (R Z7673 u24 24) u88 88),Z2236,Z2236⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z908,(R (R Z5302 u63 63) u127 127),Z908,Z908⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6552,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u128 (R u80 Z2477 80) 128),Z3536⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3986 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,Z5554,Z1127,Z1127⟩,⟨Z1871,(R (R Z6959 u24 24) u88 88),Z1871,Z1871⟩,(R u49 Z2682 49)⟩,⟨⟨Z263,(R (R Z4550 u63 63) u127 127),Z263,Z263⟩,⟨Z1356,(R (R Z5760 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2049,(R (R Z7502 u24 24) u88 88),Z2049,Z2049⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z562 u76 76),(R Z4864 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1476 29),Z6212,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2303 45),Z7707,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 Z3310 128)⟩,⟨⟨Z959,Z5341,Z959,Z959⟩,⟨Z1735,(R Z6644 u44 44),Z1735,Z1735⟩,(R u113 Z2516 113),Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4232,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1169 u24 24),Z5606,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1951,(R Z7016 u44 44),Z1951,Z1951⟩,Z2763⟩,⟨⟨Z340,(R Z4655 u106 106),Z340,Z340⟩,⟨Z1394,Z5807,Z1394,Z1394⟩,⟨Z2073,(R (R Z7575 u24 24) u88 88),Z2073,Z2073⟩,Z2979⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z5197,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1504 29),(R Z6424 u44 44),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),Z7745,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3351⟩,⟨⟨Z986,(R (R Z5372 u63 63) u127 127),Z986,Z986⟩,⟨(R Z1791 u39 39),(R Z6757 u44 44),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2550 113),Z3677⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4326,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1261 29),Z5654,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1976,(R Z7152 u44 44),Z1976,Z1976⟩,Z2782⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4719 u63 63) u127 127),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1414,Z5864,Z1414,Z1414⟩,⟨Z2209,(R (R Z7644 u24 24) u88 88),Z2209,Z2209⟩,Z3045⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z5246 u63 63) u127 127),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1555 29),(R (R Z6484 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2409 109),Z3464⟩,⟨⟨Z1017,Z5410,Z1017,Z1017⟩,⟨Z1828,Z6812,Z1828,Z1828⟩,(R u49 Z2589 49),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),(R (R Z5508 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,Z6848,Z1859,Z1859⟩,Z2660⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4462,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1341,(R Z5736 u106 106),Z1341,Z1341⟩,⟨(R u103 Z2027 103),Z7345,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u12 Z522 12),(R (R Z4819 u72 72) u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1450,Z6060,Z1450,Z1450⟩,⟨Z2240,(R (R Z7680 u24 24) u88 88),Z2240,Z2240⟩,(R Z3179 u64 64)⟩,⟨⟨Z923,(R (R Z5309 u63 63) u127 127),Z923,Z923⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6572,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,(R u128 (R u80 Z2481 80) 128),Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4016 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1139,(R (R (R Z5571 u63 63) u106 106) u127 127),Z1139,Z1139⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6974 u24 24) u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u78 Z290 78),(R Z4564 u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1360,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1360,Z1360⟩,⟨(R Z2053 u39 39),(R (R Z7506 u24 24) u88 88),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u12 Z573 12),(R Z4872 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1485 93),Z6228,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R Z7714 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨Z968,Z5346,Z968,Z968⟩,⟨Z1751,Z6664,Z1751,Z1751⟩,(R u113 Z2521 113),Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4248,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1190,Z5615,Z1190,Z1190⟩,⟨Z1961,(R (R Z7083 u24 24) u88 88),Z1961,Z1961⟩,Z2770⟩,⟨⟨(R u103 Z344 103),(R Z4668 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1401,(R (R Z5816 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u45 Z2089 45),Z7586,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R Z745 u16 16),(R (R Z5207 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1527 93),Z6440,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),Z7770,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3392⟩,⟨⟨Z992,Z5380,Z992,Z992⟩,⟨Z1799,Z6770,Z1799,Z1799⟩,(R u113 Z2554 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4348,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),Z5667,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2008 103),(R (R Z7203 u24 24) u88 88),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2786⟩,⟨⟨(R u65 Z440 65),(R (R Z4732 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1419 12),Z5964,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2219,(R (R Z7655 u24 24) u88 88),Z2219,Z2219⟩,(R Z3049 u124 124)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5257 u63 63) u127 127),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1567 29),(R Z6508 u44 44),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u109 (R u103 Z2423 103) 109),Z3489⟩,⟨⟨Z1024,(R (R Z5430 u63 63) u127 127),Z1024,Z1024⟩,⟨Z1837,(R (R (R Z6822 u24 24) u44 44) u88 88),Z1837,Z1837⟩,(R u113 Z2603 113),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5527,Z1095,Z1095⟩,⟨Z1863,Z6857,Z1863,Z1863⟩,Z2667⟩,⟨⟨(R u65 Z227 65),Z4496,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1345,Z5743,Z1345,Z1345⟩,⟨Z2041,(R Z7370 u44 44),Z2041,Z2041⟩,(R u128 Z2868 128)⟩,⟨⟨Z554,(R (R (R Z4837 u63 63) u72 72) u127 127),Z554,Z554⟩,⟨(R (R Z1464 u76 76) u124 124),Z6096,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z7690 u44 44),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3183⟩,⟨⟨Z928,Z5327,Z928,Z928⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6596,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2508 113),Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4046 u63 63) u72 72) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1144 u88 88),(R (R Z5580 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1930,Z6982,Z1930,Z1930⟩,Z2744⟩,⟨⟨(R Z296 u72 72),(R (R Z4587 u63 63) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1374,(R (R Z5785 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u103 Z2058 103),(R (R Z7510 u24 24) u88 88),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2946⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R (R Z4888 u63 63) u72 72) u106 106) u127 127),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1490 93),(R Z6268 u44 44),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),Z7719,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3320⟩,⟨⟨Z972,Z5353,Z972,Z972⟩,⟨Z1761,Z6696,Z1761,Z1761⟩,(R u49 Z2525 49),Z3642⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4256,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),(R Z5636 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1967,(R (R Z7110 u24 24) u88 88),Z1967,Z1967⟩,Z2774⟩,⟨⟨Z354,Z4680,Z354,Z354⟩,⟨Z1406,(R (R (R Z5846 u63 63) u106 106) u127 127),Z1406,Z1406⟩,⟨(R Z2133 u106 106),(R (R Z7634 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2999⟩,⟨⟨Z750,(R (R Z5221 u63 63) u127 127),Z750,Z750⟩,⟨(R u93 Z1531 93),(R (R Z6456 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7798 u44 44),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3399⟩,⟨⟨Z999,Z5386,Z999,Z999⟩,⟨(R u103 Z1810 103),(R (R Z6794 u24 24) u88 88),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u113 Z2558 113),Z3719⟩⟩,⟨⟨⟨Z141,(R (R Z4368 u63 63) u127 127),Z141,Z141⟩,⟨Z1307,(R (R (R Z5692 u63 63) u106 106) u127 127),Z1307,Z1307⟩,⟨(R u103 Z2012 103),(R (R Z7235 u24 24) u88 88),(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2817⟩,⟨⟨(R u65 Z452 65),(R Z4773 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1425 12),Z5996,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2224,(R (R Z7663 u24 24) u88 88),Z2224,Z2224⟩,(R u60 Z3056 60)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5279,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z6524,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3500⟩,⟨⟨Z1031,(R (R Z5453 u63 63) u127 127),Z1031,Z1031⟩,⟨(R Z1844 u44 44),(R (R Z6826 u24 24) u88 88),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u113 Z2613 113),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3828,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1040 u88 88),(R Z5492 u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1849,Z6833,Z1849,Z1849⟩,Z2626⟩,⟨⟨Z164,(R (R Z4418 u63 63) u127 127),Z164,Z164⟩,⟨Z1327,(R (R Z5704 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u103 Z2020 103),(R Z7313 u44 44),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u103 Z2832 103)⟩,⟨⟨(R u78 Z491 78),(R Z4788 u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u12 Z1430 12),Z6020,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2232,(R (R (R Z7669 u24 24) u44 44) u88 88),Z2232,Z2232⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z904,(R Z5296 u106 106),Z904,Z904⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6543 u44 44),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u128 (R u80 Z2471 80) 128),Z3527⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1119 u24 24),Z5545,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1868,(R Z6925 u44 44),Z1868,Z1868⟩,(R Z2678 u124 124)⟩,⟨⟨Z247,Z4536,Z247,Z247⟩,⟨Z1353,Z5756,Z1353,Z1353⟩,⟨Z2046,(R Z7494 u44 44),Z2046,Z2046⟩,(R u128 Z2880 128)⟩,⟨⟨(R Z559 u76 76),(R Z4859 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z6188 u24 24) u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2298 45),Z7699,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u128 Z3304 128)⟩,⟨⟨Z934,Z5338,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6624,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2513 113),Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4208,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1160,(R (R Z5597 u63 63) u127 127),Z1160,Z1160⟩,⟨Z1947,(R Z7002 u44 44),Z1947,Z1947⟩,Z2754⟩,⟨⟨Z308,Z4616,Z308,Z308⟩,⟨Z1390,Z5802,Z1390,Z1390⟩,⟨Z2067,(R (R (R Z7571 u24 24) u44 44) u88 88),Z2067,Z2067⟩,(R u60 Z2961 60)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z6404 u24 24) u88 88),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2325 109),Z7735,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3337⟩,⟨⟨Z983,(R Z5366 u106 106),Z983,Z983⟩,⟨(R Z1787 u39 39),Z6737,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u49 Z2531 49),Z3656⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4308,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,(R (R Z5646 u63 63) u127 127),Z1200,Z1200⟩,⟨Z1973,(R Z7121 u44 44),Z1973,Z1973⟩,Z2779⟩,⟨⟨(R Z375 u16 16),(R (R Z4707 u63 63) u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1411,(R (R Z5856 u63 63) u127 127),Z1411,Z1411⟩,⟨(R Z2160 u44 44),(R (R Z7639 u24 24) u88 88),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u80 Z759 80),Z5233,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z6476 u24 24) u88 88),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2383 45),(R Z7830 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3460⟩,⟨⟨(R Z1010 u24 24),(R Z5401 u106 106),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1822,Z6807,Z1822,Z1822⟩,(R u49 Z2579 49),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3855,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z5501,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R Z6841 u44 44),Z1854,Z1854⟩,(R u60 Z2646 60)⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4442 u106 106),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1335,Z5720,Z1335,Z1335⟩,⟨(R u103 Z2024 103),(R (R Z7335 u24 24) u88 88),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2843⟩,⟨⟨(R u12 Z517 12),(R (R (R Z4798 u63 63) u72 72) u127 127),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1440,(R (R Z6056 u24 24) u88 88),Z1440,Z1440⟩,⟨Z2237,(R (R Z7674 u24 24) u88 88),Z2237,Z2237⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z920,Z5303,Z920,Z920⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6556,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u128 Z2478 128),Z3540⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3992 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,(R (R Z5558 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6964 u44 44),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u78 Z281 78),(R (R Z4551 u63 63) u127 127),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1357,(R Z5769 u106 106),Z1357,Z1357⟩,⟨Z2050,(R (R Z7503 u24 24) u88 88),Z2050,Z2050⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z563 u76 76),(R Z4866 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1477 29),Z6216,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2304 45),Z7708,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨Z960,Z5342,Z960,Z960⟩,⟨Z1736,(R Z6648 u44 44),Z1736,Z1736⟩,(R u113 Z2517 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4235,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1172 u24 24),(R (R Z5607 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1954,(R Z7017 u44 44),Z1954,Z1954⟩,Z2764⟩,⟨⟨(R u103 Z341 103),(R Z4656 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1395,Z5809,Z1395,Z1395⟩,⟨(R Z2082 u72 72),(R (R Z7576 u24 24) u88 88),(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2990⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z5198,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u29 Z1505 29),Z6428,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),(R Z7748 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3357⟩,⟨⟨Z988,Z5373,Z988,Z988⟩,⟨(R u103 Z1796 103),Z6766,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2551 113),Z3689⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4332,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),(R Z5656 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2004 103),(R Z7155 u44 44),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2783⟩,⟨⟨Z406,(R (R Z4720 u63 63) u127 127),Z406,Z406⟩,⟨(R u12 Z1416 12),(R (R Z5865 u63 63) u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2211 u44 44),(R (R (R Z7645 u24 24) u44 44) u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5247,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1556 29),(R (R Z6488 u24 24) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3465⟩,⟨⟨Z1018,(R (R Z5411 u63 63) u127 127),Z1018,Z1018⟩,⟨Z1830,(R (R Z6818 u24 24) u88 88),Z1830,Z1830⟩,(R u49 Z2590 49),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z5509,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,(R Z6849 u44 44),Z1860,Z1860⟩,Z2661⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4466 u63 63) u127 127),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1342,(R (R (R Z5737 u63 63) u106 106) u127 127),Z1342,Z1342⟩,⟨(R u103 Z2028 103),(R Z7346 u44 44),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z531,(R (R (R Z4825 u63 63) u72 72) u127 127),Z531,Z531⟩,⟨(R Z1460 u76 76),Z6080,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2241,(R (R Z7682 u24 24) u88 88),Z2241,Z2241⟩,(R Z3180 u64 64)⟩,⟨⟨Z924,(R (R Z5312 u63 63) u127 127),Z924,Z924⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z6576 u44 44),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R u49 Z2505 49),Z3569⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4031 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,Z5573,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z6975 u24 24) u44 44) u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u78 Z291 78),Z4576,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1368,Z5775,Z1368,Z1368⟩,⟨(R Z2055 u39 39),(R (R Z7507 u24 24) u88 88),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u12 Z579 12),(R Z4874 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1486 93),Z6244,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),(R Z7715 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z969,Z5347,Z969,Z969⟩,⟨Z1754,Z6668,Z1754,Z1754⟩,Z2522,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4250 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1191,Z5623,Z1191,Z1191⟩,⟨Z1962,(R (R Z7095 u24 24) u88 88),Z1962,Z1962⟩,Z2771⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4671 u63 63) u106 106) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1402,(R Z5838 u106 106),Z1402,Z1402⟩,⟨(R u109 Z2121 109),(R Z7598 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R Z746 u16 16),Z5208,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z6449 u24 24) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),(R Z7776 u44 44),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3393⟩,⟨⟨Z993,(R (R Z5381 u63 63) u127 127),Z993,Z993⟩,⟨Z1800,Z6771,Z1800,Z1800⟩,(R u113 Z2555 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4356,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2009 103),(R (R Z7227 u24 24) u88 88),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2787⟩,⟨⟨(R u65 Z441 65),(R Z4768 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1421 12),Z5980,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2220,(R (R (R Z7660 u24 24) u44 44) u88 88),Z2220,Z2220⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5263,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z6512,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2435,Z3495⟩,⟨⟨Z1025,Z5441,Z1025,Z1025⟩,⟨(R Z1839 u44 44),(R (R Z6823 u24 24) u88 88),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u113 Z2604 113),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5530,Z1114,Z1114⟩,⟨Z1864,(R Z6863 u44 44),Z1864,Z1864⟩,Z2670⟩,⟨⟨(R u65 Z232 65),(R (R Z4510 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1347,Z5745,Z1347,Z1347⟩,⟨Z2042,(R Z7380 u44 44),Z2042,Z2042⟩,(R u128 Z2871 128)⟩,⟨⟨Z555,(R (R (R Z4848 u63 63) u72 72) u127 127),Z555,Z555⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z6123 u24 24) u88 88),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z7691,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,(R u128 Z3195 128)⟩,⟨⟨Z930,Z5328,Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6604 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2509 113),Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4047 u63 63) u72 72) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1145 u88 88),(R (R Z5583 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1936,Z6984,Z1936,Z1936⟩,Z2748⟩,⟨⟨Z300,(R (R Z4588 u63 63) u127 127),Z300,Z300⟩,⟨Z1380,(R (R Z5788 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u103 Z2059 103),(R Z7515 u44 44),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u60 Z2949 60)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R Z4893 u63 63) u72 72) u127 127),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1492 93),Z6272,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z7723,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3328⟩,⟨⟨Z979,Z5354,Z979,Z979⟩,⟨(R Z1762 u106 106),Z6704,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u49 Z2526 49),Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4276,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),(R (R (R Z5637 u63 63) u106 106) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1968,(R (R (R Z7111 u24 24) u44 44) u88 88),Z1968,Z1968⟩,Z2775⟩,⟨⟨Z357,(R (R Z4690 u63 63) u127 127),Z357,Z357⟩,⟨Z1407,(R (R (R Z5849 u63 63) u106 106) u127 127),Z1407,Z1407⟩,⟨Z2156,(R (R Z7635 u24 24) u88 88),Z2156,Z2156⟩,(R u60 Z3002 60)⟩,⟨⟨(R u80 Z755 80),Z5222,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z6460 u24 24) u88 88),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2363 109),(R Z7800 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3432⟩,⟨⟨Z1003,Z5388,Z1003,Z1003⟩,⟨Z1815,Z6795,Z1815,Z1815⟩,Z2575,Z3724⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4378,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1315,Z5693,Z1315,Z1315⟩,⟨(R u103 Z2013 103),Z7240,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u103 Z2819 103)⟩,⟨⟨(R Z455 u77 77),(R (R Z4777 u72 72) u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u60 Z1426 60),Z6000,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2225,(R (R Z7664 u24 24) u88 88),Z2225,Z2225⟩,(R u60 Z3061 60)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5280,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),Z6535,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2459 u16 16) u64 64),Z3503⟩,⟨⟨Z1035,(R (R Z5463 u63 63) u127 127),Z1035,Z1035⟩,⟨Z1845,Z6829,Z1845,Z1845⟩,(R u113 Z2614 113),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1041 u88 88),(R (R (R Z5493 u63 63) u106 106) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1851,Z6837,Z1851,Z1851⟩,Z2628⟩,⟨⟨Z177,(R (R Z4420 u63 63) u127 127),Z177,Z177⟩,⟨Z1328,(R (R Z5707 u63 63) u127 127),Z1328,Z1328⟩,⟨(R u103 Z2021 103),Z7323,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2835 u127 127)⟩,⟨⟨(R u78 Z502 78),(R Z4789 u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u60 Z1431 60),Z6024,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2234,(R (R (R Z7670 u24 24) u44 44) u88 88),Z2234,Z2234⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z906,(R (R (R Z5297 u63 63) u106 106) u127 127),Z906,Z906⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6544 u44 44),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u128 Z2473 128),Z3528⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨Z1120,(R (R Z5550 u63 63) u127 127),Z1120,Z1120⟩,⟨Z1869,Z6927,Z1869,Z1869⟩,(R Z2679 u124 124)⟩,⟨⟨Z251,Z4546,Z251,Z251⟩,⟨Z1354,Z5757,Z1354,Z1354⟩,⟨Z2047,Z7495,Z2047,Z2047⟩,(R u128 Z2883 128)⟩,⟨⟨(R Z560 u76 76),(R (R Z4861 u72 72) u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1473 29),Z6204,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),(R Z7705 u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3305 128)⟩,⟨⟨Z936,(R (R Z5339 u63 63) u127 127),Z936,Z936⟩,⟨Z1712,(R Z6632 u44 44),Z1712,Z1712⟩,(R u113 Z2514 113),Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4210,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1166,(R Z5601 u106 106),Z1166,Z1166⟩,⟨Z1948,(R Z7009 u44 44),Z1948,Z1948⟩,Z2757⟩,⟨⟨(R Z324 u39 39),(R (R Z4619 u63 63) u127 127),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1392,Z5803,Z1392,Z1392⟩,⟨Z2068,(R (R Z7572 u24 24) u88 88),Z2068,Z2068⟩,(R u60 Z2962 60)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z5194,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1501 29),Z6412,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7741 u44 44),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3339⟩,⟨⟨Z984,Z5368,Z984,Z984⟩,⟨(R Z1788 u39 39),(R Z6741 u44 44),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2532 49),Z3660⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4310 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R (R Z5649 u63 63) u127 127),Z1254,Z1254⟩,⟨Z1974,(R Z7138 u44 44),Z1974,Z1974⟩,Z2780⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4708 u63 63) u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1412,(R (R Z5859 u63 63) u127 127),Z1412,Z1412⟩,⟨(R Z2162 u44 44),(R (R Z7640 u24 24) u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R Z3025 u63 63)⟩,⟨⟨Z767,(R (R Z5234 u63 63) u127 127),Z767,Z767⟩,⟨Z1553,(R (R Z6480 u24 24) u88 88),Z1553,Z1553⟩,(R u45 Z2386 45),Z3462⟩,⟨⟨(R Z1014 u24 24),(R (R (R Z5402 u63 63) u106 106) u127 127),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1824,Z6809,Z1824,Z1824⟩,(R u49 Z2587 49),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1855,Z6842,Z1855,Z1855⟩,(R u60 Z2648 60)⟩,⟨⟨(R Z190 u72 72),(R Z4444 u106 106),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1336,(R (R Z5724 u63 63) u127 127),Z1336,Z1336⟩,⟨(R u103 Z2025 103),(R (R (R Z7336 u24 24) u44 44) u88 88),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2846⟩,⟨⟨(R u12 Z518 12),(R Z4803 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1441,Z6057,Z1441,Z1441⟩,⟨Z2238,(R (R Z7678 u24 24) u88 88),Z2238,Z2238⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z921,Z5305,Z921,Z921⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6560,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u80 Z2479 80),Z3542⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4006 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1131,(R Z5568 u106 106),Z1131,Z1131⟩,⟨(R u109 Z1905 109),(R (R Z6971 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u78 Z282 78),(R (R Z4552 u63 63) u127 127),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1358,(R Z5770 u106 106),Z1358,Z1358⟩,⟨(R Z2051 u39 39),(R (R Z7504 u24 24) u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1483 29),Z6220,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2306 45),(R Z7712 u44 44),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨Z962,Z5343,Z962,Z962⟩,⟨Z1737,Z6656,Z1737,Z1737⟩,(R u113 Z2518 113),Z3632⟩⟩,⟨⟨⟨Z87,Z4236,Z87,Z87⟩,⟨Z1186,Z5608,Z1186,Z1186⟩,⟨Z1956,(R Z7019 u44 44),Z1956,Z1956⟩,Z2768⟩,⟨⟨(R u103 Z342 103),(R Z4660 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1396,(R (R Z5810 u63 63) u127 127),Z1396,Z1396⟩,⟨Z2083,(R Z7581 u44 44),Z2083,Z2083⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5203,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1507 29),Z6432,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),(R Z7749 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3359⟩,⟨⟨Z989,(R Z5375 u106 106),Z989,Z989⟩,⟨(R u103 Z1797 103),(R (R Z6767 u24 24) u88 88),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2552 113),Z3691⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4336,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),Z5658,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2006 103),Z7180,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2784⟩,⟨⟨(R u1 Z408 1),(R (R Z4730 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1417 60),(R (R Z5868 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2212 u44 44),(R (R Z7652 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u80 Z813 80),Z5248,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1564 29),Z6496,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3467⟩,⟨⟨Z1019,(R (R Z5414 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1831,(R (R Z6819 u24 24) u88 88),Z1831,Z1831⟩,(R u49 Z2591 49),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1088 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1861,Z6850,Z1861,Z1861⟩,Z2664⟩,⟨⟨(R u65 Z221 65),Z4476,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,Z5738,Z1343,Z1343⟩,⟨(R u103 Z2029 103),Z7351,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z550,(R (R Z4831 u72 72) u106 106),Z550,Z550⟩,⟨(R (R Z1462 u76 76) u124 124),Z6084,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2273,Z7688,Z2273,Z2273⟩,(R Z3181 u64 64)⟩,⟨⟨Z926,Z5322,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6580,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2506 113),Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4036 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1142 u88 88),(R (R Z5576 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1917 109),(R (R Z6977 u24 24) u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2731⟩,⟨⟨Z292,Z4584,Z292,Z292⟩,⟨Z1369,(R (R Z5778 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2056,(R (R Z7508 u24 24) u88 88),Z2056,Z2056⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z4875 u63 63) u72 72) u127 127),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z6248 u24 24) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),(R Z7716 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z970,(R (R Z5351 u63 63) u127 127),Z970,Z970⟩,⟨(R Z1759 u106 106),Z6680,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u49 Z2523 49),Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4251 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1192,(R (R Z5624 u63 63) u127 127),Z1192,Z1192⟩,⟨Z1963,(R Z7100 u44 44),Z1963,Z1963⟩,Z2772⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4672 u63 63) u106 106) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1403,(R (R (R Z5842 u63 63) u106 106) u127 127),Z1403,Z1403⟩,⟨(R u109 Z2122 109),(R Z7616 u44 44),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2997 u106 106)⟩,⟨⟨(R Z747 u16 16),Z5217,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z6451 u24 24) u88 88),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2357 109),(R Z7777 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3395⟩,⟨⟨Z997,(R Z5383 u106 106),Z997,Z997⟩,⟨(R u103 Z1808 103),(R Z6772 u44 44),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2556 113),Z3713⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4364,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),Z5675,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2010 103),(R (R Z7230 u24 24) u88 88),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2794⟩,⟨⟨(R u65 Z446 65),(R Z4770 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1422 60),(R (R Z5984 u24 24) u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2222,(R (R Z7661 u24 24) u88 88),Z2222,Z2222⟩,(R Z3051 u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5267 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z6516,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2456 u44 44) u64 64),Z3496⟩,⟨⟨Z1029,(R (R Z5442 u63 63) u127 127),Z1029,Z1029⟩,⟨(R Z1840 u44 44),(R (R Z6824 u24 24) u88 88),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u113 Z2605 113),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1116 u24 24),(R (R Z5531 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1865,(R Z6864 u44 44),Z1865,Z1865⟩,Z2673⟩,⟨⟨(R u65 Z233 65),(R (R Z4512 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1348,(R (R Z5746 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2043,(R Z7381 u44 44),Z2043,Z2043⟩,(R u128 Z2874 128)⟩,⟨⟨Z556,(R Z4850 u72 72),Z556,Z556⟩,⟨(R u29 Z1468 29),(R (R Z6124 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z7692,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u128 Z3196 128)⟩,⟨⟨Z931,Z5329,Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6608,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2510 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4048 u63 63) u72 72) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,(R (R Z5586 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1937,(R Z6985 u44 44),Z1937,Z1937⟩,Z2749⟩,⟨⟨Z302,(R Z4596 u106 106),Z302,Z302⟩,⟨Z1381,(R Z5796 u106 106),Z1381,Z1381⟩,⟨(R u103 Z2061 103),Z7516,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u60 Z2950 60)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4896 u72 72),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1493 93),Z6280,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z7724,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3331⟩,⟨⟨Z980,Z5358,Z980,Z980⟩,⟨(R Z1763 u106 106),(R (R Z6719 u24 24) u88 88),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u49 Z2528 49),Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4280,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1197 u88 88),Z5638,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,(R (R Z7112 u24 24) u88 88),Z1969,Z1969⟩,Z2776⟩,⟨⟨Z360,(R (R Z4691 u63 63) u127 127),Z360,Z360⟩,⟨Z1408,(R (R (R Z5852 u63 63) u106 106) u127 127),Z1408,Z1408⟩,⟨(R Z2157 u44 44),(R (R (R Z7636 u24 24) u44 44) u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u60 Z3003 60)⟩,⟨⟨(R u80 Z756 80),(R Z5228 u106 106),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1533 93),(R (R Z6464 u24 24) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7801 u44 44),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3433⟩,⟨⟨Z1004,(R (R Z5389 u63 63) u127 127),Z1004,Z1004⟩,⟨Z1818,(R Z6799 u44 44),Z1818,Z1818⟩,(R u49 Z2576 49),Z3733⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4384,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1321,(R (R Z5697 u63 63) u127 127),Z1321,Z1321⟩,⟨(R u103 Z2015 103),(R Z7241 u44 44),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2820⟩,⟨⟨Z459,(R Z4782 u72 72),Z459,Z459⟩,⟨(R u12 Z1427 12),(R Z6004 u44 44),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2229,(R (R Z7665 u24 24) u88 88),Z2229,Z2229⟩,(R u60 Z3067 60)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5283,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z6536,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3505⟩,⟨⟨(R Z1036 u88 88),(R (R Z5472 u63 63) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1846,Z6830,Z1846,Z1846⟩,(R u113 Z2615 113),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,(R (R Z5498 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1852,Z6839,Z1852,Z1852⟩,(R u60 Z2633 60)⟩,⟨⟨Z183,Z4426,Z183,Z183⟩,⟨Z1330,Z5712,Z1330,Z1330⟩,⟨(R u103 Z2022 103),(R Z7325 u44 44),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2840⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4790 u72 72),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z6036,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2235,(R (R (R Z7671 u24 24) u44 44) u88 88),Z2235,Z2235⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z907,Z5298,Z907,Z907⟩,⟨(R (R Z1629 u16 16) u64 64),Z6548,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u80 Z2474 80),Z3531⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1121 u24 24),Z5553,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1870,(R (R Z6947 u24 24) u88 88),Z1870,Z1870⟩,(R Z2680 u124 124)⟩,⟨⟨Z259,(R (R Z4549 u63 63) u127 127),Z259,Z259⟩,⟨Z1355,Z5759,Z1355,Z1355⟩,⟨Z2048,(R (R Z7501 u24 24) u88 88),Z2048,Z2048⟩,(R Z2889 u88 88)⟩,⟨⟨(R Z561 u76 76),(R Z4863 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1474 29),(R Z6208 u44 44),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),Z7706,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u128 Z3306 128)⟩,⟨⟨Z941,Z5340,Z941,Z941⟩,⟨Z1723,(R Z6640 u44 44),Z1723,Z1723⟩,(R u113 Z2515 113),Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4216,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,Z5603,Z1167,Z1167⟩,⟨Z1950,Z7013,Z1950,Z1950⟩,Z2762⟩,⟨⟨(R Z325 u39 39),(R (R Z4620 u63 63) u127 127),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1393,(R (R Z5806 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2070,(R (R Z7573 u24 24) u88 88),Z2070,Z2070⟩,Z2965⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z5195,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1502 29),Z6416,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z7742,Z2329,Z2329⟩,Z3341⟩,⟨⟨Z985,Z5371,Z985,Z985⟩,⟨Z1789,Z6756,Z1789,Z1789⟩,(R u113 Z2549 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4312 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,(R Z7145 u44 44),Z1975,Z1975⟩,Z2781⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4716,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1413,(R (R Z5862 u63 63) u127 127),Z1413,Z1413⟩,⟨Z2189,(R (R Z7641 u24 24) u88 88),Z2189,Z2189⟩,Z3041⟩,⟨⟨(R Z776 u77 77),Z5245,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1554 29),(R (R Z6481 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 Z2395 45),Z3463⟩,⟨⟨(R Z1015 u24 24),(R (R Z5407 u63 63) u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1825,(R Z6811 u44 44),Z1825,Z1825⟩,(R u49 Z2588 49),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,Z6845,Z1858,Z1858⟩,Z2651⟩,⟨⟨(R Z191 u76 76),Z4451,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1337,(R Z5733 u106 106),Z1337,Z1337⟩,⟨(R u103 Z2026 103),(R (R Z7341 u24 24) u88 88),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2852⟩,⟨⟨(R u12 Z519 12),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1444,Z6059,Z1444,Z1444⟩,⟨Z2239,(R (R Z7679 u24 24) u88 88),Z2239,Z2239⟩,Z3158⟩,⟨⟨Z922,(R (R Z5306 u63 63) u127 127),Z922,Z922⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6564,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u128 (R u80 Z2480 80) 128),Z3564⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4012 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1138,(R Z5570 u106 106),Z1138,Z1138⟩,⟨(R u109 Z1906 109),(R (R Z6973 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z283,Z4556,Z283,Z283⟩,⟨Z1359,(R Z5772 u106 106),Z1359,Z1359⟩,⟨(R Z2052 u39 39),(R (R (R Z7505 u24 24) u44 44) u88 88),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u12 Z568 12),(R (R Z4869 u72 72) u106 106),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1484 93),Z6224,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),(R Z7713 u44 44),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z967,(R Z5345 u106 106),Z967,Z967⟩,⟨Z1750,Z6660,Z1750,Z1750⟩,(R u113 Z2519 113),Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4246,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1187,Z5612,Z1187,Z1187⟩,⟨Z1957,(R (R Z7056 u24 24) u88 88),Z1957,Z1957⟩,Z2769⟩,⟨⟨Z343,(R Z4666 u106 106),Z343,Z343⟩,⟨Z1400,(R (R Z5813 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u45 Z2084 45),Z7582,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2994 u124 124)⟩,⟨⟨Z724,Z5206,Z724,Z724⟩,⟨(R u29 Z1509 29),Z6436,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),(R Z7769 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3384⟩,⟨⟨Z991,Z5378,Z991,Z991⟩,⟨(R u103 Z1798 103),Z6768,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2553 113),Z3696⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4344 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2007 103),(R Z7181 u44 44),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2785⟩,⟨⟨(R u65 Z434 65),(R (R Z4731 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1418,(R (R Z5871 u63 63) u127 127),Z1418,Z1418⟩,⟨Z2217,(R (R (R Z7653 u24 24) u44 44) u88 88),Z2217,Z2217⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5253,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1565 29),Z6504,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2421 109),Z3488⟩,⟨⟨Z1023,(R (R Z5417 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1834,(R (R Z6821 u24 24) u88 88),Z1834,Z1834⟩,(R u113 Z2602 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1091,(R Z5525 u106 106),Z1091,Z1091⟩,⟨Z1862,(R Z6856 u44 44),Z1862,Z1862⟩,Z2666⟩,⟨⟨(R u65 Z226 65),Z4492,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1344,(R (R Z5742 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2030,(R Z7355 u44 44),Z2030,Z2030⟩,Z2867⟩,⟨⟨Z551,(R Z4836 u72 72),Z551,Z551⟩,⟨(R (R Z1463 u76 76) u124 124),Z6092,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R (R Z2290 u76 76) u106 106),Z7689,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R Z3182 u64 64)⟩,⟨⟨Z927,(R (R Z5326 u63 63) u127 127),Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6588,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2507 113),Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4044 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1143 u88 88),Z5577,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1924,(R (R Z6979 u24 24) u88 88),Z1924,Z1924⟩,Z2734⟩,⟨⟨(R u78 Z293 78),(R (R Z4586 u63 63) u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1370,(R (R Z5782 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u103 Z2057 103),(R (R Z7509 u24 24) u88 88),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2942⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4887 u72 72) u106 106),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1489 93),Z6252,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z7718,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3319⟩,⟨⟨Z971,Z5352,Z971,Z971⟩,⟨(R Z1760 u106 106),Z6692,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u49 Z2524 49),Z3641⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4252 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,(R Z5633 u106 106),Z1193,Z1193⟩,⟨Z1966,(R (R Z7107 u24 24) u88 88),Z1966,Z1966⟩,Z2773⟩,⟨⟨(R Z347 u72 72),Z4676,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1404,(R Z5845 u106 106),Z1404,Z1404⟩,⟨(R u109 Z2128 109),(R (R Z7633 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R Z748 u16 16),Z5220,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1530 93),(R (R Z6452 u24 24) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),(R Z7797 u44 44),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3397⟩,⟨⟨Z998,Z5385,Z998,Z998⟩,⟨(R u103 Z1809 103),Z6793,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2557 113),Z3716⟩⟩,⟨⟨⟨Z139,(R (R Z4366 u63 63) u127 127),Z139,Z139⟩,⟨Z1304,(R (R Z5679 u63 63) u127 127),Z1304,Z1304⟩,⟨(R u103 Z2011 103),(R (R (R Z7231 u24 24) u44 44) u88 88),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u103 Z2816 103)⟩,⟨⟨(R u65 Z447 65),(R Z4772 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5992,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2223,(R (R Z7662 u24 24) u88 88),Z2223,Z2223⟩,(R u60 Z3054 60)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5276 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z6520,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2457 u16 16) u44 44),Z3498⟩,⟨⟨Z1030,Z5449,Z1030,Z1030⟩,⟨(R Z1843 u44 44),(R (R Z6825 u24 24) u88 88),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u113 Z2612 113),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1117 u24 24),Z5537,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1866,(R (R Z6889 u24 24) u88 88),Z1866,Z1866⟩,(R Z2675 u124 124)⟩,⟨⟨(R u65 Z239 65),Z4534,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1349,(R (R Z5749 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2044,(R (R Z7489 u24 24) u88 88),Z2044,Z2044⟩,(R u128 Z2877 128)⟩,⟨⟨Z557,(R Z4854 u72 72),Z557,Z557⟩,⟨(R u29 Z1469 29),Z6148,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z7697,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,(R u128 Z3198 128)⟩,⟨⟨Z932,Z5330,Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6612,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2511 113),Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4194,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1147 u88 88),Z5587,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1940,Z6987,Z1940,Z1940⟩,Z2750⟩,⟨⟨Z303,Z4600,Z303,Z303⟩,⟨Z1383,(R Z5800 u106 106),Z1383,Z1383⟩,⟨(R u103 Z2062 103),(R (R Z7567 u24 24) u88 88),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z6284,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z7733,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3333⟩,⟨⟨Z981,(R (R Z5362 u63 63) u127 127),Z981,Z981⟩,⟨Z1765,(R Z6724 u44 44),Z1765,Z1765⟩,(R u49 Z2529 49),Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4288 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1198 u88 88),(R (R Z5642 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1971,(R (R Z7115 u24 24) u88 88),Z1971,Z1971⟩,Z2777⟩,⟨⟨Z366,(R (R Z4692 u63 63) u127 127),Z366,Z366⟩,⟨Z1409,Z5853,Z1409,Z1409⟩,⟨(R Z2158 u44 44),(R (R Z7637 u24 24) u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u60 Z3007 60)⟩,⟨⟨(R u80 Z757 80),Z5230,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R (R Z6468 u24 24) u44 44) u88 88),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7820 u44 44),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3434⟩,⟨⟨Z1005,(R Z5398 u106 106),Z1005,Z1005⟩,⟨Z1819,Z6800,Z1819,Z1819⟩,(R u49 Z2577 49),Z3735⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4404,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1322,Z5700,Z1322,Z1322⟩,⟨(R u103 Z2016 103),Z7269,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u103 Z2823 103)⟩,⟨⟨(R u12 Z462 12),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u60 Z1428 60),Z6008,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2230,(R (R (R Z7667 u24 24) u44 44) u88 88),Z2230,Z2230⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z883,(R (R Z5284 u63 63) u127 127),Z883,Z883⟩,⟨(R Z1604 u127 127),Z6540,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3506⟩,⟨⟨(R Z1037 u88 88),Z5476,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1847,Z6831,Z1847,Z1847⟩,(R u113 Z2616 113),Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31952 ok31952)
