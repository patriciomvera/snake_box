import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s33171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 57349) (lf 57349)) (node (lf 48929945346057) (lf 6346364587667236257808) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558569) (lf 783720897457799212) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564384921) (lf 17180983304) (lf 14564384921) (lf 14564384921))) (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274414894044227608610) (lf 112159850332176) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592311) (lf 12080119860) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1153049057888632852) (lf 1892581) (lf 1892581))) (node (node (lf 6346382602072256233604) (lf 711652308504789016) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128104447385737) (lf 138548666662936) (lf 128104447385737) (lf 128104447385737)) (node (lf 14564270217) (lf 891787501265010696) (lf 14564270217) (lf 14564270217)) (node (lf 1941613) (lf 134155988795496) (lf 1941613) (lf 1941613))) (node (node (lf 15944596496403) (lf 963865983540813870) (lf 15944596496403) (lf 15944596496403)) (node (lf 1369119578441187344) (lf 9297942726354516951070) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 114912724066449) (lf 16375570548) (lf 114912724066449) (lf 114912724066449)) (lf 7986815033))) (node (node (node (lf 1204363) (lf 3440927) (lf 1204363) (lf 1204363)) (node (lf 119309428007061) (lf 6346391609265000529936) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107974313) (lf 918828887084367916) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810635) (lf 8707908112678497615880) (lf 1810635) (lf 1810635))) (node (node (lf 110512261111941) (lf 3539297) (lf 110512261111941) (lf 110512261111941)) (node (lf 30239724216359) (lf 6641539518842936737816) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679561) (lf 12214337590) (lf 1679561) (lf 1679561)) (node (lf 7852564517) (lf 8781388851895389683734) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731956875) (lf 783715955829489692) (lf 9731956875) (lf 9731956875)) (node (lf 1417261) (lf 7527046286976412385308) (lf 1417261) (lf 1417261)) (node (lf 59929625468941) (lf 891797947766325260) (lf 59929625468941) (lf 59929625468941)) (node (lf 9298226494919463764140) (lf 7305739405685070168100) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10537345173) (lf 1135006070465912884) (lf 10537345173) (lf 10537345173)) (node (lf 64325255864357) (lf 1134993975837982750) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443400341) (lf 936839992360697894) (lf 16443400341) (lf 16443400341)) (lf 141304224653501))) (node (node (node (lf 11074117765) (lf 3244337) (lf 11074117765) (lf 11074117765)) (node (lf 10478020865789331144716) (lf 6715389541134645952528) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 417835) (lf 8264952088618760306734) (lf 417835) (lf 417835)) (node (lf 1810637) (lf 7969930265536739541004) (lf 1810637) (lf 1810637))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 8486322024707362447522) (lf 6641602569237720039448) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490512007) (lf 1008918473160097856) (lf 13490512007) (lf 13490512007)) (node (lf 7986864231) (lf 135250937036836) (lf 7986864231) (lf 7986864231))) (node (node (lf 9346855575561) (lf 1134996726899245086) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709974640019669132) (lf 900805692213428252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832738445) (lf 972862741193359374) (lf 14832738445) (lf 14832738445)) (node (lf 16577896691) (lf 8707908129171172032550) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832446984211) (lf 524323) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002839869819446395028) (lf 94569274638376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 140750777180230) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249042656))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9597689991) (lf 9597689991)) (node (lf 87421510402190) (lf 8264952072126085890064) (lf 87421510402190) (lf 87421510402190)) (node (lf 4362575901) (lf 8265060175009817395246) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401323098192) (lf 8707908115977032499214) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 86321394720907) (lf 3539325) (lf 86321394720907) (lf 86321394720907)) (node (lf 7046766629) (lf 8264961083723387158552) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874249) (lf 8265105227498765598796) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 127556637229126) (lf 7047028777) (lf 7047028777))) (node (node (lf 936828446616682632) (lf 94562496806956) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1071961176664260774) (lf 756691603112132638) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130855843971214) (lf 972862741730230294) (lf 130855843971214) (lf 130855843971214)) (node (lf 16980549813) (lf 8707908152260916215888) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782145171) (lf 1135019267223158860) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 7527091329569755938856) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270019068054) (lf 81372987424776) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3227913)))) (node (node (node (node (lf 90119) (lf 3408153) (lf 90119) (lf 90119)) (node (lf 48932092846101) (lf 7379382255796850196496) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655849) (lf 6715425585324827770924) (lf 3825655849) (lf 3825655849)) (node (lf 15101272265) (lf 7969741112153366380552) (lf 15101272265) (lf 15101272265))) (node (node (lf 79791760605869319544422404) (lf 3539287) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 95119098552453) (lf 9298167898639304491024) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309023) (lf 7896125296833490157620) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 108861718052886) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980775231620) (lf 810731500307120152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1044928033423917192) (lf 8264852999531353325596) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668906121) (lf 1044909888595886088) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429720636300764741676) (lf 134156257230956) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10182836931263069331474) (lf 1135002774548742190) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 92487031301390908245950482) (lf 8264952079822667284510) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 747687708499165220) (lf 1728595) (lf 1728595)) (lf 7852466233))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 972878684850667668) (lf 7379409277394614468624) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 833265998702641304) (lf 7527172396562072010796) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1663131) (lf 9003074032256896827400) (lf 1663131) (lf 1663131))) (node (node (lf 110512261243017) (lf 3211625) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811084653856798556166) (lf 7895918115857467949080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369576581) (lf 112162400469046) (lf 15369576581) (lf 15369576581)) (node (lf 15638241445) (lf 9076626829067826954262) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938927759) (lf 10940022812) (lf 96217938927759) (lf 96217938927759)) (node (lf 7315234829) (lf 783712101364776988) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947084) (lf 1062934733606715404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648378493627318318) (lf 9076689887159191650340) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 99516339626117) (lf 963870381587324982) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 7896125284738862252062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2007257) (lf 1098969578946330662) (lf 2007257) (lf 2007257)) (lf 1153060609204125884))) (node (node (node (lf 1351813) (lf 3424565) (lf 1351813) (lf 1351813)) (node (lf 103914386137229) (lf 94567664025616) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548459) (lf 7896026214343152943150) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 91268994875406) (lf 14832738461) (lf 14832738461))) (node (node (lf 42332338626571) (lf 3424633) (lf 42332338626571) (lf 42332338626571)) (node (lf 1384489) (lf 6641611576436974796824) (lf 1384489) (lf 1384489)) (node (lf 14430036103) (lf 14362001472) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 127554489745446) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361898505) (lf 810740302842593320) (lf 44531361898505) (lf 44531361898505)) (node (lf 3154468879) (lf 10469507100) (lf 3154468879) (lf 3154468879)) (node (lf 16040730827) (lf 1107970730014720014) (lf 16040730827) (lf 16040730827)) (node (lf 16309182643) (lf 9076770962947600744504) (lf 16309182643) (lf 16309182643))) (node (node (lf 84023517546404981246148614) (lf 138549404860480) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796951) (lf 7527055300772736909352) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215052822) (lf 1044953871208480856) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3219847))) (node (node (node (lf 10134610055) (lf 3211591) (lf 10134610055) (lf 10134610055)) (node (lf 1335331) (lf 7379517363785671557136) (lf 1335331) (lf 1335331)) (node (lf 8389107765) (lf 117659421818926) (lf 8389107765) (lf 8389107765)) (node (lf 141302345441489) (lf 108861583835156) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112710479093899) (lf 711647910458277904) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825541129) (lf 963853888912883736) (lf 3825541129) (lf 3825541129)) (node (lf 14564270279) (lf 138552156323916) (lf 14564270279) (lf 14564270279)) (node (lf 1049465172316979368) (lf 118761215164496) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114358941221000) (lf 1008900880973979692) (lf 114358941221000) (lf 114358941221000)) (node (lf 8781505959233624260750) (lf 6715389548831227346974) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388905489) (lf 11141341222) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986667575) (lf 9076843038133824847960) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145159) (lf 14362632278) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968320663) (lf 1008898681950699560) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 8707529810309797806088) (lf 53332287348809) (lf 53332287348809)) (lf 3178765)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10330573028832560971784) (lf 9297843639466133225488) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543157) (lf 8264952087519248678956) (lf 4362543157) (lf 4362543157)) (node (lf 1008925627905540248) (lf 8707754990291166740488) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 92918464454791) (lf 3539291) (lf 92918464454791) (lf 92918464454791)) (node (lf 99517413499013) (lf 6420169582758764707864) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564855) (lf 117659824472116) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 129752439291926) (lf 1925283) (lf 1925283))) (node (node (lf 25840603766799) (lf 918817891968114712) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154485291) (lf 6715371533333206204444) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 140747891343368) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 17181818990) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86321931657363) (lf 98966985769012) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 7527091324072197799966) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 1044925283906158628) (lf 1728659) (lf 1728659)) (lf 1693417238545760312))) (node (node (node (lf 1409392645) (lf 3211559) (lf 1409392645) (lf 1409392645)) (node (lf 237595) (lf 6420223621556246741008) (lf 237595) (lf 237595)) (node (lf 101716906541208) (lf 9298077842039919706156) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510321693) (lf 90169349013516) (lf 6510321693) (lf 6510321693))) (node (node (lf 7379454317793297612932) (lf 3195245) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 96218610196615) (lf 6420223625954293252120) (lf 96218610196615) (lf 96218610196615)) (node (lf 125358017413252) (lf 123157516910646) (lf 125358017413252) (lf 125358017413252)) (node (lf 2007269) (lf 91270471270436) (lf 2007269) (lf 2007269))) (node (node (lf 10671480971) (lf 810737553727979550) (lf 10671480971) (lf 10671480971)) (node (lf 130303739125901) (lf 95667980976156) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 140747891376140) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943791) (lf 1153040262869221412) (lf 16040943791) (lf 16040943791))) (node (node (lf 6641530511650192507012) (lf 12214362166) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 117658348077086) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810581) (lf 1098979474550980664) (lf 1810581) (lf 1810581)) (lf 17249001663))) (node (node (node (lf 2617319431) (lf 3359035) (lf 2617319431) (lf 2617319431)) (node (lf 990895282651873420) (lf 7379481334988652527632) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564827) (lf 900815587818078254) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 135249460641806) (lf 6376054815) (lf 6376054815))) (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825541159) (lf 95667712540696) (lf 3825541159) (lf 3825541159)) (node (lf 48933703852103) (lf 16912449600) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 108863999754296) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435957261) (lf 1134999476013858856) (lf 5435957261) (lf 5435957261)) (node (lf 7449468943) (lf 9298077833243826683932) (lf 7449468943) (lf 7449468943)) (node (lf 16040730767) (lf 891797948303196180) (lf 16040730767) (lf 16040730767)) (node (lf 8389566565) (lf 1153040265150922822) (lf 8389566565) (lf 8389566565))) (node (node (lf 87421443301511) (lf 13422362691) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407855654) (lf 9297942731852075089960) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 1099005862830047336) (lf 119311441649815) (lf 119311441649815)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 3457353) (lf 13355901063) (lf 13355901063)) (node (lf 417827) (lf 9297978747454954586128) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 819754092523339828) (lf 12685058221) (lf 12685058221)) (node (lf 140752589652176) (lf 129752305074196) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 112709673787525) (lf 810727102260609040) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716168335525) (lf 7896107267041817853976) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 698134917183275016) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 135253889826896) (lf 1925227) (lf 1925227))) (node (node (lf 3422740499) (lf 1135001672419213347) (lf 3422740499) (lf 3422740499)) (node (lf 4362461225) (lf 94568603549726) (lf 4362461225) (lf 4362461225)) (node (lf 1513262256791027728) (lf 13288562758) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577781975) (lf 1153055659521900632) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 15033720928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 7896107275837910876200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106505241) (lf 91268592222216) (lf 48934106505241) (lf 48934106505241)) (lf 3162383)))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1335429) (lf 1335429)) (node (lf 119307280507017) (lf 702640711002193936) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953443865) (lf 7527091331768779194412) (lf 35737953443865) (lf 35737953443865)) (node (lf 778315) (lf 8707800026287440527368) (lf 778315) (lf 778315))) (node (node (lf 110512261111943) (lf 3440993) (lf 110512261111943) (lf 110512261111943)) (node (lf 8412490009117514285188) (lf 85772107743256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 900819985864589366) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 6789140491931134230550) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961376916589078724614) (lf 10939990040) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 15772000427) (lf 6420241642551826022428) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 10403020812) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930598604) (lf 7969741127546529169444) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10537312403) (lf 1008905283517022260) (lf 10537312403) (lf 10537312403)) (node (lf 1482805) (lf 918821190502973470) (lf 1482805) (lf 1482805)) (node (lf 16443449555) (lf 1107975678689460260) (lf 16443449555) (lf 16443449555)) (lf 14020088513050675216444))) (node (node (node (lf 10000343173) (lf 3326247) (lf 10000343173) (lf 10000343173)) (node (lf 1302683) (lf 7895963147455695224848) (lf 1302683) (lf 1302683)) (node (lf 1007677) (lf 9298167914032467279916) (lf 1007677) (lf 1007677)) (node (lf 1843421) (lf 129751768203276) (lf 1843421) (lf 1843421))) (node (node (lf 80396297311661228071944203) (lf 3285391) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 127004935774343) (lf 7379454317788934766616) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027736542807803314182) (lf 963880277192015936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 118758262374436) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222791) (lf 963857187447791646) (lf 11745222791) (lf 11745222791)) (node (lf 846771849111306380) (lf 819740898383806492) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15906513101) (lf 738675560569667598) (lf 15906513101) (lf 15906513101)) (node (lf 16040911023) (lf 1153022670817132582) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836387863) (lf 112155286855744) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702859460773) (lf 138549069316126) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254343) (lf 1044943975603830854) (lf 65426915254343) (lf 65426915254343)) (lf 17181884606))) (node (node (node (lf 4764852231) (lf 3375425) (lf 4764852231) (lf 4764852231)) (node (lf 10551960965571011592206) (lf 9297942718657935556624) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 855787295240175770) (lf 11677466670) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 12986944728738600517712) (lf 7305649321597894688782) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932933) (lf 3416479) (lf 42333143932933) (lf 42333143932933)) (node (lf 57728185999399) (lf 8264952076524132401176) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964745) (lf 117661166649416) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 135252279214136) (lf 16577781959) (lf 16577781959))) (node (node (lf 114908697059469) (lf 783720897659125804) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403384971431) (lf 138548935098396) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040648847) (lf 738675561106538518) (lf 16040648847) (lf 16040648847)) (node (lf 139104664576181) (lf 9003074066341757288518) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118207768879239) (lf 1008918477656555596) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957911) (lf 8264952085320225423400) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 1108016360619688046) (lf 135804116164759) (lf 135804116164759)) (lf 3547567))) (node (node (node (lf 40133852209159) (lf 3490125) (lf 40133852209159) (lf 40133852209159)) (node (lf 1466531) (lf 9664200720) (lf 1466531) (lf 1466531)) (node (lf 16980091053) (lf 900818886352961588) (lf 16980091053) (lf 16980091053)) (node (lf 876647) (lf 8560181044298291658772) (lf 876647) (lf 876647))) (node (node (lf 95118293049477) (lf 10939924496) (lf 95118293049477) (lf 95118293049477)) (node (lf 128105521160359) (lf 9298077831044803428376) (lf 128105521160359) (lf 128105521160359)) (node (lf 14564335817) (lf 738675560167014408) (lf 14564335817) (lf 14564335817)) (node (lf 15906726059) (lf 134154915053656) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 900815587817930787) (lf 12013723795) (lf 12013723795)) (node (lf 3020234769) (lf 7527055295275178770462) (lf 3020234769) (lf 3020234769)) (node (lf 15101206729) (lf 15570526312) (lf 15101206729) (lf 15101206729)) (node (lf 7986913385) (lf 1153051262549065832) (lf 7986913385) (lf 7986913385))) (node (node (lf 13745439023113) (lf 16912449603) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558581) (lf 117659019165736) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288921) (lf 118756383326216) (lf 6510288921) (lf 6510288921)) (lf 3457297))))) (node (node (node (node (node (lf 90117) (lf 3162391) (lf 90117) (lf 90117)) (node (lf 48932092846103) (lf 6420151563962208682000) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558553) (lf 7527055302971760164908) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509769) (lf 7969732104954111623176) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 79790579942186610048679940) (lf 3408215) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88255274378863047984037892) (lf 9298077826646756917264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 1135006070465888308) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1153051256911921172) (lf 1925349) (lf 1925349))) (node (node (lf 7526974222789667537028) (lf 756688304778575896) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 128105521160329) (lf 6346391615862070296604) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012041) (lf 936833943771676680) (lf 15638012041) (lf 15638012041)) (node (lf 68726792478797) (lf 135255500439656) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 29139004465171) (lf 11677319203) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 810734798640676894) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 16510050422) (lf 123709085556881) (lf 123709085556881)) (lf 7986683961))) (node (node (node (lf 1335435) (lf 3522847) (lf 1335435) (lf 1335435)) (node (lf 119309428007049) (lf 6420178585559972954128) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974297) (lf 963864884029161516) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 9076842994153359736840) (lf 1810587) (lf 1810587))) (node (node (lf 92919001391241) (lf 3162467) (lf 92919001391241) (lf 92919001391241)) (node (lf 30239724199943) (lf 6715326495137909162008) (lf 30239724199943) (lf 30239724199943)) (node (lf 13758963845) (lf 1135007169977516086) (lf 13758963845) (lf 13758963845)) (node (lf 15906709733) (lf 7305739397988488773654) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365063) (lf 89620667170844) (lf 87420906365063) (lf 87420906365063)) (node (lf 3020251173) (lf 7895981168451274506268) (lf 3020251173) (lf 3020251173)) (node (lf 12249124504285802504266) (lf 936833944040112140) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1135037413527748780) (lf 8560118002699601379364) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 99516071190661) (lf 100059853537315) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864341) (lf 7896107270340352737310) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810649) (lf 972868789379727398) (lf 1810649) (lf 1810649)) (lf 139104664527037))) (node (node (node (lf 1155205) (lf 3309873) (lf 1155205) (lf 1155205)) (node (lf 10478164980977407000588) (lf 774698305040252944) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94905178124558540946620442) (lf 98967723868206) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2072797) (lf 8707836057283482812428) (lf 2072797) (lf 2072797))) (node (node (lf 13624270987) (lf 3277175) (lf 13624270987) (lf 13624270987)) (node (lf 8486285992611741450374) (lf 774702703086764056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 13690830912) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 17181212708) (lf 7449927751) (lf 7449927751))) (node (node (lf 1140973581) (lf 1134993975838007326) (lf 1140973581) (lf 1140973581)) (node (lf 1062952877763625100) (lf 918820090991345692) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906480269) (lf 1044920335231418382) (lf 15906480269) (lf 15906480269)) (node (lf 16443662515) (lf 1153049059096592422) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371463) (lf 1335360) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857884217955877012) (lf 9297933724652820332584) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 972891879123910736) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3162371))) (node (node (node (lf 10134560903) (lf 3522881) (lf 10134560903) (lf 10134560903)) (node (lf 104464276209814) (lf 98965710602256) (lf 104464276209814) (lf 104464276209814)) (node (lf 8389140541) (lf 112161863598126) (lf 8389140541) (lf 8389140541)) (node (lf 123709890961617) (lf 82473304375316) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 31338833158153) (lf 100065759117336) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745161) (lf 117661435084876) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282128667113555558440) (lf 129755660517446) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 936828446616682632) (lf 900814494413422636) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1071952929991475342) (lf 7379454321087469649950) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130855441318030) (lf 1044920335768289302) (lf 130855441318030) (lf 130855441318030)) (node (lf 16443547829) (lf 8781713142954398154832) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615985488007) (lf 1135019264605519939) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418983) (lf 7896026211044618059816) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108004270018969750) (lf 7305577260705321746440) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3293449)))) (node (node (node (node (lf 548871) (lf 3424537) (lf 548871) (lf 548871)) (node (lf 48932092846089) (lf 7526956208386795044880) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655833) (lf 810742495222071340) (lf 3825655833) (lf 3825655833)) (node (lf 15101272217) (lf 8707610875103090622472) (lf 15101272217) (lf 15101272217))) (node (node (lf 79791760605869320014209030) (lf 3359067) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 125905692598437) (lf 138548129792016) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228243487) (lf 112162266251316) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 114359276273686) (lf 1990887) (lf 1990887))) (node (node (lf 7527046286980976582788) (lf 819738699561877528) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1044936279962468488) (lf 86871887822876) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262142083443769480) (lf 1071941932593037320) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127639757) (lf 135255768875116) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182836929063844724740) (lf 1135002771931029550) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282405043) (lf 98966650126366) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 828752501791981604) (lf 5839151123) (lf 5839151123)) (lf 7047159865))) (node (node (node (lf 872488965) (lf 3260709) (lf 872488965) (lf 872488965)) (node (lf 7969822186296669536392) (lf 7526983229984559317008) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717040857256) (lf 109962706092076) (lf 101717040857256) (lf 101717040857256)) (node (lf 120960373571738) (lf 1153051256106614792) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 6198790635083801870468) (lf 3260777) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811120682653817520134) (lf 8264852997332330070040) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1876173) (lf 9298077847537477845046) (lf 1876173) (lf 1876173)) (node (lf 16443613413) (lf 1153030366324899862) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671497359) (lf 10469531676) (lf 10671497359) (lf 10671497359)) (node (lf 59926403915789) (lf 7527055294175667142684) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601153036) (lf 1071941932861472780) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 201218077835310) (lf 1153030367264423972) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 10537312389) (lf 1008906378532118582) (lf 10537312389) (lf 10537312389)) (node (lf 101716973740197) (lf 112160789856286) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777813) (lf 891813891691561016) (lf 1777813) (lf 1777813)) (lf 1153060608667254972))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 846763051944411276) (lf 9297933711458680799248) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548443) (lf 8264961095818015064110) (lf 1548443) (lf 1548443)) (node (lf 16980353181) (lf 101164599672846) (lf 16980353181) (lf 16980353181))) (node (node (lf 24740957888523) (lf 3449251) (lf 24740957888523) (lf 24740957888523)) (node (lf 2751782949) (lf 6715398552731947221016) (lf 2751782949) (lf 2751782949)) (node (lf 15503777927) (lf 1135024762163740736) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 130853024677926) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435957263) (lf 810740296400142376) (lf 5435957263) (lf 5435957263)) (node (lf 3154436111) (lf 1134992876326354972) (lf 3154436111) (lf 3154436111)) (node (lf 14027415695) (lf 698140415546802196) (lf 14027415695) (lf 14027415695)) (node (lf 1108019665060905138) (lf 8707800060372300988486) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 87421443301523) (lf 138546787147840) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 7895990182247599030312) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1071975468972752984) (lf 119311441748167) (lf 119311441748167)) (lf 3227907))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 303139) (lf 7527091316375616405520) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 9298122879135705120814) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214430691536) (lf 114359142055956) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 112711552835723) (lf 774708755769425936) (lf 112711552835723) (lf 112711552835723)) (node (lf 7046897705) (lf 1008889885857677336) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 123159664394326) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 127557308317776) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1204243) (lf 11543085091) (lf 1204243) (lf 1204243)) (node (lf 3154485289) (lf 774706001621647390) (lf 3154485289) (lf 3154485289)) (node (lf 53331750395921) (lf 12349300792) (lf 53331750395921) (lf 53331750395921)) (node (lf 13798700558169410289718) (lf 1153049062452035672) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6715326495144419672198) (lf 14362001475) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 11274813480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288983) (lf 1153002877594271752) (lf 6510288983) (lf 6510288983)) (lf 3195149)))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 1106053) (lf 1106053)) (node (lf 84122774184073) (lf 5829873768000938803216) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638497305) (lf 98967589650476) (lf 31339638497305) (lf 31339638497305)) (node (lf 778333) (lf 9076689871766028861448) (lf 778333) (lf 778333))) (node (node (lf 110510650499207) (lf 3318163) (lf 110510650499207) (lf 110510650499207)) (node (lf 125906229502117) (lf 702645109048705048) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 9298122882434240004148) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 135249997512726) (lf 1990819) (lf 1990819))) (node (node (lf 25840603750411) (lf 963853888912908312) (lf 25840603750411) (lf 25840603750411)) (node (lf 3154468875) (lf 756690503600504860) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 698136016963354636) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 135256305746036) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516071190675) (lf 98960543318068) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308953267) (lf 8264961087021922041886) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 1062939682415673380) (lf 16309215443) (lf 16309215443)) (lf 1024123))) (node (node (node (lf 2483134469) (lf 3227943) (lf 2483134469) (lf 2483134469)) (node (lf 253979) (lf 756683906530738192) (lf 253979) (lf 253979)) (node (lf 516157) (lf 117659287601196) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 101164465455116) (lf 8389369933) (lf 8389369933))) (node (node (lf 7379454317793767399558) (lf 3244397) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 127005338443943) (lf 6641584554839210524696) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 101166076067876) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222795) (lf 819744752982736926) (lf 11745222795) (lf 11745222795)) (node (lf 103915460010125) (lf 9297942725255005323292) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480331) (lf 698139315632504846) (lf 15906480331) (lf 15906480331)) (node (lf 16040943791) (lf 8707908128071660404772) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 1135007172595253302) (lf 1237015) (lf 1237015)) (node (lf 134702859493557) (lf 9298122870339612098590) (lf 134702859493557) (lf 134702859493557)) (node (lf 2007189) (lf 140749837656120) (lf 2007189) (lf 2007189)) (lf 17248936127))) (node (node (node (lf 4764803079) (lf 3391803) (lf 4764803079) (lf 4764803079)) (node (lf 8117414155484147122316) (lf 7527055287578597376016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 918829986595995694) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 17181032462) (lf 1843297) (lf 1843297))) (node (node (lf 42333143965709) (lf 3219847) (lf 42333143965709) (lf 42333143965709)) (node (lf 2751782921) (lf 9297942723055982067736) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874311) (lf 7896125307828606435400) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 114361557975096) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957257) (lf 1134999473396146216) (lf 5435957257) (lf 5435957257)) (node (lf 25841409253391) (lf 117658213859356) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040681671) (lf 936833944576983060) (lf 16040681671) (lf 16040681671)) (node (lf 8389566517) (lf 8707908146763358076998) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985504407) (lf 1135017068199903304) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 6715425583125804515368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 1108013062084804712) (lf 135804250415255) (lf 135804250415255)) (lf 3326211))) (node (node (node (lf 13356032135) (lf 3375437) (lf 13356032135) (lf 13356032135)) (node (lf 1351843) (lf 900799095143661584) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 7379517383576880857140) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 135249863294996) (lf 843877) (lf 843877))) (node (node (lf 95118293082253) (lf 819734301515366416) (lf 95118293082253) (lf 95118293082253)) (node (lf 92919941079177) (lf 109961363914776) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906183) (lf 698136016694919176) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 17181573200) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 1135001675037114412) (lf 10134659219) (lf 10134659219)) (node (lf 3154452497) (lf 6641611579735509680158) (lf 3154452497) (lf 3154452497)) (node (lf 14027432137) (lf 13959913552) (lf 14027432137) (lf 14027432137)) (node (lf 16577781943) (lf 1153056759033544792) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551489900678) (lf 15033172035) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651826838) (lf 109962437656616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 101164197019656) (lf 5973401625) (lf 5973401625)) (lf 3211535)))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 1138823) (lf 1138823)) (node (lf 119309428007063) (lf 7526974222785304559632) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362543145) (lf 100067101294636) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 8707836055084459556872) (lf 680011) (lf 680011))) (node (node (lf 84122371432581) (lf 3473761) (lf 84122371432581) (lf 84122371432581)) (node (lf 8412526037914533249156) (lf 9297861658262689251352) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 918834384642506806) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 7305649325995941199894) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961448974183116652550) (lf 10201096216) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11745452171) (lf 6641602571436743295004) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 738675560435449868) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 8560036937906308562980) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12147925139) (lf 12080930868) (lf 12147925139) (lf 12147925139)) (node (lf 64325255864371) (lf 963857187447767070) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564352149) (lf 140748495478820) (lf 14564352149) (lf 14564352149)) (lf 14020088513050138345532))) (node (node (node (lf 11074084997) (lf 3457325) (lf 11074084997) (lf 11074084997)) (node (lf 1269907) (lf 92368640737296) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 138550008840236) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 135249326424076) (lf 15101305037) (lf 15101305037))) (node (node (lf 9597722763) (lf 3309935) (lf 9597722763) (lf 9597722763)) (node (lf 100617059360903) (lf 8264898033328603856920) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 13422362688) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 127554355527716) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745353871) (lf 1008893184392585246) (lf 11745353871) (lf 11745353871)) (node (lf 1062952877763674276) (lf 7527091322972686172188) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027432077) (lf 747682759824424974) (lf 14027432077) (lf 14027432077)) (node (lf 1958063) (lf 8707800042780114944038) (lf 1958063) (lf 1958063))) (node (node (lf 47832447000599) (lf 117653516058659) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 6420241649148895789096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 1071965573368102982) (lf 48934106488855) (lf 48934106488855)) (lf 17181819070))) (node (node (node (lf 2617434119) (lf 3408193) (lf 2617434119) (lf 2617434119)) (node (lf 10551960982613777399830) (lf 810727102059282448) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 1135002771931004974) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 8707800029585975410702) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217805837) (lf 3441021) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112241161) (lf 98966247473176) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 9298122893429356281928) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 17181376568) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 810742501865848876) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403384971407) (lf 6346436652957855711262) (lf 131403384971407) (lf 131403384971407)) (node (lf 130855844004038) (lf 747682760361295894) (lf 130855844004038) (lf 130855844004038)) (node (lf 16443662517) (lf 1153051260267364422) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782161559) (lf 1008918473160097859) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 98967321215016) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 76974940848136) (lf 135804116066455) (lf 135804116066455)) (lf 3383707))) (node (node (node (lf 13745036271621) (lf 3539277) (lf 13745036271621) (lf 13745036271621)) (node (lf 1351717) (lf 1134986279256588304) (lf 1351717) (lf 1351717)) (node (lf 16980091037) (lf 918833285130879028) (lf 16980091037) (lf 16980091037)) (node (lf 843843) (lf 8560226080294565445652) (lf 843843) (lf 843843))) (node (node (lf 112710479093893) (lf 9664225296) (lf 112710479093893) (lf 112710479093893)) (node (lf 128104447402121) (lf 8265105198911463276568) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638077641) (lf 747682759421771784) (lf 15638077641) (lf 15638077641)) (node (lf 16040943819) (lf 135254426697816) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 900815593925050414) (lf 14161207443) (lf 14161207443)) (node (lf 4362444817) (lf 7895990176750040891422) (lf 4362444817) (lf 4362444817)) (node (lf 14027399313) (lf 15570264168) (lf 14027399313) (lf 14027399313)) (node (lf 7986913369) (lf 1153055660595642472) (lf 7986913369) (lf 7986913369))) (node (node (lf 31337759301653) (lf 5756068777307456864272) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813353) (lf 123156577386536) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973286937) (lf 127552476479496) (lf 5973286937) (lf 5973286937)) (lf 3178773))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 155653) (lf 155653)) (node (lf 31337759285257) (lf 6641512492847125954576) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543159) (lf 95669054717996) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509721) (lf 8707601867903835865096) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88255274414891845003001860) (lf 117657408552976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592287) (lf 109963242962996) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 90170020102166) (lf 1990885) (lf 1990885))) (node (node (lf 7527046280383705464964) (lf 774702703288090648) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 828755251310133384) (lf 6420178592157042720796) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668971721) (lf 972862740790706184) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792233005) (lf 17181769832) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139004497941) (lf 11678277678) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 7527082316872943042590) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 2097179) (lf 123709085524113) (lf 123709085524113)) (lf 7852597337))) (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 828746454143238280) (lf 6715326490739862650896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107875993) (lf 11543248940) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728715) (lf 1153049057083326472) (lf 1728715) (lf 1728715))) (node (node (lf 110511187435657) (lf 3309923) (lf 110511187435657) (lf 110511187435657)) (node (lf 56628540203047) (lf 711652308303462424) (lf 56628540203047) (lf 56628540203047)) (node (lf 1876169) (lf 7896107283534492270646) (lf 1876169) (lf 1876169)) (node (lf 16443580645) (lf 7969822184643240591382) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387271) (lf 85766403784732) (lf 96216999387271) (lf 96216999387271)) (node (lf 3020201997) (lf 94568469331996) (lf 3020201997) (lf 3020201997)) (node (lf 12249052440094493458444) (lf 972862741059141644) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1957999) (lf 7969885242734605287460) (lf 1957999) (lf 1957999))) (node (node (lf 10268876933) (lf 100060054945846) (lf 10268876933) (lf 10268876933)) (node (lf 64324987297813) (lf 109961766567966) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443482329) (lf 1044926383417786406) (lf 16443482329) (lf 16443482329)) (lf 1153060609204256988))) (node (node (node (lf 11074183301) (lf 3195187) (lf 11074183301) (lf 11074183301)) (node (lf 10478164998020038606868) (lf 7379472327789397770256) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564861) (lf 819750793988456494) (lf 1564861) (lf 1564861)) (node (lf 1810589) (lf 1153040261258608652) (lf 1810589) (lf 1810589))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8486322021408760414342) (lf 94568200896536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118210990497927) (lf 1135019264605519936) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 101166210285606) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898509) (lf 774711505823563816) (lf 44531361898509) (lf 44531361898509)) (node (lf 1433647) (lf 963856087936139292) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 1071941932995690510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880275) (lf 7969885253729721565240) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 548928) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 783718698434543656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 1044949473161969744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 104464276209806) (lf 9297969740255699828752) (lf 104464276209806) (lf 104464276209806)) (node (lf 4094074925) (lf 9298077843139431333934) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474265) (lf 90169885884436) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 112709673787531) (lf 98966985793588) (lf 112709673787531) (lf 112709673787531)) (node (lf 57728185999397) (lf 900803493190172696) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532535098593320968) (lf 9298122895628379537484) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 128108541542600) (lf 135253218738246) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114358941237388) (lf 918828892922937388) (lf 114358941237388) (lf 114358941237388)) (node (lf 1071961176664260750) (lf 92369580261406) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 1071941933532561430) (lf 1712209) (lf 1712209)) (node (lf 1135041812513980596) (lf 9003074071839315427408) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118208171532423) (lf 1008923970718318659) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968418967) (lf 100066832859176) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 7674512142180183867400) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326217)))) (node (node (node (node (lf 155659) (lf 3490073) (lf 155659) (lf 155659)) (node (lf 10330573028832560988180) (lf 7895891089861657165840) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542185) (lf 7527082324569524437036) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564270233) (lf 1153012773199069192) (lf 14564270233) (lf 14564270233))) (node (node (lf 79791760605869320014209028) (lf 3391835) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 99517145063557) (lf 5829873772398985314328) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292335) (lf 9298077846437966217268) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 118757322850326) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 83567380529176) (lf 1171471) (lf 1171471)) (node (lf 1044936279962452104) (lf 9297870667660967264284) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663051) (lf 1098963530357309448) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 17181802604) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182836931262867980292) (lf 819754099167117364) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 819741997895434270) (lf 12148170899) (lf 12148170899)) (node (lf 1761491) (lf 891802896575283236) (lf 1761491) (lf 1761491)) (lf 1693418338862694456))) (node (node (node (lf 1409359877) (lf 3309861) (lf 1409359877) (lf 1409359877)) (node (lf 972878684850667656) (lf 86871082516496) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717040857240) (lf 9298059827641410191404) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510321741) (lf 1153055654153191432) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379382255801213173892) (lf 3309929) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811120685952352403462) (lf 86871619387416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679493) (lf 8265105215404137693238) (lf 1679493) (lf 1679493)) (node (lf 1941733) (lf 8707800033984021921814) (lf 1941733) (lf 1941733))) (node (node (lf 11745239183) (lf 774706001822973982) (lf 11745239183) (lf 11745239183)) (node (lf 90673421238057828838834188) (lf 7895990175650529263644) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124504285802504204) (lf 1098963530625744908) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 201218077802542) (lf 8560262117887677497380) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 12147990677) (lf 12214255651) (lf 12147990677) (lf 12147990677)) (node (lf 101716973740181) (lf 9298077834343338311710) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443449493) (lf 1044936279022436408) (lf 16443449493) (lf 16443449493)) (lf 1139544861982818492))) (node (node (node (lf 1006706695) (lf 3408183) (lf 1006706695) (lf 1006706695)) (node (lf 990878240020267148) (lf 6715398548333900709904) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 100067235512366) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 114358739402766) (lf 6510338135) (lf 6510338135))) (node (node (lf 42333143932939) (lf 3506553) (lf 42333143932939) (lf 42333143932939)) (node (lf 22542605918217) (lf 783709902341521432) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789254) (lf 15033172032) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577798375) (lf 135251071254566) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957193) (lf 819747495654899752) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 109961632350236) (lf 7449468967) (lf 7449468967)) (node (lf 16040730823) (lf 10403086356) (lf 16040730823) (lf 16040730823)) (node (lf 2007157) (lf 8707836089169320017990) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 963880277192015939) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 8264925063722461151272) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 140751985139800) (lf 135804250415315) (lf 135804250415315)) (lf 3260675))) (node (node (node (lf 13355835527) (lf 3293511) (lf 13355835527) (lf 13355835527)) (node (lf 319523) (lf 8264961079325340647440) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 123156980039726) (lf 8389107757) (lf 8389107757)) (node (lf 123709823844560) (lf 118757188632596) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 86321394720901) (lf 774698305241579536) (lf 86321394720901) (lf 86321394720901)) (node (lf 7046766601) (lf 10201071640) (lf 7046766601) (lf 7046766601)) (node (lf 13490512009) (lf 138552827412566) (lf 13490512009) (lf 13490512009)) (node (lf 128108541313192) (lf 129756331606096) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1543675923) (lf 11544059948) (lf 1543675923) (lf 1543675923)) (node (lf 4362461229) (lf 7527046288075924013086) (lf 4362461229) (lf 4362461229)) (node (lf 53331750363153) (lf 12349038648) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880279) (lf 8781713147352444665944) (lf 16577880279) (lf 16577880279))) (node (node (lf 7895918115861830975622) (lf 1135024762163740739) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925158) (lf 1134999473396121640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 82472499068936) (lf 53332287348761) (lf 53332287348761)) (lf 3244301)))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 1138821) (lf 1138821)) (node (lf 101715094462613) (lf 6346382602065745772560) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639465) (lf 9297969755648862617644) (lf 3825639465) (lf 3825639465)) (node (lf 761939) (lf 1153030365385375752) (lf 761939) (lf 761939))) (node (node (lf 92919001325703) (lf 3375457) (lf 92919001325703) (lf 92919001325703)) (node (lf 6641602578041397330052) (lf 7526974227183351070744) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564847) (lf 123157382692916) (lf 1564847) (lf 1564847)) (node (lf 1089999768121016482) (lf 17181098006) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 25840603750407) (lf 1008889885857701912) (lf 25840603750407) (lf 25840603750407)) (node (lf 11745468587) (lf 7527028272577902870556) (lf 11745468587) (lf 11745468587)) (node (lf 1925323) (lf 698139315498287116) (lf 1925323) (lf 1925323)) (node (lf 130307497500845) (lf 17181884534) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268876947) (lf 963869287243235380) (lf 10268876947) (lf 10268876947)) (node (lf 16308920467) (lf 100066161770526) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 1071946881670430756) (lf 14430134419) (lf 14430134419)) (lf 2072701))) (node (node (node (lf 2483200005) (lf 3260711) (lf 2483200005) (lf 2483200005)) (node (lf 221195) (lf 7379454313390888255504) (lf 221195) (lf 221195)) (node (lf 499763) (lf 9298122878036193493036) (lf 499763) (lf 499763)) (node (lf 6241755165) (lf 114358605185036) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379454317793767399556) (lf 3162479) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 100616656707719) (lf 6715371531134182948888) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736550504451858498) (lf 138550679928886) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876133) (lf 108862657576996) (lf 1876133) (lf 1876133))) (node (node (lf 96217938911367) (lf 86865915412510) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304812884133) (lf 810733699129049116) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980237) (lf 698140415144149006) (lf 13758980237) (lf 13758980237)) (node (lf 1958119) (lf 1153049058962374692) (lf 1958119) (lf 1958119))) (node (node (lf 17044108140563) (lf 1135007169977540662) (lf 17044108140563) (lf 17044108140563)) (node (lf 101716973625493) (lf 123155906297886) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269854691476) (lf 936857584546742342) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 16577847487))) (node (node (node (lf 1543626759) (lf 3522875) (lf 1543626759) (lf 1543626759)) (node (lf 1302559) (lf 7895990169053459496976) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 963865983540789294) (lf 1466523) (lf 1466523)) (node (lf 53332555800657) (lf 6125057700878335901710) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 42334217707533) (lf 3375485) (lf 42334217707533) (lf 42334217707533)) (node (lf 7046766631) (lf 6715425574329711493144) (lf 7046766631) (lf 7046766631)) (node (lf 44535120453641) (lf 112163608428616) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 118759604551736) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389073414974177288) (lf 783720896249823267) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 61026049777679) (lf 9298122869240100470812) (lf 61026049777679) (lf 61026049777679)) (node (lf 13624729743) (lf 1044920335634071572) (lf 13624729743) (lf 13624729743)) (node (lf 13724936101522781798452) (lf 9076843028238220197958) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 118208171548823) (lf 1135017065582231619) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104703966975552176150) (lf 810740296198815784) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164807) (lf 140753058881640) (lf 135804116164807) (lf 135804116164807)) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368227) (lf 918813493921579024) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 8264961099116549947444) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 17181081620) (lf 876645) (lf 876645))) (node (node (lf 112710479126669) (lf 963849490866397200) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104447402149) (lf 9298059816646293913624) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125705) (lf 698139315229851656) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 127557845188696) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 1135001672419401772) (lf 12013707411) (lf 12013707411)) (node (lf 4362461201) (lf 6715398556030482104350) (lf 4362461201) (lf 4362461201)) (node (lf 15101206733) (lf 14496784472) (lf 15101206733) (lf 15101206733)) (node (lf 16577650871) (lf 8781713156148537688168) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 1135030259721961539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 7896125290236420390952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 108860778528776) (lf 6510288969) (lf 6510288969)) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1204359) (lf 1204359)) (node (lf 101715094446217) (lf 85771570872336) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543129) (lf 9297978762848117375020) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608356753915930) (lf 9076770936559321677832) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (node (lf 8412526040113556504708) (lf 6346391613663047041048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 963870381587300406) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 7969732112650693017622) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365067) (lf 1134996726496591896) (lf 87420906365067) (lf 87420906365067)) (node (lf 15772016811) (lf 6715389547731715719196) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710733) (lf 747682759690207244) (lf 59928551710733) (lf 59928551710733)) (node (lf 1067481769849749676) (lf 8707610890496253411364) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 86321931657349) (lf 12080144436) (lf 86321931657349) (lf 86321931657349)) (node (lf 29140480991253) (lf 1008893184392560670) (lf 29140480991253) (lf 29140480991253)) (node (lf 2007251) (lf 828753601303609382) (lf 2007251) (lf 2007251)) (lf 114852565098911132447113276))) (node (node (node (lf 1122437) (lf 3178801) (lf 1122437) (lf 1122437)) (node (lf 1269899) (lf 6420241635954756255760) (lf 1269899) (lf 1269899)) (node (lf 516123) (lf 810743594733699118) (lf 516123) (lf 516123)) (node (lf 16980386013) (lf 17181016076) (lf 16980386013) (lf 16980386013))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 127005875364007) (lf 92369177608216) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 1135017065582231616) (lf 14430052551) (lf 14430052551)) (node (lf 7047274567) (lf 129753378816036) (lf 7047274567) (lf 7047274567))) (node (node (lf 6420178585566483398790) (lf 10940039198) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1062944631225090188) (lf 100066027552796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323533) (lf 891797947900542990) (lf 130306155323533) (lf 130306155323533)) (node (lf 1990771) (lf 8707836071577133973542) (lf 1990771) (lf 1990771))) (node (node (lf 30238650327059) (lf 117653516083264) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 6715389554328785485864) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 1098987171132375110) (lf 65426915254295) (lf 65426915254295)) (lf 16510730430))) (node (node (node (lf 4764917767) (lf 3440961) (lf 4764917767) (lf 4764917767)) (node (lf 10551960982613777399822) (lf 7379508356586416799760) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 109962840309806) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 8707836058382994440206) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3825541157) (lf 819738699360550936) (lf 3825541157) (lf 3825541157)) (node (lf 57730333810761) (lf 123158724870216) (lf 57730333810761) (lf 57730333810761)) (node (lf 15503777959) (lf 114362497499206) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697043081) (lf 810742495423397932) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403384938639) (lf 6420223629252828135454) (lf 131403384938639) (lf 131403384938639)) (node (lf 114362766901390) (lf 891797948437413910) (lf 114362766901390) (lf 114362766901390)) (node (lf 16980549861) (lf 1153056757825585222) (lf 16980549861) (lf 16980549861))) (node (node (lf 100615985488019) (lf 13691543628) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 819747495453573160) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270019068102) (lf 78074452492296) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3178761))) (node (node (node (lf 22541666230281) (lf 3178833) (lf 22541666230281) (lf 22541666230281)) (node (lf 29140078370853) (lf 7896107262643771342864) (lf 29140078370853) (lf 29140078370853)) (node (lf 1135011022027194524) (lf 963869282075672628) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 942147) (lf 8707800032884510294036) (lf 942147) (lf 942147))) (node (node (lf 112711552835717) (lf 1134996725959720976) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716168319113) (lf 117657945423896) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399305) (lf 828747552714588168) (lf 14027399305) (lf 14027399305)) (node (lf 16040943787) (lf 17181638744) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 918829986595848227) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362412049) (lf 8264925058224903012382) (lf 4362412049) (lf 4362412049)) (node (lf 15101206673) (lf 15838961772) (lf 15101206673) (lf 15101206673)) (node (lf 7986913337) (lf 1153056760107286632) (lf 7986913337) (lf 7986913337))) (node (node (lf 48929945346069) (lf 5829855753602429288464) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813337) (lf 138549740404776) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272279) (lf 129751499767816) (lf 15101272279) (lf 15101272279)) (lf 3195157))))) (node (node (node (node (node (lf 548869) (lf 3375385) (lf 548869) (lf 548869)) (node (lf 48929945329673) (lf 684626312492679184) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772715033) (lf 9297942734051098345516) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441666201) (lf 1153011673687425032) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 79791760605864921497911300) (lf 3490135) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 99517413531813) (lf 123154966773776) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309039) (lf 9298059832039456702516) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 101165136543766) (lf 1876131) (lf 1876131))) (node (node (lf 7527046286980976582794) (lf 810737553325326360) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1044936279962468516) (lf 711654507326717980) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035209) (lf 1044920334828765192) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429788191944845590572) (lf 130857722298476) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 29139004465157) (lf 11677491246) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691405331) (lf 7896017198347805163550) (lf 3691405331) (lf 3691405331)) (node (lf 1008921229187940496) (lf 2097307) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7852597305))) (node (node (node (lf 729663413244969092) (lf 3195173) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 972861642219094152) (lf 711647910256951312) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101716973658265) (lf 1135001672419377196) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728667) (lf 8781713103371979554824) (lf 1728667) (lf 1728667))) (node (node (lf 110512261177481) (lf 3178857) (lf 110512261177481) (lf 110512261177481)) (node (lf 88858040197222780681601030) (lf 7379409281792660979736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646725) (lf 109963377180726) (lf 1646725) (lf 1646725)) (node (lf 1908965) (lf 9002839852772854530070) (lf 1908965) (lf 1908965))) (node (node (lf 9731956871) (lf 1008892084880957468) (lf 9731956871) (lf 9731956871)) (node (lf 7315234853) (lf 9297933718055750565916) (lf 7315234853) (lf 7315234853)) (node (lf 12249124497688531386380) (lf 1044920335097200652) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 201218077835366) (lf 8560181053094384680996) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 12147957909) (lf 918834384642531382) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337380) (lf 9298059819944828796958) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836757) (lf 1071947981182058534) (lf 14832836757) (lf 14832836757)) (lf 1153060609204256956))) (node (node (node (lf 1220741) (lf 3391797) (lf 1220741) (lf 1220741)) (node (lf 10478164998020038606860) (lf 7527046280379342618640) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548467) (lf 7527091332868290822190) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 90169483231246) (lf 16980353229) (lf 16980353229))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 9297933715856727310360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 1008923970718318656) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 114360350015526) (lf 7986798663) (lf 7986798663))) (node (node (lf 1140973577) (lf 783718705078321192) (lf 1140973577) (lf 1140973577)) (node (lf 3154468903) (lf 1008892084880932892) (lf 3154468903) (lf 3154468903)) (node (lf 14027415751) (lf 1098963530759962638) (lf 14027415751) (lf 14027415751)) (node (lf 16577880243) (lf 9076689898154307928120) (lf 16577880243) (lf 16577880243))) (node (node (lf 84022336846697872777953286) (lf 138546787123235) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 7379481348182792060968) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 1071971070926241872) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195139))) (node (node (node (lf 13355786375) (lf 3162439) (lf 13355786375) (lf 13355786375)) (node (lf 855771350710796430) (lf 819734301314039824) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074909) (lf 8265105211006091182126) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474257) (lf 101165002326036) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95118293049483) (lf 684626312694005776) (lf 95118293049483) (lf 95118293049483)) (node (lf 57727112224777) (lf 918817891968090136) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399367) (lf 123158993305676) (lf 14027399367) (lf 14027399367)) (node (lf 128108541542568) (lf 17181491270) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114358941237384) (lf 963864884029186092) (lf 114358941237384) (lf 114358941237384)) (node (lf 1071961176664227982) (lf 6420241643651337650206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 11007123492) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 8707908156658962727000) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 14362001443) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 918826688061112360) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 8559955857719852957704) (lf 1777753) (lf 1777753)) (lf 3522827)))) (node (node (node (node (lf 548883) (lf 3522841) (lf 548883) (lf 548883)) (node (lf 10330573028832560988168) (lf 83572547584016) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542169) (lf 7896017206044386557996) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622395033) (lf 1153022668803866632) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 84122371432583) (lf 3490139) (lf 84122371432583) (lf 84122371432583)) (node (lf 125906229469349) (lf 6346382606463792283672) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292319) (lf 8265105214304626065460) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 127553416003606) (lf 1990891) (lf 1990891))) (node (node (lf 25839664226315) (lf 900803493190197272) (lf 25839664226315) (lf 25839664226315)) (node (lf 1400875) (lf 6346436651858344083484) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 1098953084124430344) (lf 1679563) (lf 1679563)) (node (lf 130307900154029) (lf 135255903092846) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182836931263069331460) (lf 819754092724666420) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16308936883) (lf 7379517371482252951582) (lf 16308936883) (lf 16308936883)) (node (lf 1990867) (lf 972867689868099620) (lf 1990867) (lf 1990867)) (lf 1693418338057388088))) (node (node (node (lf 2483101701) (lf 3162407) (lf 2483101701) (lf 2483101701)) (node (lf 972878684850651272) (lf 6346436645261274316816) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717040758936) (lf 112161729380396) (lf 101717040758936) (lf 101717040758936)) (node (lf 8389402717) (lf 78074720927756) (lf 8389402717) (lf 8389402717))) (node (node (lf 7379454313395251101828) (lf 3342697) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 9297870665461944008728) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369609349) (lf 117659958689846) (lf 15369609349) (lf 15369609349)) (node (lf 15906676901) (lf 1153040261929697302) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 783713201077731358) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739125925) (lf 8264925057125391384604) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432139) (lf 1107970729880502284) (lf 14027432139) (lf 14027432139)) (node (lf 1958123) (lf 8707836070477622345764) (lf 1958123) (lf 1958123))) (node (node (lf 12147925125) (lf 12215148598) (lf 12147925125) (lf 12147925125)) (node (lf 134702322573461) (lf 8265105202209998159902) (lf 134702322573461) (lf 134702322573461)) (node (lf 2007261) (lf 1071957876786708536) (lf 2007261) (lf 2007261)) (lf 17249001711))) (node (node (node (lf 1543577607) (lf 3424567) (lf 1543577607) (lf 1543577607)) (node (lf 990895282651873428) (lf 783705504295010320) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564843) (lf 9297978763947629002798) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 130851414065166) (lf 6510338079) (lf 6510338079))) (node (node (lf 42332338626565) (lf 3539321) (lf 42332338626565) (lf 42332338626565)) (node (lf 57727112241189) (lf 7527055291976643887128) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 1135030259721961536) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 17181229094) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361882121) (lf 11275624488) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449600047) (lf 112160655638556) (lf 7449600047) (lf 7449600047)) (node (lf 14027382927) (lf 738675560972320788) (lf 14027382927) (lf 14027382927)) (node (lf 8389566579) (lf 9076770970644182138950) (lf 8389566579) (lf 8389566579))) (node (node (lf 118207768879251) (lf 1008916274136809539) (lf 118207768879251) (lf 118207768879251)) (node (lf 93694038668630720082395158) (lf 95668786282536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 1071984265065775208) (lf 135804250415303) (lf 135804250415303)) (lf 3293443))) (node (node (node (lf 11208417415) (lf 3342663) (lf 11208417415) (lf 11208417415)) (node (lf 352291) (lf 100065222246416) (lf 352291) (lf 352291)) (node (lf 8389107741) (lf 138550143057966) (lf 8389107741) (lf 8389107741)) (node (lf 140752589652184) (lf 127553281785876) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 95117487743109) (lf 783715955024183312) (lf 95117487743109) (lf 95117487743109)) (node (lf 57728185999369) (lf 1134990677303099416) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311039013063) (lf 138553498501216) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108407095464) (lf 134154378182736) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 5570207763) (lf 11543273516) (lf 5570207763) (lf 5570207763)) (node (lf 3154485265) (lf 7895981169550786134046) (lf 3154485265) (lf 3154485265)) (node (lf 1513254010118275088) (lf 13288824902) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16577880247) (lf 1153052360986968152) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026205551489900690) (lf 15033172003) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925142) (lf 7527172394363048755240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 90169080578056) (lf 5973401673) (lf 5973401673)) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 1204357) (lf 1204357)) (node (lf 101715094462601) (lf 6641530507245635469328) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639449) (lf 819749694476828716) (lf 3825639449) (lf 3825639449)) (node (lf 761931) (lf 7969930263337716285448) (lf 761931) (lf 761931))) (node (node (lf 110511187370119) (lf 3408225) (lf 110511187370119) (lf 110511187370119)) (node (lf 8412526040113757855906) (lf 7895909108658213191704) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564831) (lf 138550545711156) (lf 1564831) (lf 1564831)) (node (lf 1876069) (lf 6125057705276382412822) (lf 1876069) (lf 1876069))) (node (node (lf 81604190059559036492267526) (lf 10200834072) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11611234443) (lf 92369446043676) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 698140415009931276) (lf 1663115) (lf 1663115)) (node (lf 139104127393965) (lf 7305658340891777351716) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339626131) (lf 963869282075697204) (lf 99516339626131) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 900806791725056030) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777875) (lf 1098968479434702884) (lf 1777875) (lf 1777875)) (lf 14020088513050675347516))) (node (node (node (lf 9463472261) (lf 3309863) (lf 9463472261) (lf 9463472261)) (node (lf 1286299) (lf 7527028265980833103888) (lf 1286299) (lf 1286299)) (node (lf 499739) (lf 123156845821996) (lf 499739) (lf 499739)) (node (lf 8389369885) (lf 118756651761676) (lf 8389369885) (lf 8389369885))) (node (node (lf 1006739467) (lf 3244399) (lf 1006739467) (lf 1006739467)) (node (lf 127005875314855) (lf 756688304577249304) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027664485213765386246) (lf 918844280247222336) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 114360215797796) (lf 1892455) (lf 1892455))) (node (node (lf 10671480967) (lf 918821190502998046) (lf 10671480967) (lf 10671480967)) (node (lf 130303739076749) (lf 98966515908636) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832771277) (lf 10403037198) (lf 14832771277) (lf 14832771277)) (node (lf 16040911023) (lf 8560118003799113007142) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650343447) (lf 112155286831139) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025317) (lf 9298167906335885885470) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 972886381565771846) (lf 1761367) (lf 1761367)) (lf 17181884654))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 10551816850382935736334) (lf 95667175669776) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1400987) (lf 1008901980485582894) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 6789140487533087719438) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740957888517) (lf 3391869) (lf 24740957888517) (lf 24740957888517)) (node (lf 31338833174537) (lf 810731500105793560) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745223) (lf 9298077857433082495048) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 127555697705016) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724190736521) (lf 783720904101576748) (lf 79724190736521) (lf 79724190736521)) (node (lf 96218744414351) (lf 123155772080156) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681615) (lf 10403102742) (lf 16040681615) (lf 16040681615)) (node (lf 16980549875) (lf 1153049061244076102) (lf 16980549875) (lf 16980549875))) (node (node (lf 100615582834823) (lf 963882476215304259) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407757334) (lf 7527082322370501181480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 1099009161364930670) (lf 118211661586583) (lf 118211661586583)) (lf 3514795))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 1400995) (lf 1008885487811166224) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 100067638165556) (lf 12684992669) (lf 12684992669)) (node (lf 827459) (lf 7674737328758622568468) (lf 827459) (lf 827459))) (node (node (lf 112711552868493) (lf 1008885487811190800) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716168335497) (lf 112160387203096) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147913) (lf 10402988040) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 129756868477016) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 95662008434734) (lf 14161191059) (lf 14161191059)) (node (lf 4362444841) (lf 783713200876404766) (lf 4362444841) (lf 4362444841)) (node (lf 14027432081) (lf 14496522328) (lf 14027432081) (lf 14027432081)) (node (lf 1112522164304265398) (lf 9003074085033454960744) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1253401) (lf 16912769148) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 112161460944936) (lf 1515577) (lf 1515577)) (node (lf 53332287234073) (lf 114358336749576) (lf 53332287234073) (lf 53332287234073)) (lf 3293455)))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 1335431) (lf 1335431)) (node (lf 119307280490633) (lf 6198817656675055681552) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825541145) (lf 900814488306450476) (lf 3825541145) (lf 3825541145)) (node (lf 1810643) (lf 1153040260990173192) (lf 1810643) (lf 1810643))) (node (node (lf 92919001325701) (lf 3514795) (lf 92919001325701) (lf 92919001325701)) (node (lf 1368103) (lf 6420178589958019465240) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 1008906378532094006) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 8560027923010472411158) (lf 7315693605) (lf 7315693605))) (node (node (lf 96216999387275) (lf 1134990677303123992) (lf 96216999387275) (lf 96216999387275)) (node (lf 8633859947400709554314) (lf 774704902110019612) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 828747552983023628) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930401964) (lf 1153012775078117412) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516339658901) (lf 1135006073083625524) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638464533) (lf 10603724830) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728661) (lf 891803996086911014) (lf 1728661) (lf 1728661)) (lf 141304224719085))) (node (node (node (lf 10000375941) (lf 3211569) (lf 10000375941) (lf 10000375941)) (node (lf 1286173) (lf 6641602564839673528336) (lf 1286173) (lf 1286173)) (node (lf 1007679) (lf 7527082325669036064814) (lf 1007679) (lf 1007679)) (node (lf 15101304989) (lf 7674584201973245181964) (lf 15101304989) (lf 15101304989))) (node (node (lf 13624254603) (lf 3309941) (lf 13624254603) (lf 13624254603)) (node (lf 6715398561535624495238) (lf 6420241640352802766872) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503794375) (lf 963882476215304256) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 134151425392676) (lf 7047274535) (lf 7047274535))) (node (node (lf 1187857) (lf 10603749406) (lf 1187857) (lf 1187857)) (node (lf 1062952877763674252) (lf 9297978754052024352796) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15906611405) (lf 936833944174329870) (lf 15906611405) (lf 15906611405)) (node (lf 7852679219) (lf 1153040263003439142) (lf 7852679219) (lf 7852679219))) (node (node (lf 47830836371475) (lf 123151745310784) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759956) (lf 774711499179786280) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1107994370387132486) (lf 65426780905495) (lf 65426780905495)) (lf 17249050849))) (node (node (node (lf 4765048839) (lf 3473729) (lf 4765048839) (lf 4765048839)) (node (lf 855771350710796430) (lf 7527082309176361648144) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575917) (lf 7896125293534955274286) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457315920) (lf 1153040261392826382) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2751766537) (lf 7896026202248525037592) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852041) (lf 138551887888456) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 118760544075846) (lf 1908841) (lf 1908841))) (node (node (lf 79724123619464) (lf 94562295316515) (lf 79724123619464) (lf 79724123619464)) (node (lf 855780147877691534) (lf 6715371534432717832222) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130855844003982) (lf 936833944711200790) (lf 130855844003982) (lf 130855844003982)) (node (lf 139104664461493) (lf 8707836094666878156880) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118208171532435) (lf 13690830915) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669479) (lf 7379517376979811090472) (lf 135802102669479) (lf 135802102669479)) (node (lf 972895731106496662) (lf 8707502788712033533960) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211529))) (node (node (node (lf 40133852274697) (lf 3244369) (lf 40133852274697) (lf 40133852274697)) (node (lf 88253503491431971867082756) (lf 109960827043856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 1008905279020466228) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 8707908119275567382548) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552966797) (lf 1134986279256612880) (lf 112711552966797) (lf 112711552966797)) (node (lf 128105521160357) (lf 123155503644696) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638143177) (lf 891797947497889800) (lf 15638143177) (lf 15638143177)) (node (lf 1071986469458493610) (lf 129757942218856) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1220629) (lf 918829986596020270) (lf 1220629) (lf 1220629)) (node (lf 1369129474180087848) (lf 95668115193886) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 123709085556937) (lf 15973179502) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986815065) (lf 1153056760912593012) (lf 7986815065) (lf 7986815065))) (node (node (lf 31337759301641) (lf 6198790635077291409424) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655861) (lf 6641611587432091074604) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 135249057988616) (lf 14564384969) (lf 14564384969)) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p33171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150429a862aa1cb1a9c87243e78d8612e21f1c3e307ce1162875c67310cd0f6e1ed8458858b09d416250e98d4e1baa046c6f50e39022e04580010119439e1a68728a1cb13ac37250e387be0b12870c6c910cd437e409881ea1bb09b436482aaa0631b44818507784da07fc1e590770115436e1a582a8a1b31f9486bc85710de420286ac49704c5434e2c685e4a1a3224c41b50cfa0ae229a866c34d0551432e3988694a193180481750c78e821ac434a50b9879a42e271fc02f005638fa363c6c70b7e12ea3f1c8930fc5431610c806301610fce36c806709990fc61f8844d07e5430e01b81572125430635286eaa08f09ac82350b984da42e23fac8c10fe942fe2e884cca17b005c00981eaa177004c0f650b98d7e016c15550b78606142405950b58afa19b21e2c28d035e0f061e28447078142ce25e85dc9fd301cc7f450b1834219142da457f8afe1c8a7f9c4951fe542be27d90ad8d4e1b92855c46308ba117c60a41f383e6399c1038ed483e708141058e6c83df07cc00e81ee9bdf37bc8558ebb05c63b5a855c2e705de3aca6f7cdfb1be60b946f750a984e6010414a43fb88260fec2068adca14f107c20d8ad6a14b143c2ae50a382e606c2391c6390c1219b238fc7230d061c7a41dc8bd10754286322824c8b3f167c315509f8176040284ec7410ec9426e3a086b10ec90996225844504c9426609880268e4b1c942ad4fdd891a0faa128c23704a122be42b88ae86571ab47ee428384d600cc195828284a319141285097835a0efa84ac0bb0279424e05d81049f6f08e47db862aa123066484542c78db60b1a847c63b0cd9423631c866c90ab110c4328854909f232c427508b8c8a3e1a7fac4931fe9422611b8250a10f02ec0815085847a08dc081506784ee0c5c013486780a6419a3e2c7dd0f8a219c25c50838b1e1d2a840c6c90973126c25c507f808e16d283ec38b08b141ee2258457067141e613a86d70d2941de15590759f361f72839c5030dc941c617b86d700ca0b0a837c087104f209c46987de90832304420506d8dc60aa47cd88a6907b234441e506b8b2e18aa834d05710f9419e24d84b9010e419643388d10fb9418e34a87450c55418632987c0a0bb1aac3cf87190a7e41742d4866ca0bf13fc372505d8f3e1f0282dc41d0816328282cc4610931232646d878d0fab1f5446444b5893612d282bc8d110cd415682a8ec905963aea82ac2e105aa3ac2829c26b0505414603180ac8b331664315504f80c2019c2ae47978f2611a43cb504d8d961b92825cd831aea1dfc6bc50498fda20a2823c39f0d3a00d41425045a08a05440a18e4ca08b38bc0a58e34a0871d843d4426783aa099a085c4970f75041e083801502153e7e2478f9ea0831dd43dc503f846612240db825aa07b1d743ab8694a07711b4382879a8c2f227444f886084c708e4131452d8f561bd43e445278a4e185c29650398b8a40de4428820a06b191c3d547c98f521eac3a086ab0d2902d6139803b0d660edc17e829a816702d400980b28f8f00443e487c68a6302fc29881049017232c4055033892a1ef2818c27507ba0be416248018d3a0a0a3e8c7d1100140be2c685e0a05b16742d7862a86af03041ab813ca0570f843bb502987261162813c6410a89409627890238d9e1332810c38b07d9407e1398049004d40762c6862aa037190431547fd91a61ff245ac8d11169175e2a385d70c5535166a2862aa0331ad402484b0a02f234c41350158e821dda809c3f9156540462e884ef0999403e0ba8458818b08f4062500d8512009a7ffc54f0a9a0d923ecc8230cba1f64450481d9ffe2072805c6af0e39402616386d70db61ef2803c275058d40160bc81eaa00705cc0f548198c7e2062800c477049d3ffe47188949ffb06ac0cc8026834b06540d280269ff70a2419c4ff9862a0d92127c645049d3fde2a885591db93fd611c813b04c93fce39d87ba9fe309d436e82c68fdb23043f64fef99ce1efc6744fed846e192c12947ff91721ffa459c8c111653fae6778717186d3fa636e82c49103238c4404fe79026225a7f2c8d7112d221e44f8886910b1f544424fe1846e3f827c5c6491f153f863258fe09fc70c547dc4fe188f609427efc75308d21e627eec6f50e353f6e3ea884f07a53f6618a83609faf1b3437246ef862a1c54145833a8ddb1bb434086ee9fab1f5c46f4fd3818e1c047e54fd191ae3f062338fc09f9f114c1b44fcd84ee09e422c4fcb862a0cfa7e4ca7f06f630aa7e3c5130c553f1623c87170f593e8e3c98fa29f871dec3bc8ef49f831e4c31b87530f313efe2408fa49f7b3ea424c4fbb90b6204e46c88129f730a1c23883389f6f05ec131484791b2211a7dac0fd05220d027d9c4ad004d3ec61c58faf862a11c422c4fad846218dc1224fab82fe08327d4c8d710b53e9e239819f1f0d1f6e3ed88810b893e961c283d29f4718dc3cc4fa1834e08ba7cfc23903a6098a7cec8251f37234441748638fb2218a451c7c5114619fa116c09503ae08b27ccc173004d3e5e11c82649f2b16342da48d791b2235a7c9c8591f23238c40e4f8f818e0cfa7c6c47106753e2e11b80ff103311dc12847d78fae20627c4c47b0c96093e11b81a1049d3e1e11b824e9f0b08c4318846104893e0e119864f090a096a330c0a9045d197e33086130cbd3e0637f84570c55) (ReplayFast.packedGroup 6 0x41761e590d687e7019c1f9902320ba088c8a38eb2a2c302fc081515f94d2071453e515d871a05f28aac4b10a6a157a82ec067204641728a5c7fd100941a617d8065015d395653781c515092976324824c8f971fd43e5421f9e4241a410f82230b523adc72a8165078229747598e6507463afa8a2c4b122831ac42da513b85d62fca834ceb71caa41a479081650ae229f4862ceb51d7216ec7424e599d623acc8628e5921ae3ad287bc6ad225d43a675d878b1d6543161e58e84a0d300f4033914aa0bb0fcc8a24f2380ce408a790cf2100ce025472b85610d9643da790ce5720461a9c82685609caf3adc72b80672275395e75b8e5722753c6e28980c49e2f36343154e5985b23aea72bc03d229515c601e85709cab391c0a28e308ae3018c2b890230d4e429425848d18bd617e45784571a1d2018c75b88d104324314056813f22aa452c2b882f71cae3c8c82e8f208ae30b2475b86110ca615c472c8e5520d2411a2b8c57110fa3e6c82b8f171e4e411c78d4f17a2b63c5c8a0911ea2b7015c1a586bf0551456636a84cca2ab018c8a5913b1d6d452e26686810daa157c28784b091a343a4031914b11a245528abc6bd097241a6834857091a33adc46882c91d660bdc8a951558162085c759514ba216451675d8eb90efe3b0288bcebb09ba3ae2874c063222e43148a290230ac21b2c874511780c60b2488b914b05f6408c8a9ce471d6a3ac48a8c059219541b68369046a297445c0318eb7228a0864056813f229645328a7c6ad096145367238ebb1d6a417602c86bd20b9452e88591479d761e0476051459d721e2c75d511780c645148a39116a29318942ae5147a0461584365888ca28b3adc03183f7060e232c89dcebb09a63ad288bc3f700c63adc88b902322633ae42688eb4a22f0c1c46588d0a1b7038401350cba08e1b241a5906c9e5b18ec33848d191a23c942698f2ca0ef411c364834b05a241b643788390551417e36b82c2a0bb12e44358853207715c43298610a0130e8c56d4fdf8c7219c27dfc4971f2d238e3ff801091b307b40f888d3891e3e5a468c4dd09a23c9a465c6dd0999230e36990ca918313b489d48bd85ae41da45cc6bf20d9229634c9130913f1bd482e489d84ea4022449c04d222d224602890da879b017c1e646c789361b1a400c26b1001223e3c9903a911b1a9c82f42458462091212bc23304ad0976119825c8f3b1e4c3ce428184d60a0213fc26b04fd0a161358284848f08c4123424184620902121c2310485222e1fc8fbe84b708cc12d425984660962156c26d05590a9e13682a68977126c25d42a984da0aa2432c7931fbd1e663c987988f371e4c3cd40b990ca02e2411c8651045206e432881a901f219440747e7913e1f9a43cc89f1139215e44f8878901b227c40647d390ae1f4a3f2c8570fc91f3e44987ce90db224c43647f791261fda3f7c8930fdd21de45e887690e322f443847f9917a1fe2424c8cb10911f3646c87cc88872364221487591b221d2422c8e31089212e471884a90ff22e44614853918221fa1c4c8d307111fae46987ea8f8723443e1467f914a19fa30ec8910c392116445861c8fcf223c30e47cd911a1872221c85308850e26422838881731f9c05c40118f9a00423e5c7cb00211f0e3e180108f9f1f3c00847d38fa60042850c23721410f9e02c83e6a28718fc33650b78bfa4232840c223216d41c613a907085071a7c141504780be4202133c23904cd0b961729046a02301c4808435780d60d5a40cc237103105f611d817c863f09dc18f42c384ea0b0a160c2750581092e11b824a849b08dc1264253846e094a14ec27305390a6e139829a852f09cc14b429984e60a6215fc275057d0e5e13c8396852b09cc14a42618472098212fc23904bd3e8e2378fa2a2171b64885503180de40c2820c49120813fc60398ff09f8b191c7e2514180b2017c72a513f8a7612c289ec58d0bb90d0e0e58026867b0cf42248342a27700f435884b10b5f16bc2ce9104a0db0b5483651398dea1c6289bc6210ab943b635690ec9f6312347d8513582f207c2899c06505ee438a41cc857107144c617586e2a25f143c2a2506d84da0d34836512d807a1404862512ba19e1b8a894c6250bc9449e13a83df0db60b02892c50f0ab5438e13a90e2a2330e640c545b1893644622cfc5b10b3d448e136835505510aae13682aaa243050404342c780de09d41f482c6a23f1af425c46758cea1b8a7f4c2751fd1447601682070111446e0998026a23316ec25d50cd84da43327f4c3dd1fd1445e35f90daa22b02fc31550e38db6438a889c6f70c5522be3f288af0dc5444645787e4a21f1cec819510da0ea020a279c07109e5166e2cd862aa21701c42ed84cca21319042da51078de61ca2458c8d311614416287862a8fe323443f848b7918222da417c82f0701214647188510885439636790e4a20711c41e150db84da0b4c86d51018d46023286ec7e510ae21bc25bc49b096d435e02f90d721b943fe13a8fe8a1fb084c05850d7a1ae20e287dc4b9107b046c3fa886a905f20f441750f98da20bec87bc50321d1200e4688802a1eb18942ee50ed808643b2879c3b1075a116286cd0d9011143c6287855ea1a31bcc38450bf82da0722279c6cf09e642fa1e6c49b079a1b1c86e90d110d943be351804309d643b62a184b08a83)) (q (ReplayFast.packedGroup 6 0x9a914c1210189489e1438304a44b0e2c1df52238ed2222a910c2b507d5215e42b8522a43718fc90d521f8f7e19ba90ec1b3044d486e40c8f87007e039c0c88026a4330a7c1e8520388d2480a90bc84f1041485635884b0a4270b047f887350ac1484636b82c0a41f18fc7c3520788ee481a906c6d30f91482e31e91e6919f218c467520991ae1e62903c63f23894816357829aa4070ea442488db0f31480623786370e021e6a8ffc19f077d47f614391f923f71e7c19d51f9850e0ef28fbc58d0bbd47d60798fe0a3e7131c34a51f18e9a0efa150c2a107a147be2be8670a3db181433751eb834e0efa8f4c63923cf182c85a51e580d6009a8ddc6852375478e2be8fdea3c3237c43c8656a39f124c8e751df8bd6197a8eec1850489476e46b8864a3b30f0c229833aa3af06b47c351d58e0a2d628e9c1bb07a547461c28850a38f471c29251cf82523e5a8e6c60b239718e433751c98bfa19ba8e3c877102d215e42b88de8a53237443b8528a38b03cc84451c3902620228e0c33906321c628dfc047229d46f6355876523771a3c38c51b9855e0d7a832c63f211112ee02884d90d92022483284baa36f00ec14c4f2389ee3c8a8dac04d028e020a7ccc0691f3146ce36482a8a363454c0a6906ea35f05d41cb51ad80d63caa8d5c02f029a41bc8ca51a9829a022a8d3c6bf234b1a7437151a38d6a13e489f4eb980d63ae28d0c0410531467e1cf827ea33b0b7c35083a50106466e41382848e5b011439647438e860e5a8ccc6b5009229f28cbc06f07ba0b128cac69d22a5464e35e84db005e1a748c651918056219a37ec6fd063d43fe34e86b921fe454a890c02b009a44827f4c2f11fd1463e2e884e9119546364578086905720ac142518b86aa40ea8c4c4e7227d461e35384fb227d41b6024906ca27f010c89f51858d42454a836c2f520d9460e353916ca303155431550cd8d8a43328bfc56f10a61f82396c2ff0d520ed414d472b8d4a1b9233cc72b0cf21cb28bec6c30056053c433517b8a221bfa8bcc38b07dd20d63ff8834a2ef1a9c27f86eaa2eb1b3c27590c0a2e741d415445058a0a1bb28b8c6d10dd545be037906ca2db13ac258516b8dba0b0a8b4c6c300a600ac0a784b920ca02128b3c0650161459626986e2a2c71fa406f5155843241428a9c033064a414a8a6c39f050944ee359829aa2671a0414c513188e23f2a895c1a71f29445e0e7817ca1ff405c45486e2a1d315c441250cb8cea1b8a862c59102f920ae41587ff031541de01d833ca0db1b443548a7d858a0b0c14d8fb1053106d60da87c2945329f450481b9145141a635a8298852b00ec14a505d807a140c0574be387ee0fc41e58be28b630f747f885b121fd40ee35f82db05514026364805f069a41b2795c35d1d7f1b5c8034eb986ba417a759c02703ba04f22d8c2af027607ba2d3c48f07dd166e2d3859a80bb01742d84ea18a361c62723c65b0f9a225a41ec05907ce0d4441e4bdf87160eea5c7c39321051e0e18e86948a1318942af421f9c8e087c3c182f722663b045c785090da23ae43bd8ebf0d4a1b9a5c7cea11e551e0e5c784b3043e3acc80485091d721e0c5ef5009a1d23cae2808eb89e5318a42ae4f2789661582792c6890e313c8605e831e9d433aec874877f22663b0274fc5f90bd62bf2723ce471d62087c281821f099e2e3c8a882d51d752e3e10f8ea1043e2e3c74f4eb58d963a725efcbdf1d853a8627b8eb49d3f14042768f2497bf2f7c2b04b8f843e13b4793877f171e3ca274ec6a30dcd3a6e24884589d333ec42174e858c7a1e92652c83705592fc64098f8497bf1ebc7604ba3908a20425c7cf2b15e31ebc2b04a0d8bf217ac5064a69a25612e233ac8a70ae3415c82343f38dea431a10fce470cea019410f8f210cea019410f8e991d6e15c410f83f30cea29a403288cb05ee3ad475b814b15e2453475982031d712bc60a58af10b76453475c4a6980ca2f7c74f806511963a6c35e8059097221ac42982f71d3a052c81d46759c8e3ac433a821f0ae20fcc742904710de20e436480591746098453483c7171d2e8e5788bf1038a2e3e1a582ac8ceb19d47918eb494d329a45d181b7194929a60dd81b9171d19d6723857107e619d4865821f1d4241545344ea18cea0fcc164915297e309845534675843e019c33a8bdf807a02c2534ca69228e2d8e55c8bf103722d8a534cab917e206ec5ef46759d6e15c410f83f300ce456426686b7059219d45348165013a1a048aa4a698296282453e81bb037229a274bc34b055119d674f8e971d42015c1aa82a910663e6c45b88a70cea1ca2790c2fb1d3302c401b81650165395e22283f48f971f2c08d43f387e61bb472b4e65807a396635384b087e7395c1818eb30ae2395c181821f07e63a142d485ab1d7e0f0473281fb20111a5e36686ea87e73adc89880672046445a10fce47218a0fcc790821f006e15c434b9077044641a475a8e591d663ac4168905c9cb3088c74c8eb494d328a48a38a688d2f088c01b8eb51cb21a5c0518eb322763aea34bc06500b23adc05782c91d761af40a584b910d6415c42988a70ade1b8c28d86969cb3088c72c507781461bb274cc0591d3241dc74b46978d2e12c274ece9d1d321e2c74f50c587e63c842b890c4a1973a5c02b8e9b1d3e0b5486550c5a18a33628a3c48f04bd) (ReplayFast.packedGroup 6 0x1f8c06e818101051ca634c82ed09b61af445791208e1300a42a6814d065236e417687090fbe20c441f8381068a011c6a885511a7a456c8da8d9f03f2081436b90071aba0f746d547098c5208ec3118627047a405c141901f1e2d0a5e004814d065201dc03c8d930052112c22b833f0c52188c2a287090e52147c6e28db500920bb475b826b232a209441687e30ab2058c69f804d052e46d2394c6290c4615140a6832900ee112c22b833f0e51210e27085591b711f3e41687e323511c2631486230a8a00240a6832900ee364c2258457067e1c24394c169148d1c26029814d0a3e371402482ed23263ada14bc029046e291c50a88ed0a3e033402387c30302354a004c29700f2364c00486cb111a188c313907e80130b7c34f915310521fb40a6832900521c2406f80092362133c352904c8e1300a4023851f05be1a7c8a9882d0fc616a43608d531b86081c8d491b509b234fc2ac8db4852f01e411d823d203e0ca42258457067e18a431182970d82151461746c18d9642ba14bc6cb0a3e42bc75b40799b2600642258457067e18a4228862308aa189c7c0807906c21b04164870905be0bb417487291b2a373c6d786a90da2438c14b47298c4618a46c986271f02115c228807906c21b04164870905be0bb41748728852f1a5414b874a8e53006422a86270092011c68d8d911b16353c36886a721c6148434a874b218245d426784fb1b1a45a475b47098d820b2422b845100f20d8431186290c4e3e046c9801908aa4afc3e782e105ba341c67e86d10d4e438c34a874b218245d427d855a8d8301e41a28d9300521b0442187cf064e1a7c8298825116a1c241a286f30e521b0c01e845708a233c467f81511ffe340a421c843007a33c2451d017107d210e1948381107e405c14187cf809200f467c4709807a342a360c45708a201e41b08365068a364c01492bb1a521b0434f9053104a20a445a88410702115c228834502a605346918d2b1ffe1bcc39486c31a411b0601486290c46189c6948d1b029a0e0441f88430fd61f8c0238d4f0a42020c004805301be3c5c28f854f1d6d148611d823903ee08140fc8d8b1ab20f740f54079a57601e46b3434f808e353a03cd2bf257601e41648cfb05be0b8416186d11a0d01e695f8cf70d824aec6bf86f31a521a7c141882911661c24290851f10824af441692bf029a0e041a7834d1ad205341358d291b2600a42258457067e18a411b80471146354c2ad8ff1164a033403c84cf09d643fc6e2407992de08dc59287e31856232c4ae8ac5030201e43e7495d83ee076c041804f1abd228e2258457067e29240af823916e215ec2a7857d1ade30ac61b84d90e7b193c93f46c1a57e112c22b833f1b264aec6bf8d290c4618a43138f810052346c678869f05be414c4128f9b25821b0468e805121991b063798d1b0d3e00a416f9053202e22a44128803217e349c36882f9200e347c68d826b0032112c22a80470d4e34541dd8695073e1cf44ae88a30d821dbc69750bf8d721b8c26784db09c634846928047231e232c7f88d151a2e16dc1e3804f03f242fa960c44b08ae0cfc5e052bf807a364a95ec35102860e02956c6d10585364e11d823d203e112c22b833f1a5208ec11e92bc9a53364c9568d289b270c941948d929a8b35141a8834b1b4d351631486230c4e34ec1a68d44a57308ec11e92b8a57b25b401352bb847608f480f52b984e6009a95bc4850931259611d823d12ca009a95ad2b30a0633ee95a82cb05be33ea95acd8905a633e2959d2b305c20b546c452b39b220b2c6d252b18d7a219a957c23b047a255c01352ad864e346a955c089236a014c689854f1a414aa60dc8258a087190c23a9042a3331b740399198852f0edc14b52a781b6091a952c2af084a0c2a951c1a7084e08aa950c62f1f7a1e6a427c84f10b91bee37d862aa53f09dc13a835ea53b1914061862aa53718c48ee52999fc200fc930529783be0794013529586360d92949c7590ebe1a52948c48f03ce098a947c48f03a6097a946c1d504c54a2e24781e304bd4a26318927aa50f18c493d92859fce196a941c63124f63f9c32e528181f6094a93fc25d24fb207432d5129a252158a93dc46b01a2091a93cc1270992158293bc09102cd49d623d87a8a47b192c91e52618c96498278ece051e660b6c78e527381ea49c214ec6b30539499e325926686cf1cec1b1c367089e0d8a938c1a121414936239924ca3c301b4266488f8c5a4784447526f8c0a42d2936c2af07e149463ba925098e710442028c72a4d712543dd52698c7e3e9a933c19f24c1499607a8fe0a4c718f43df8670a4c311ec7c351e78c7e479a92fc0f504991e763a9879d11aa236c42888490645497636d82c0a4b7031c12552598c5e219292bc5750cd94956305866ea4a701ac15f525183b60fba927c517018949360cf824aa4971abc14c51f182fe47c2924c63f2169491e3a391aea48b23247d151c98c724722921c57702c949062248445088e0abc1b087af07d948fe32187a88f3b1c14319879ca47b11ec3d5523b8c66223a191c44106460e9a914c517245148e615d8fdc8cff1f3c33f5237825a0d7a91ac38507fe480a919c287071a0eea918c63d08f21efc24887ab0f721eec386920ca11f160c847522b81de48aa917c315025a1cec24a8364a45b1b44372522b81c6))) (q (q (ReplayFast.packedGroup 6 0x18a431186271e2e362c0298d3105f240c48718d590d8e366267fc87d0fba415c19283210f9e00240da8cf11a161a8c1748cff22fa4aec6ca91010947128c698d0471b11128e365823b047a09d401384a30dc93436880855a99ff0c9411d823d203e363243ec3250f9e42fc0da8cf11a1621f40298051009e367c6c68d5d257240c40228dab1aa20ba4102808a90fb0c9401587cf217e06d46788d0b010e021416982e910fa367c6c68dab20621cb46ae81f91aa121f617482d3064a1f3c85f81b519e2342c004823b047a15bc43e905709721b0c80f8d891b2a33fc6c54d0b9a4e341c6e28db9217e014c26a802b047608f480f8d9105be341687591b099e306d46788d7899ff0be475a46978d2e1782678c00919e213ac35186dd0dc933d60439075219933ce028910d219933c667886cf001213ac4574cf18f9e06d422b823b089608f46938d071b4a05341698cf11b9e407c19c8d9106120c946d88a2e99e30144169814d047608f41a690cd106621041c08325203e36425ffc15f1461088611d8237008a0ed411081b094d30ba46d647cf836a1f3c6bc497f9a3a369c6cf883d1a751f3e11e823b0896115c3e7901f067123b636888ec92fb295c53c895986da29223e7c7cf00112556361886691db0be4373483f8d461c7434486e48f9f1a8c29c871d0d1242ba277d04901bd0a5e017802b1a3509ae17a86e6836b002422b823b089608f427781b5203e0ce404641b5801213bc37a8297099e115c11d844b08aa189c11e86ad203e0ce40da8cf119f2340c192803305c2465426984dd02a220a467f8d050fda1b542ac915919e6058c2e7807911d6146c34a87210eae1d2a0dac44b08ae08f411d8297203e0ce427784cf0472138c17684e109b642fc6e18d231c7e3adc6da826b064a46542ac9159104a20b40b18d3f0ba21f8c4768a21016e01346af81b5236913be11d823d203e13bc14b823d04721f3c6788d0b19f2340c19282e1232a05444148841257a0e04679834502d204f23e7c23b047a138c17684e109b642fc6e18d231c7e371c75b8db5064a4654414882d10821f8c1c0834d1b4209d48c780271abe011c0c08d5289df0a5c267800908ae112c95d833909de138c26d87cf1a4a346c690802f0a7246fc2a78d150b5237646898d2d009a46740fb81f921811f3e35d8d7f0a9e0bb43e78d8f107e35023e7c54f05da112c22a8cfd0a72011c2d483c30f9e353c699883f864a465445192bc8f9f115c228854f06ca053401582ed046e1f3c1928d39016e01341a88b3101b630fc41f818507bd20fe06d818312fa25fc3e347cf829a00ac17687cf0fd6405c6cd8d39016e01341a880dd12aa25645ff81830f8d1f3e0a6802b0fbe20fc0c092bd070234d48c78d448d77053401582ed0c52188c3138f171b7636dc192919519fa011c414882d1aa216a442087e31b7a0e040c08779068a0d346ae8dbf058e367a277c44b08ae4aec19c8297001211546788d0b19f20c9417091951052210495e8cf30a9e33fc26b8d0519fa011c67a85a91a1a0f0c1d28c1287bf1f7c0414297a5760a5a046c6ad01190a5e14b8cf705da0f7c35d802b029a1f3c79584ef1b96363a277c44b08ae0ce411b854d09de3ffc5a68c2b01b615dc66a47cf8d7a014c80880871b1e1f8c45686e30d3616a46cb46bb85da349468d869d005e1aec69086bd00a629a235dc2ed0a9a34ac7ff86b9027e1b8c88887ce852f33dc17683df217e0a5c35d8d24852f08f411d901f19ee42fc1ef82971e56359c6988dca9e570bb436f86290c46189c78b91ab21fe0144026804f1b76367c69e8d5d1d723cac83fc3dd0619372e17691ab21fe01346e585591a81359627484cc9a630bb48ca91ab21fe20b4026804f0fc646a40fb81ed1aca156469a46bba0fe4aec68d869d005e1f3c3f188ad0dc61ae435d84e91a5634c42e791588f9f1f3c04381f7009e43060f68d16a0ff08ec11e901f20fd42fe0a9814d1a450a5e0158296a0ff346c690901180a6464a7ffc54f09de115c225845108aa0d946ec8a3514a2351436e9007119640442e783ef05e20ce4539836d148937660a3814d1a25375e314855a9b67017c45c483d816e050c41e4db18ab2058a6d4c05921f5366e170919487bf002422b823b089608f41ef8cf10d5a407c19c8cf905c243fc68586f50f0a3434688879f0e35352e02390a2811b14e404647cfa55641fa1efc2ed0012115c11d844b047a1e2c3c2877f203e0ce469887cf1a5a36c46cb91ab21fe01440268dd71b52351c1ef8f2a9a630bb46978d99235643fc029804d1bb236fc2ac8d488f9f08f411d901f05da16cc7ff8db31a62366c6a587cf23293ffe3cf8ffe9a9708ec11c81f70402081c6a583e103d541fe04591a902a6348a7ffc6ad047608f438d871f0d223eca6e0cdbf0f5e37026d7c6f520f1364e3568a1483db08ec11c85d103d934a6148833899fb1ab427c8a158a7212c24aec05305c6082c04448b38c521b2c367855a915f1a8c372488d8d4e13fc8b84709904e020a14bc2ed256100260048d7c8303013c0fc808280f302dc0a180de8013364c004803d19ed002668c80791b2600a40a68009052e1c240c087290aa2350a394c0530d320bb426d86bd23190606029849b029a0ca401480b70e5201240238d911aaa09ac16f8283104a20a441687c30fda) (ReplayFast.packedGroup 6 0x1aee50a84d51b8902366dc8d2109c2138c6da808d0d75285626d84d919fa37221f3cd3907ce36524b1c3b5036a01dc0af8a3a822f06d40048077076a01cc03681170612258c0b18a3a92c700240098d7d0a0b139c6c941179afa045c110c4e71165045e03b800900e61414185806d00e2012c0da8963022e350c2708d3e822f0ed411084e109c6357c6918da11b8600ac05b834b0b56045c6a987dd030108866938d631b4a25146e2802b016e137c08b8dc90fba08840c08d5492c701b4038807300960ed44b18d271ac6350c6d289451ac1258e036862912c6157a1e5cd3f1abe348c6d088e3005602dc1a583ca92c7007c6be86f50d5e1b5434a806d00e201cc02583b512c634ec69a8d130d7e00ac04387dd0fc63e6c45690b90dc6352434d87411a8d258e03983b511c61f747cd915b1ad1238e8908d18916714e480c4505801201b403981b500ee0ed428289451a8a22cc03684c10a9a058c51a48b39a8a13842a685079b420d2c69f450588a20024036845700e60d7c0da807717fd0ed66be82c90a0a28544b188b30f9e002403982c90a0a285445987cf0012258c0358a150c52158c37a85050592115431389630dae141c8cb82ed05be36e46a18d631b22014c0a386af0f9e00246938013005602dc83c829b05320ed41db83211aaa1d2c0fc9127068a046c3f987f50fd61f8403c80850a36133c80c450785da29a2282c2c90c5234cc36786cb0a0e14142ad45079a661b4467d82c90d461f3c00480130536141c67b88e3076e1cb431386230b69238e16988e29a670b2474e47cf80821f3a67dc50719f60b246994dbf80e217726d8cd8f1b1716cc3c28d969a831dd41fa4a158a0e33da459cd6705ce35e23e7c6af066e0a62283ca151ad2019428388b30f9d285628382d11ad5141e1648d8b044636c428390e31a66412a34bc53d2109141e6c5821704460b243138507142a1a8c27b86971e45141e50a8db11b7a36ac16485071a8136ae0ab80089a8336ac05745078592141c6a04dbd91d63ca26d8c2c900c201940338a150c523ad42b14d8b9b1636b60098dab806e00226cec761078523be11d823d11dd36660308f289b17362c47582c91b3202c443e827525693666314904e9b1723ac16486290d5e0a6419b904f001120ae35083a5105535860159121016e0f2e08b87dc854f0b4c1a581ff079646d483a82a69ab33e748294d51808614ec8424d3188ae112c11b823d0206041c020833a9a3708ec11e827500e6009a686d06f20a5342e1668086822f09b43f88f9b05520a9c08b867b037a1f0a421c4d51085341634c82db0dc5340e31b846f0f3533fe7c9849899f301cc8b54cf18be206e46b04c2989a6455a50acd7905aa35a24b1c2d305da3692490cd9b1147228c1c048a5a2222292471c2e91b3920be1a6882f21991c96471818a897708042dd84ba836b002468c8143029a34dc0308cf6801300240da88eb0e4923be343802691d71ab401e84fd14291c960da872504ea21f2459c03b25711f3e6b382dd1ad51c960da800908ae112c228823d04724aec19c87cf12421c941b08dd7027a23ac16492b30d4622cc27b86ea91d704fc4758c291a3123ae47592ae8e4b1f3c0da92bb0896115c19c872511dd255e31486230c4e34841928f1692431f3c392844b08ae4aec19c81b511de35a41a68d7e91df18a431186270ab234844ab8f168f9f112c22b92bb067206d43e788ef1242255e192896d10f925166a1834b1b4924866c4834b1a7123be6b987cf02a2114422b835f0e4a112c95d8339046e23bc4ab8921064a032c6c68d891a72015c08d87f7106e43946c492b322b63642477c87d036923ae51e809d177521f611d823d10f91f3e0da823b047a1f3c43ec03d004d1f3e6b9845108ae0d7c68e8d1302960d2c0b288ee8e4b112c22b92bb067235cc0da80090f9e21f49598151047608f401e8027128a258c6b383250e4a029c475496392c630a61928d66928b112c22a84d309a236446e485a90b560c946e88d5507860e944ad487d801206d435188b320e51f3e25986291a3a346c3e78d270a0614842ad47cf8596134c33ac675234d1c9611d823d128a009a384c4b31bad0d3e384919e836b1f3c1a78d0319e236d40298725217e348c0da8d0b0c52156c2ae8c2912ca368475c887d0592341475b4c298f9e33c40da8d0b0012133c290496585a64382392c23b047a407c14b434f869e146c0da87cf19e2342c004862908ae08ec225823d203e0ce4686434f847608f41a78725203e33e243ec2f51d711c9667887cf0c52156c225845704f60ce400481b50f9e33c468586a30d96440425086e48a431a8c826434f801206d43e78cf11a161a8c1a784cf09aa14848268dba8a4318a4392434f8f9e42fc00481b519e2342c351834f1a42148416482d319fe3472290c23b047a148480f8d1a8a43014c01784a3a2fe021a1a7c87d069e112c22b827b0672128c4b284a71851128e225845704f60ce43e790bf047608f4256802702d223aa1a7c02b0f9e42fc0da8cf11a16002431484570476112c3118627047a4aec19c8f1700a6128c1748cfb1a6209d443787e5010a14841a780268947014c01590bf0d4645f40438d950fba440482b84a29a8318a475a855a9a671a8c67fc6d10dcd21f63e781b519e2342c192887d0fba415c67f92bb1a63)) (q (ReplayFast.packedGroup 6 0x9d494f897b069635a2049cdad047608f4053802708a209d494f89471ad20d2c69b405d88ae1144313823900ce024c03280630122023c1af85df178e2d8c25140099b5a35f402e82970011017602e8dad02320ed46be862700ce019404c809700c2018c2ef826b036a0a5e2a1908484d7114422b835f047228c44ff8a1f147206e4251405d876a04641f98009036a1144032845700c20d7c135805d00ce189c03185df1afa08e44a28297094628d404a8a288947356c1a58d34852f23ac28384d309ba36da135c0670c4e018c2ef823914a228c452a8a23012a33c4501405d87e600246be852100ce017208cc26b052e019c27a811887e743b46be43cd81ee1c621e5c1b71aad0b0605680af04460c1a14bc02919ee0a5c6be808d1b3223ac6be42978a0209ae0148cf6823335f4046d0ed0011017631480610ac500a66be8029011a133c290805d1bae35f416083cd0051017604684cf1afa0174014408d9afa00a4351826b011a1b3c08c426b84d602360468d6e84d709ac01490ef1af909ae1e583b50582023400481b5052e09ac025801f1afa00a43518d210056021c3ee8f9b1e5201ac6cf90cd1b761bd4365871907ce1a521e5c3b50582023400481b5052e09ac6be80290d4645b214bc04b1b6a346c038806d079509ae28d802921ca002402581b5011a0ed4690802b09450236014808d04d600ac0168d150b56349414b872d1a3e16cc3c48d2c811b09ac0178d671afa0b0411b823d011909ae16080291afa0f34384826b1afa00a435186f507e6150c38c43f3858209ac6be83f300a60ed409f80870fbe405c11b823d10ce19cc2788543021113c66be83b506420cdc8298d6687e708dc11e81030e2e04021f3c6f512c509ae0048d7d005212cc29e826b07ce01a40358053076a06d404387dd20ae014c4b284b71ab616ec27f8da287cf002400f86a30d961bd434a86290aba15cc50a871884d7014c1da81b5010e1f7482b8f9b1afa00a435183f309e21b4443386730d8634ac8d8826b07cd14f66be80290a42014c1da81b5010e1f747cd86a307e648b4278c4b312fe35148d943f380a606d404387dd1f3600240358d7f219a35a21e6c4fb1b250b0600980430011046627886e480bb1b3c45740299afa017401484cf21d900a60148d78822f051c043402980ba010c02e8d7d0a86046468d802900ba0ed411b823d02124214190813f022e200441687e3010e01446b44117a10a04fc6be823d046e042419b83211a360ed46c48051105e021c6ca87dd1f36224c08b4029823201746be8237047a00a4017802d0a8643b408484e9066e363c6c58d4e822f156408b411980ba01dc6be8119005200bc01682c10aca150c11b823d02120cdc6a790ed0b56142a160cd7d046e08f42a18109066e3adc6a78cfd1b6104666be8237047a010c08c813f0a86040a08cc2c1008604641da8d7d046e08f46da853d0d2e05640848d3d06420cdc0268d8d010e209c40042c180860ed40a982c10fbe021c0298d6e8583405c0a9856500ee0ed46be8629046e188c313823d0a8643b4084850b0b520c8419b88011e2e365c02986bd0d36021c888916482330ed49584117846e08f469c808d8a860cdc084405d876a35f400481b50026012c08b811900d601a4160808d079a0fcc68e8d9f1ab6369c01586bd22fa021c6d087dd20ae017467e8da287e70ed4004811900d60b046be8117011a0f341f9802b005a34846958d151b661a6c2d98d2c87e7002402581b5076a021c3ee8f9b20760d341da86bf036a219c6dd43cd8012012c0da8d271b4a373c0158cf4811b0024009808d079a1aec6dc43cd89b61f12160c1190aa2002408c806b022e06d41e682c11b72349c6d2802b12c90b0608b8119079a0024034804b036a0ed416088370fc621b4043802b005a348468b8d150b561af402e8d2485830ed408b8119079a35f437a800900d201ac025801f036a112c31183f30d7a219c25c802b10d61ab469182c110a61b4c3d787c91d4215ba1f9c3b5022e0464004806900d6367c6ae90b91b810f364218dc509b636d2160cd271a2e347469784db0799046608b8009009606d41da8d7d07e61abc3638db91a7a348405b802b0f8a44843ef87dd0fd63e6c3f8915b1b3e01bc6ae811902360d141a88dbb0dea1b5c83c82c1056a1bd402586290c4e157450a89570e3217942bb857322bd285637a801f12c7112c31188e30f5e1f22471c45108aa189c3a5879f0f710b066be86af00121bd483c86d7003e004c0da84550c4e0a6c14c82c10642037c28d876f0e324a4c3a547c589c236d426788b28d8f002402581b5076a1b1c26d86bd23221af426d83b51a261f1447146c78012012c00981b5076a35f46938d4300561aec04387dd1f361b1c6b1806f1b4a224636488908d8f35f46a18d270012004c35d883d1b9e1bd40da804b076a00ac04387dd0fe2415c05b83f30d5e045c00f80770896188c0d986c700ea374c36b90790f5e1f244abc6f50c521c642ae85730ede1db42bb915f02310fce08b8009009606d41da8d7d052e023404387df202e0fcc6dc8957100236321f9c963036a0ed414b8d7d022e0234958800900ee0c2415c806f036a012c1da82971afa045c04680870fba415c00f8d911a4e350c6b191b1107a1b1c3508dcf1ba60fcc6e8408da0f60024009808d09b6) (q (ReplayFast.packedGroup 6 0x18842b1519f8a1e158a8cec6cd0f79425e22983389b2f365c6664ec9806e02b26f8d0971c190bbe03e84071be50b6600a813c85af0bbc16c82d71bf50bbe76482ef1be1465e42588109b8f0c646e3511184c644447cb519588e20a440d483ba82e705cc8c9c06303e141ce2379072a323102c575518f86ca0d7c36b806505893afe0328ebea317078c910511b892a446a8bfc4931f5d45f607c8338a2eb079c1f7516f836e0f4a791c42108e20a1c1c58f229b2719146c9516d8c66147c3cd516b80de44a28b4c649225d45968a485de9b2f345c6cb50979c0e0b3c7124d979ba6363c6cb8cef16ae0c547dc870108c6425a8afc481080612626ddcfad1f4605fc6dd515b8f823b6a44ec497113905ce1c681730775455e22983c2a2a7118c3cc51478eea1ef2893c6430f590d06238834107754486143833ca2371cdc3988dc2a223072c09b510d863a371a883c44f0f791bfe28a872f0dfd43fe08584971f2e43ee2a88ef293e3108c1c5897e8437086c4f84745a21e1d1436d836093e327c46cc50ef892a1cdc1b086db1b2942e63218475217127c66e98ff3062a11c43e08d8f1b2e0acc8fe870d0e260e3c4f850eb8ece443a871c7611f8943861bd8c38a183068c1dd50bf88c20f5a85cc7610f5942c63b38d948437109c6c7418f8436098a0c4c4bd0ac100160c78005031142be0d3838d20dd426613c8dc4a12f18dc063879b212b3f5427b50858e763722839c8d7102611c431b8a1509ee1e6c22980c720e541ee18c8458868707441a1507980c202ba6e0c0ff1b8141ce380833e9a4f1d34693506f8396431209bc137213141a60d990c8a09f18042c690b0a09718dc3cd4e659cca3332824c48b04b940ee09c911aa07308ec1c68faea06b18dc2378fdd0489407e3e0856e9b9f04d46e750118222122c6b44fffa4a6484a7eecfd51f453ede0d383ba9e570a448434f23835a0eea78bc1970352009a570c41d080a2b8275ac45306c13a86242841d19fe1b1a74eccf507813a5e23990969577106c20e8aba9ccb224c6e94e3f834e0f026ebc6f50675227644e806b1f2d374e1ba8c6c95f706ec106478388a6112422b878295572bec0e28aaa9ba3114c22483bc9b9f04bc0134dcb8326009a656c2631f6e07c25c9cae1195a06e45c9474b871e1d2a022c3bd077e011414c480d901a21824f8c9f10d29372624a813b1ff1371e28a86fe9b8b0e340134dc388e23ebc7e6838f0d29370632482529b7b1f3c1e14dbb8e9a0f0a6c6c7731b191d161b08dbb06c91756819862b0db21d142ea87769b733e1c6dc90888f073f343c184589897120c6254dbb80d60b126dcc03f020936de5f4837318ad36d61438308989712046254db3892a3fe26d8c38f08b136b60e282569b571a1434087769b4f0d041e143ab88e20eaa6d2ccff207d368e01081f0979b0df41ba8bcc9b4301841304d9f81820c7a6ccc37b186d0eae19d83ab08b1365e23883751b1e31b41438d429b2b125c3de4d93835a094a6c8c7370d29363e1be8bfa9b1b1dbc34a4a398c8a28e26c5c31922f536262408fbc9aff218c24c4d698ca209726b3c47701fe0cfa6b1c73122f5358624784589abf06cc1144d5d883a126268bc4731a2d356e0e28d558ca2096a6a9c63724f5353e1c58d228683114c1a04d4987060efa2d3c38b0b4d351e2398f869a8b0a1c1864d43862a0cea69fc035233933ce1698cf2854f01441534c29829630a2682c6bf1a0934f611b929c9a77118c950495d89b22572191c465064534e617091aa9a6f1af48b24d3585ea45ba45ec0511179026668d809880bb1a8402e4d3386ea2562697c49124a134b609292769a5719449544181805a0602693c47323fd349623391dc9a4711c48fc4d21806a467a68fc2e720213476028918a91a317d4468423580ae3a5a05cc23501710e261388388978f11ac5e344f788de13da27ac63b09e907b603881ec9a3311dc8e24d178c8a475a68ac63d243d344e038918e99f70b548ad43af8d860d448834175875e05d267ac04920d133c6325927497ff140c73248cb80e6232a159c4950e6e0acc7ec4bc78c6a4a9a5b1c63509323eec9534a698c62119c2fc865b1fce4a6a52ad01921da0ce2528d0892532041251ccf87211202ec7fe4a298356094a50ac46f0c6e204c46b824523e23e8a4bfc475034e1d841df497b855e3f724b1c50f0aea157a1ebc63507ad255e249813b04bd251e23b921a928b03cc92648af8c9e17ac0e285c51f06185493e48938f823fca429c1b71f05210e3e0810a905f1934318865a8fe3079c8a347c5a072096a3a1c44f088a0cea392c473049d1c2605b80310e491b1e32881b904b51aee0958f968d2f12348dc456f892e1ee229fc6170cb914f60e9848f07d514ce22984470a430a1c19d450786c20d9405d91e489ef18dc12344f58a1e15d42a243d587aa157a278c6492111128e38b903487e71f6412e43d781a6091a1ead09500da156a1d2c62d0cb90a5e299853f0c550a163558dae84d70f5c21d83d482eb05d43a1421380a240ea08ccf2309ee025c73240998d4e13ac8b680732046025e320850f2039024e0318173042607c202ec3a5050900a62b990a4801300a467b800900ba02360308daa80bb35f402e808d00ce36f2046c4cf011901760048dad02320ed411d823d00ba024c0138d3708a2) (ReplayFast.packedGroup 6 0x2eec999836b177d2eee6008bc506f2293a517cbbb145d2d869a68b6106ea0df45ae534d9446289c1b88a1e96c32ddc1b98b6089e303d42784b67a69a2d9c1ba8a20a69b0db41bd8a22a697193c24283f2a6932d845b58379144d0f4624083d0a68f0dbc513534599fe09729a1c48b0e794d06513836f16d54cfe2028b68a67b15ac5f742a1890e0a821b5c36b06de28ca99dc253004e187c0be527f8c9e121493f53398c4a158a518c8790cbd28be5178a3d06ee28c25ddc37b06ea0df45dd53378bf21e3a99ac64d0b81368e00d8da2945f0db41b88a2ea6670dcc1b58a4286a7122c1198352a5fb04ac7df52aba556219239cc643207a1ea215ec2bd0e720d8a825c46f1026235c27b904b018e4bf2998c5f30372470c363508b82fe422a997c6451a310d4e7c8884b10a2095c1a983cea46f0abc91b4b93a48e1162555caab17254cb6205820e86af0d5c1f151278112209c82942d980c20b640564bafa64e449a555cbaf155545f6144917ca43f125c11b847b1f9a487a0cec0f9033a092a575c42d1db505e61f2817895b32bac56c532b842e098a994c60705dd4c9e010801d027902a6183830501521b920bcc179072d0a36213828d013e0c121cbc747072d4c961c292178912485a98fc13906c506469308191263e4a3a126c649033a093296ac1cd25a9370623b8dc0a61f11dc9874a298c8a11dc07c8a28a64711741d453218366222a126c0fb04994c7e94c8dcea63b118c3cd531b9fc24a64528909325294c66322901ca0c71b6483153178ece1e3298ac63310c945be1c283fd22dd4c4e28a871ca56b4ad42af531187fa0ea2987c1a11b814abe67792af186d128e23c84a2a61b1cec97a484fa586213c135530b870a1204961884f07a103f614480fc9d333fcc74c53098c1a1982983c47908b13f462338fd0a60b0ce437a86af0e314c0e24892fb0e5e1ef2980c70d0e2636326dbc49704723f346db87aaa5ff0ff41e94db78e1a36da97ec7010679474624391d095f717cc57d52fb8d2a363439a87bc81fb03f419c52f99fa6216a3a4c7490b2a0e5a97bc3f925854b7e97b92df18fd4bde20883ff193d0e4e1c983eca5eb0abc2468fd8a5e718dc9744395872a1162978c45521054bbe0d98956a5db190c3d552eb8c86163430091810bbd4ba62078d8f1a494b9e1398275060d4af631b92bc9b2f179c6cb52e58eea443a971c1b904192bae208841715d54b8615e8368a28f12448a352cb8e9a4b2a56ccc7f083a2b6296fc40518e90d66157869706c6114c1ac52dd9b0e025a96dc10d036646468c886969d6b09640d9926d12f61ebc75a52d9853e04341af519188a625ea61cd191187146868d088149fa33f4442d92d78822126296ac39112f50d6e2c8858f072d03061ad80c0a4331d9c90c52d383b61dd486452d185760d7a967c39108b11aa6354829aa59b23547e052cb84f60e9a964c81b11c22192963c81b11c23f0295ed2bd1f814b1642d92c3890212627e9c46f0c6e204c46b8fd29ab712246ad4fd389ee3f4c3cd52c189321d347ee52bf9026091290bc1c50ca20f4c90b825aa57b237c3eb8d24a5730cfc19d804122754a7e020803f077502ae055929ea56b158c25e8586a5671bdc2b1404588ea01143d652b18036004c08250c1851a4302570cae12561462e239918aa3230dec6674299853200ec1dd518b833e462c9264ae195c24642958cae1193d4abe3828ce6a55718542e252a98276255c287873b221e15ce2af919f0ae6442a953c31b01d23c6a7d6c6a90d4a0f02384c46f1f5a1c2427b52a1897a459294fcd9919992ebe0dd81b7175d4a7634786890eed1b6e36d877686b31ebc1ac527784ee09d41b052758a2a407214cc3bb0d660a621acc35907d936463998d90a4a3078c0ee8026a47b04ec4ab922da45a48e6037835ea45b48e41b246fd8c824072060c0c10df9487e325923d1b6e1bd408551b9a37202b28e9c76923a547fe2c685b50bfe43b28f9c5950c553a5e3b08e96a38720848d0c80b041946762af85610a2a47ca4ecc9d9004d462e35991a107751ace1dd86b3077d45d628b81049fb7123c8c54d618716358233fc17f24c101161de86af00890a9621a8fda85470a94151867ea24f01a40f5509f8086427a7eecfa91f453eee1c591749e6f107c1074dc3871634ba6a9cfdd1aa50b5e16b8f371be5365e0d9820c95771b2c8ce40ab9b2e2aec38687130e0202ac74c8009092a0acc6e14e999ba633322ecc5d91b29363e7dd849897d3161c77947c58ca21f125e6c72f23fd086e8e1821081572f3410d80ab17d21c040048e9897d32f3418a821b0156365c90f848d085d2aee6cb84710ec2449a177c4bd0bbd02ae09f8bcd245a086c05582ef1f6235ac67b82e915762fa2177c13f179a48b410d80ab1b1e2fa457582ef193d02ae18a80ab00c201941af421b8436333291cc739058a0d7a916c495179948360eb92389b6f15bc906810a979b2f346db52219b5e0d7a90fc47107560cec31183b70f59486e238829122f9484e3dd87b90e5e36328ffc735252547e6238875f0e261e9a8f8c46f07ad47961748f3785da0b4c79b51ab88de3eb2055c471235634a405551dd87160faa8ebc4211139471603f85fb041d46e60318da09b7711bc6dd51b3898a47da8d8c26300d23e5a8d5c037015546a609b825ea34f))))) (q (q (q (ReplayFast.packedGroup 6 0x222a1bcc9718261c146454d0b80a2342aa1ac6bd2349343626a8d0ca8670574764543182862482a17c139099950b694c9296a5a309842ed85609bbb121423086311bba091a94fc40f1f2514d612985b500861ac429a84b0a01b0cfc19d80bb20192d6e246831507163ec481c823d0f3a4a7c0138b5b25a150ae2298449077524861708325124103c607280f0a1b703b486d4ab3a8562adc2088ab2a857105c20e8bd49b5f0ddc6174da98d5e36ba001cda90006219a85dc01721750e4e1c98d90a85308bc1ec8226a84f16fc76f542588c24ef2947c129251d2fc65f88896a84711742078498a84312443dd53f78bf24fdaa0fc0f306713d0e6f882cd05ce3d0aa0ec5f90cb5506e2478262a83310746c753f7a7ee4432a0bc57524c550560528166855b0ab4437541382fe031c121541188d60ca41234f93a72e3e4c95b489b90ee226a30bc6170931476e8ed8896a81f0614106481da07e20749d946eb86021baa901c4110ea6118c432920311c210ec6bf540d81ea364aa05cfa9256d502632480f504a5501e23d8252a80b03cc6c95403892e4a3292fc64924bd500623a83bea62f1d3498b53ff870a0ffc9fec769242d4fee2998d22a7f3118c8af53f79fce197a92bc63b24ad4fd69ed8e8ca7e718fc33753c98d3e4f221acc49106b138be32784891c5d4fc62498f96a7df199c31553ed88224ada9f5c5e70cb5455e238828722ae3ee27eacfd5178d4fa613782710885471e06991c6a7cf05fc8d553e588de204c46b916d09ed4f8e3a6817f2069425684a8d02a24f1a7c89346898d021a2438e53e18282020a9efc04d029213840434d0d80a600bc68653dd8dc22d929edd3db1d1216f477253db8b7616e474953d9a03203dc67a53d78d3a0b8469b48bd8d9213540a988bca7ab2fec3708cdca18f1b648634d1b8092346c8cc4fbd88de3ef468153d3844602c2109c34d042545ce169814d00a245cc9dc53d180b2447a9e7c053005a081404446e98d961ba2156c8390559437686e8088a79b21b488f4c7398e632641ff8c78a797019417b80aea7930c9c82953c780ca00ec17980aea78b1ac47ca53c395161c1454053c1949228ec1bb8a78a77f151c80e53bd880a4b0a80dc50f2035449e19382df224d43f6031803921f901e611a80790fda20ca9ddc0610159342e0178d0aa77301441698086a76f10042018abca76b4ed453f856715014ed62b6856b19a94ece2fc865ea76306dc244927c9f2b18e42fe8f949b4f11c41438da689cb020427251138d5a444c38c53af8af219b28f5c38b084647aa9d6c8c922a54eae3188a1ca74f4e9c24c53a98472025a9d3ca3110c14e9639a855aa2f71c2c8bd53a38e221d743d653a188ba4b5a96ac64d0bd6196a956c46704894a6e03592ac98530164614495d805e2572613c461184d36b62448daca4ef109496a506f832a41ba6b1c31d1ac5017601a805c91db1a94476510d88ce4a6a399c73322191e7622b80090e02112c19f446d88da1e72283d2770a0d47f623891fc97c706cc5f14eb380d23aca457c769115d0f9e34583e69b1f11846c7439584760e529cfc5d126b94e762358246984f11ac613539b8036004c0845399978e305a6c7cd8f048d445e0c99116a68704449a14fd59faa48ea9cbc4850d8d4e5640984f7018e11c419f845314294e4e50a84f708a63e3a82cc48520b14e4691d8a42a0930444824538f89d218429aec0710999040600d8013020138be9ae865c9bbb193c40888131f22225c12e814b0cb9376e6ed8ddd029a38ba9c6c5b50ec64dbe02184b093ff28cc20e89fe9c9b4dbc6ee81531c994e2e31286210b694e262358244a70f11d43d65385977e4a1c5894a5384e6294a795c47106763cac19f53838c961eb2613c46f184d364e2398d92a70317d42fc8a08a6d701fc1074d61847235825b1c46b16c54d2678b8f86a67b11841234a5384ee0cea50fd349143e0df49b54a1f94a6287a99dc4731e2e426499d4f199e322c7c1ba8b189e330dec1b78b28946f28dc99e8a3494a3192c7f080bb14a1291e5238a74977701245dd4e0988ea4a4c3d64e039e3238241658e029e330b7c1698f18a6ff4d7c95b537d836649f2984c427034e4c229bdc44d0785445e2c89116a6c709cc9b15379a0320f0212cc64f0fb2096265cc5f51971336e2fa8cdaa6ef2dac5e38b0681e303c4013537587164dce24883eaa36f1abc8db5117871a445a9b8c771221d4dbe0a3814b1bed4db631786310c5a2d429b5ca2106ee4d229b4c62f0c5a2a0a2d2c015002604f22ccc5a50b314d9e2b58cb6a6cb11143de4dcb807e372a9b1c2750609476623891d8a6c30fdc24c439389221dbc1c94ddb828e050c6ed535f88c2117c2318b26829f053c9af8e35028237da9afc1450292376a9aec81d04b5053e7268e2f029e377293ec64f24fa096a74dc38b1d354d5660b8a67250e2ce251bc56d0ace28da5ddc47126a92d9e5b38bbaa6b74d6c71a814d1bed4d6e0a881531bb54d66229844907854d5e0c981a320754d5619e833b007e455a9a9c1d50c0e177a5adc06900d64772529c37b16b5291e529836d148d4d460698b1ea69f18bc3168baca69b18bc8a953478b1a40742a385de9d9718bc3168cc49b8b11cc11b8fcd1b8a1162517c35106963b2a1b5ca2f06d54cce327884497772dac9a38b7686d7) (ReplayFast.packedGroup 6 0x4154a53496d8c16423249ec99b13ee24a488194a908c227a44b6837b11f24bf449e84850ca233fc7ee81b3038a51ec8ee89aea20752a48818485090224f47cf89aea20711847ee874d28f6069c88154a987ee106ca53c94f0d1a1a1c13a82730151266e48c892913ee529ca4292bd295211c44cd54a99252529c97e92c4a94f529c20e8918a94f118448c89e91f2624f2881c27904e6440aa2bc42128ad529630592569a971d3442d8d4b0781528e13c827329430ef4a4fd3e30775477613a827904e6108c8ee84451f6d5276317940b88c61044a058864a93718bc9a694999fca4b52a4bc9af0806246275ecebd1c7238c619483271c613f767ee8498a92b17cc3b4878ca90b08e4a42549388c252426a0c48f04ea09e40f38d40a923193c31884991b1e216443080c71f2221e412e865d021a15940b14933890a1204499548f8c9e17e4a46c62f0cb5522e8d5948982fe3e52a43c5f3238533c63df8cf0a90b125c7e654078c96501a467c499119e1e3a962c9c3258a23e2a41c98512da0db44e154818b2e1502a3fc753126151ce30494728b0b1614391547d85921a34343827504e61b9c82a547b93361d4c4fb54798e2e11e4529545d8c765172a3bc63f275d51d61fc8504a58b0dec4b6518981464d8a282d04b25890ee640988d70771139e34380190a0a139c8c484f50961470e32881b9238551ce2bc866aa8e3119c974546f846e11ec7e6495b92b61d4c4b9546d920e1d4c48e546b82823802a33c73b06c13af619483251d79518e48e899f081e27229b9c27504f24dca97fc38525fd51863b887b6a2571d848955457855e40829e1d3c3149148869108364a89b006c0098102805312f4014517ba34246aa7d2c1c507fe1da42448fa499ff33fc12d4fed834e3e527f1c38b08460efa6e4c63501a6363a6b3c7171acd084618e917a8267120c8e78c4c808301047f180411fda04cc0208250826732841088c4d09063724658942310b6235c207813314de010423d8477196a306c69d923b0e0232a4322944b8aee44ba108c13314de04b4108844508921cec1b24feda4e22b8a108c21128ae3724658813314de3fd45ca864f194212145f28fed18ee103422e92b710b23e4412d81b310c221e4096929f276632bc2b2944b0bce17dc8b284bd194d512e6e48cb11fea2e5432782370cb618b4a304fed8082364a108c04104223f8e6c98c76842304cc537812d0082057c0998a6f19423fd45ca84851b9232c47f1804100ee029c0518ca715c617dc2078211112605fc7f64fe38082328422f845d18363f8c63b413399420dd41bd8c4d0266306a9a4c5e90ada197a784c1b90bda49f21d1c12b04c10926249812904bd01060208b95289632841ba836d14de03cc60d4041994201046d48ca101e6306c1b680419b923134020864b11250106650934908ee092460d804124be0dec537404188e631dc23b8c1b08f632d41248ca11b9232c42428ca90e3e1c147388d3b07460e7c78480411d794d26626944d28c629bc07a8ca901c2328460d845f1f0e3724658864f090a519c44a88a11f22218c12e92b7021a0ddc5f28ca1135e1cec1b182b1269251a62088c76a8cf3724658862d0c9e19742b28567194e1cec0968561135e13047fe43a58ad60e92a32c56d2765518e60d837b194151366268ca11b9232c468c8f8b14de32a42b592818c5a4d2c924c10d1b65479e249944c9b93479c53792491a2a32d49408ca11b920dec60d5461812e32a2924cca124921174940cd1718ed49268f38a6f1942182c2fe860915c632bc653841d00fe3e4c5ca8d17085a37cc94090d4a3cf32849038c1b08be479c57192491a2e17f463b8caf253e4bf45ca545f8bda196aa2ec5750ce1516e08e8f98a8b33e5c8d88a38a8af093c57154538ee21db434a53ed8bda20ba98ac73b25a2443a940d193002e455290dc64f209137266e486331f1632a26e4c41108c621944708863256e12645ca8483210a31326e2c47b0c9606ac9404da986ea29ba5c9c3151ff20d7c7e58da9067104ce18a873b092a0d9409c81331b8a125418a873b06ca04e4099921b08ee08dc9178a6f1b922e547f98c7717264fb46e088d71952514c65887bf262a32d29f6c85b27d9486e22e846118ee2cf46e2d21b1b8915ce2878572a8ab154408554538ad618b49a5810d02220dec6268c1b1b671cec6d94d4b82fe204c8d5480d9a9616d2108c211101a1262a28cf911f05513e2c690b2a5e711749794b939726443aa26cf971f32098aa25cff51899470e24291c304b5512620e84631f25511e3df84750f51511631e87b90a5a1eeaa21c75308224eb26acc7350e5e1a5219ac02f059a01446ac82aa865f0cbc19a84588d9b1b343a38694a8834524859543f8652037aa1ec0bb007e3e62a1dcf97088a42229f0c76123fe42e283ac63d08f63e1c83292991f2e098c05d8f988a5b1b4c296472180ae4332142c2850dea1d5c3904117809a045a044c1f901110f2667d907523690e2637a86d50d2900ae026802b27c105c60b883c9071220140e4509391aa237c7c887d70e120972199c6371b1e0ccc7de43b989ee340c199c0c70e0213d214ec5150e5e157a020c04106660ee414e415982b2424aa1cce9b0eed07fe02781ff010541e60ad907890cf00f403384ed099a025c25841498292219a044c02f009e)) (q (ReplayFast.packedGroup 6 0xc1e16591511ca201841838e3b0ae2055c412850321da417478583030d3e4f241938ed9006a0a0473983a10e5716cc789430785964024787850321d21b2c8c2872b1e25056e36482cb02ba056c71d8e51064a00cc11a80791062146c80b8bff10023c0a02dc06704f60a7c6c1811909da3c0c05780ad0d3a22e4183821700b63a4a2d8c6b904ea054c2708955231a1b8c772804f115a3a4c3f1943d011639cc0fb82070b62174477d4a2f8f0e3b624fbc78b1db127a62c7901a8b5b498467885ad1a29278611b858d0a8123263178753119221924eec47b27051a8e35286a30f49276625885378a6e14bc83543b7876e44ea4e9c017002607c24e4c03b22cd270e11d922b0f3926ce8868fe727d926be246831506be0aec23c89af245608ec96749af88f2123418a879d20522e4a4cfc411015123e6230885910b63e444098f8303fa0912301c6030c5a2fda301c8f91f16180a4a4c45d1291266e300912a9333190c9f0499588ba4a7a4c8c23922fd1b3631c947284f309e4366498d8bfa44f24c4d46f20e9261626993d092e7191c9d14783889e1e0a4adc041167925463878d8a854709b4151494fa36232b2236c79308d925261fc930a92830a7c5f1493d89224bea499c40b23a524c62058afa9253124c91e4923891245ba48ec4791b6d246621390c08d27124490943e78d260f9a301c8f9046e180c5e08a3b08be49cc55e8ea1012e2fe2483c577012e3ca411e823b09923eca47ed0330422514a472c50f0aee157a343d4530f71180e343860311ca23e47c58d1717d62fe45e08bdb08be4a7a47cc631162d1a1e34388e58c0604fc318862d162a239451b8bef0bee197c450886317ce1214a118d1717ad23963168631162a180c3098be7090a345c5eb840f08ba33fc94f81b317ea1d962c685ff05dd1a1e3188b170c2f08dc04b46038c5a2fdc55e8631079a4c3c58b43cd97d60dec5e04347a21e1cec1088d8c84ef1f04820427384c6516c7df418f8c5e2ff2054c6170cb5029e3df9444804b111435d40198c061a1c13b8273004a294c19e8f8d08b611e423b80c7031e00644e480a7124500660c780c7125202a41e6837509060dc43b280f700320fdc1a389512312518a1a3c231018e09d4139879309ee204440d88e11f460e6c1d08851068e3ac23b2c92911fa18dc2088d8e879b24a44c480a78c6e4b2427b40258c061a1c4e183cd014e00921e6c701001209dc13c9307004b00944c2837511f1009613982770d220f34494845b08e2063c4c2848306e227dc31b876525d2239448c402381a6425200fc3f71afd006600c801f004a008c6c785e90c622762472c94f135e1094a53476588c251d2348c477283d1a3624692368c0709d413b86028d0f09d413b94830c071254a3343cd8d221a1c13b827306720f3452944ef806613bc8294269945e393c1a68e48814f51f423f844504d209dc1398495290651e48fa8339018e253c05383f7138624a44ee85e98c6a363a053c68d0d0e4b9c9b180a70dc909a647c89c304d251bc1ba8495130909a609f82688a7b125422c44e78c4a154c2ee447d88ce0f5a1ddc4bd28810ec630193ae84d300640118269258a51e4081426984ee09cc96284790671085623086350489063e0c7899083d717a4417418f933e24a40c789e9131a12044ad418f925202a44cc899f03d6085424783b104d251b421289491a8209d413989950bd6063c9958e0284d324a40548999133e085413985f91a8209a21d8c929015226644cf8215091e09d413c82730a7a0fac48381e70bf209a64ca9485105e11f48258896842b24a40548999133e07ac318947f090a08541fb878926fa4dca10ac0a9133224a44cf81eb28fe12144ad41eb8c6223942308269206a4d3446a88df11c23e4443c886325aa4ef44ca898d1a8224c4242864f291e09747c1805502da424a054c93d0bfa02a449e892903d60854881827504f20eeca5183b104e626bc23084812586352c7ee43bba92e09d413c94a3076311143ba83ec842b07ac054893d04f209cc7f68215077a16cc1dd4215927a02a47f6847112e6112c054891d083a24f43b2892916c6025c4f041eb927a07ac3b384e7227907ae054893d0d0e00640128693042a24a449e81eb126611fc1d8947b1b063f32499c3f708c212647ee885b0e9a266a0f5c3b1015224f4494868700320094349876503d608523b2c485090225046a089b283d70fdc230849910b6204c2c685e1036607ac0f3894119fe184c8ee824507671d34a4441eb8b1a178431c8277003e00940f58239290a125c31590f307664e2a1d8c3f7015224f44948461003200949f3891d0eca05fc0d883b10eea52144d98933128206dca128cff10b6184c95f476587ee1a1c3498f950e9a1d941d9891d003e00943ba9485136607aca1291f710ba1f543c684bd0bf6274a9f3c0a9127a24a43438019004a1a4c10a83f708c209e4139877528f6521449984991fba216c3a6881327ce0f0aa3dc3b107663e52881c0a9127a3fb63438019004a1a4c10ac76503623e52054c93d125202a41fb82150846440c7f6874d23bb11847ee89f6a20711fc9468932842b1a1c34987650c0a3e5410a91f709cf139c846495b8c6e118413984991fba3ef46c7885b0652412c4ad49e9882210144c6499b9026522a054c2750d1a1a1c13980a90dce) (ReplayFast.packedGroup 6 0x82c45d84cf2799000e35a8049021a01e47818d83000637fc06e82f300ca346c53e8ee50dae0164787820b099e447c41e886b1c7622dc3e783af1e15082e1799019278e4f6492140dd800637fc35a810d00f23c0c766834b19f620c441b87eb10da021477289851de213f44759019227e3c2c28d8e3b028602dca1f408580f23c0c76682d50d6a360c43386d506c60aac17e8bce80071ad402480791e0639cc6c1814705da021410281f9040e3b647498efb00063b3467d88370fc64f7c9dc8ef1099e2762001c3dd05e23fa403782bf058a3b941a286b709b6000a042c2ed1b060f24766808501ba3b948cc84e905e205264fb8efa81bb021426782ed236a1f7482b804d223d021617691b50fba415c1e48ecd028e360c80c80851dca1ca44c28f0b0a723bc2042c097119501e67398d8304ea394403c8ee5023237fc0168147010a3b3400682d31d8201241cf80711d2607e40b682a703023b643ef82ff0ffa446435440859b0604646ff8147005a01340398099073e010c7608e3b05be0c9405b808502360d1467c82f91db2082c69088272369021605b802d0fe61fd43f590170fc2037413f8185005501e613a8e511ce60214778918709f638ec01880791d9a05245ff90191bfe3b04181834f1df5052603c8ecd230e38ec05b814309f61a9c28d85391e1650fc3f487ef116a20b41d78f0f0dd20b2417a82831d8101e68c38e3b016e050c27d86a70d92003476088b320323c2c28d8329287e01e43f482c9116a1ba41d78f0e810b09d472880590d4e39cc0a5837f0d9602140a482dd1d9a00343758ec085bb1a9c17d41499ce609d47288059029602141bf86cb0aca37fc0b3802d09aa2594766830709723b64174820b279e052450487df0ce6089480b82dc89730be48bb42dd9b060b72183c2750aca059c6ff8e51029639cc6c18efb040e0c1c5048ec1044e012469a40858966360c267850309fe37fc77d802d12ca081c76680850fbe1f7480b9057097212dc33993db05bb01bc818906d1db23b0416e914c86ff09d42b28f2685f70bec8b8414989aa052213ace7304ea01a4030806d00d63a4c6ff8ee51d9a0034760802d02da07e4025801305a612ec77d837f1db20bfc8bb86a90d960e64787818b106a43321bfc02d117a3bc410591871c76053467986c11e1d09d613a8ec106fe3bec27f90190b2e360c80d44d1a7a63b621bfcd8304ea3b041cf837f1dc90e7e02484eb2046025c8c1437f84ea3b041bf8dff1b0641b476682d31ce6081c016805109b243621bfc3010a061bb213ace73001a3b3413a8ef1230e153c27d8e3b1dca0c0c77d834f1bfe0bec01e9078869f0c9401a82df029a081c0298d3f01063c4c3ef90171a4223b476c4303864a00d487c8dff05be0534029888d05f23b64105834e84eb39cc0068ecd04ea0c0c77d90f91bfe054c44682f91db2082c2d48e731db20e7c6ff827b1e260f0469f8a0500a608942798ee4860739cc0068ecd04ea0c0c1838dff05f600f405743078bce01dc16f815309be081c51a8a0905f208ba181c5e71ce609d401a84cf0a0613ac6ff8ee505be054c10389551e1e3ae417c8661141d09d62b286d104ea00d4353813f06063bec18384cf0a0613ac6ff81691dca0b7c103805312aa449c69f8f0f1e163c4c37a8543207a1c62183c3031df60c1c6ff82fb025a4a6a183c13f0aca00d403b82df09be081c0b4808b21da1f7c785901727910c0e09f856509fe43e46ff816905be010c87680991e163b9434f83271a190b2e0b6882a8417082c1028efb0b5639ca160c05b1db10aae76c878b01bf3bec2d4805b8f0e3c4a019c597230100366c1800d1dca00cc6ff81191e060aac72885591e1e0d3402d813f02ae248471d405b806637fc0068ee5055639442ac8f0f01be3bc46c181191e0600f4276806704f60a7c160805b09ba3bea155c0331bfe00347728d8302323c0c06f8ef109da0b2c1a58cfb2862052c4198e3b108243b41c083271e15037e0198dff001a3b946c181191e061a74165854d11d63c3c785834d064e1bcc06f8e5119f620c441988b1202e2104868870727920a041bf8633006a480a11ac5591dc9056e2ac8f0e81bf00342a78ee4806701440068ee5059600cc78186bf01be433467d8f0f0ab2394206fc02f10623e6c80b86751b364f242678e3b21da3c2a019c00d21ca3b92006c2cb00be28dc183800d1bfe135426c8ef11df6461c71d86c11e1e433441890170b524614789400d860e133c51b86c900be0b2c01e8bff0a3600cc09f815b1de2134477d85a90b563c4c739803500ba20944148f9b0fda08d41558e5102ae018471d832501be003441581f701620c0c2058ed8806728dc18384cf007a0b2c0198ef109a23bec8aa90810b5216ac7498ed91e2639cc01a816d03f620aa019ca3717fe146c364805f059609ec47591871e1638ec7188283006601e44128e511f3643342a88f0e860f294c1838dfe94a700bc58a8ef114a638ec0a68964962b00bc57dc15312c9294e8c38a379e0628dc78186c9059609ec14f84cf09b6134c26b8dff1de23bec0ad8a53007a0b046cd8061104a39447cd823494a73c0c13d829f1c7628dc26784db09ae37fc77d815b006e14ec160944d2562191423b85ab1f0d19d634e8674946f1a7436482cb219519d645386e2860f0b2c18386751e05))) (q (q (ReplayFast.packedGroup 6 0x3642176c01917990bae00c919c85cf00648d442e580324442171c0190d250b8600c903a826f006409b42df8032373a16ec0191b190b5600c87c8859f006451c42cd803221f2165c019252d069600c81a48587006494942c180323ff2155c01924550a9e00c9230853700644a3428b80323aca142c01911850a0e00c903c84eb006434a40278032009a11ac035059508862c1926284271da4006420b9e3a082c7a082cd1c41082e17382cf1c1508163168e2e830311443dd415b81ea1924095943a82b315dc07a91688293105485341199e8637c478f82db1e69045e2388e9a81bf15e439140dd8c1e4eba05ac7c11e1902662c685fd0bc1022e249930681130a2c6a140879ca651ac71e4085834a400a03cc2b1263d016e0b680550f85014602a80b70f95013617e80b080671a3c38e400d809a37fc0198f03001a43e4766400d80a200040198f030b563bec0268dff0a06016c87e93db0bc63a4c0068ec10e5a3b64168894080b700cc781804d1bfe0c040068ec080a301346ff8d83023200cc781404d800200cc78185ab009a3b043968efb1db216cc3c48f12809b000402380331e060134772809900a1013616f80010b563bec26c8053096600bc0268e9327b6080486e404d801a3b3400080331e0616ac77d90311db201343954051801a3b32026c6a1005e25741d082e3233500ce00085b31e2600cc3c28efa806716ac00040038d0212c2000c0331dca01340018ec10092000472880791e06014428085a91e26021477884d300b5021683c82fd145d016e03c8f0300063b04024804d0002394403080510a0202142d48f130d3600cc77286bd00b61b8a042c2c905d6134202dc0031d821ad402680510a0200047288061009239cc45488a70ffa016c14d80b1015e44b41cc81f702ae3a4c71d816d0062062a02dc04d00063b04019805b1dc9014603c8f03009a3bec0018ec1010a02d4028408582923c0a02dc2f30ae23b32019c04d00063b040008e5100f23c0c6c180331df62304028c7851e2500ce6c184ed20321904019404d8002394403c8f031ce6360c6ff802d009a016c772805109c63bec2d1803280a3153c6ff8ecd00a23c0c1768ef102a6021c3ee8f9b0426056a02dcdff009a3b3403c8f031ce600b426d805b15f63bc202dc0791e06136c0268ecd00a20bb4739802d00063b040008e5100b63c3c0448f0b1a0a1ca4456814d0109022635a804900f23c0c29c8cfd0dea3bec38c87851e2a1e7c789405b8d7e0144024834d117245cc34c8e3b1e16150c19b8158809b01e478182ed1ce600b40018ec100b63c2c34c80891e1e1ae40268ee509b61ca402986e302a605344568ef1010b38ec3f191a3223a3bea026c0791e06022478786b900b63c2c34c82ed00063b040008e511ce602142a786e31de222b43f1804c8113016c78580791e06000c76080011ca239cc75c82f11db208d417684db0d7a22949e7405b80063b040008e5100f23c0c02d8f0f1d720bc476c85510f0e3c5444f8f1280b701e478182ed1ce600b40018ec11b061ae402d87e3115a022477884e102a625543718ee50d36466478982f11db21e2c2d48efa8113012467e8efb0f0a1e2c7898ed905e20eda02dc0791e060bb40018ec1009239cc0268ef1044222cc67e8ee5099e3bec029911c809b0bb401684e102a625540c0808b1dca3a4c1028fe91db1000e0008e5100f23c0c7398035001a1a741708ecd000637fc0448f0b0d5a013445490171b36200402e82e51c760c847898ed90086150c0ac82851de216c4787404d9bfe3c0c170805b009a3b9202dcdff1e060b84042855900b502266ff800d1d9a3c0c170803504f64f2441690170fc622a40268ee5010a469404486b91d263c3c75c907f23590216270854f1de1013626d9434800700347668f0305c200f40018825202e22d4454804d010a3b9435e93d701be46947788ed9099e0bdc83c40859e163c0c2ac8f0f0d721bcc393404d801a3b34170869d1b061ab44758ef11a6e3b9436e886680070b846cd8801279238ec1908f0b0a86430a000c0791e060004760869d05c2000c0268dff09da13f47728ef1130a433c69b404d8006133c0008ec1001a3b3403c8f0305c239cc01a804d028e045c69c80dd0fbe1f8c71d8f0b202e22b43568543100201741908f13050a016e78786b92349000e0008ec1001a3b3403c8f0305c239cc01a8003068a0d4478780851e164f2480b88a900b637fc0a380dc80b701e47818d8320e23b6406f8ee51182016a06fc6bd234a135c06f40dd80f23c0c0008ec105c239cc01a93c9105a1f8c0068ecd022e060468f84e31d263b946898efa810b0004760800d1d9a01e47818e73006a000c1a88f0f0dae0d14170869d0d5a43b471d8143016e366c19284ef105a146c3f184b1002600f416190071bfe0c340c083dd1d25000e0018dff028e021478590ed286238ea042c2e127920c9c4514003801a3b341708d83007a50c471d90ed00063c2c77293c9064e20a446088411e260e0409f93cb145d000e01e800d1d9a0b848768f0b27920c9c412882920ae21044c283811de204fc89f93cb0d620b02000c10d00f23c0c73986b500060004018802d1c7637fc06e8ecd069633ec41b886d010a3b944c28ef109fa44fa06ec6b5009204346c182f300ca346c3e78a7d1dca3c2c36b8f0f075e) (ReplayFast.packedGroup 6 0x149406a897508ee092a21ec0df13ea18b4326856b093a031c34d41578d0e054c06f81a10e4a3e24800824f24e2111c22280ed01c2220c0ab821f13c618b44fa421f81be18bc31989da82af031c06f849f093a055c4fa89db127625a43c982330ca21c1442288730a55055e3268867087a19342db89cb0fea26d44438295044a055c10f4295839a075c1a7421f92ea26840ae80a3052a087c13e8952910f0fdc21b486790ce250a441d06f10ae0be412f486d90ae0982433c0c701da0384079872905f20e8a394c49d125a1ca449b443d8f2610f2343c15324e61a1a42bc123023a009a343c15310ae219c326868710da21f6119849d093e18bc3c98e4690db23fc4e580df11260dd44c54687a61e21b4343893506f624b243dc2f904c521b634388e88feb127c24d87f490cf037c47b80df261e26fc1bd896890af3e240a9c153123520b6091928a887b127c24e82331c8d10de24f849d0cb610f444a8439086e21120a9c153037220b449f48238c5e5264432472b8e56406a21ec49f093a02a421e843f1c8d1a6e32d889b0a49171e382852a82a7171c495869b02a6126c24f864d0b86221444c865b0c5e272c407c82b127d054e2e3849b093e19342e188851132197c32d862f0c5a24ac34d8889101e054c4fc472b8b2204da0a9c41d041a083c0bf81530e5620ac49b472b88f6502447d469b8936127c32685c31112208c119869b04b6356c21f872b0c5a18bc492825b0916272c4d28977137211ec4b983468b8f037c49385c712761a6c4df45c781be125c1c9847b13ea11dc4b489bf1f7e435403481b30b8e26ac0ee837b11ee0d3c08e88418582428241ec48f07250ee609183b8906b02ac47b483382fe497a416c1b321a920ae86a8fe124c20f247df40df81be2712414c7bf1fe51fae8d5863717451cae24f849b0e55148e24d87ea81bf037c29189de904f160c85b46e98f7e410a06fc57501bd128e4f0927081bf037c4958f8b12de18ec33690b70c1627ac48d86e9127e43547df806907720dec47d43b9823a0b0492f40df8c76037c25189f90aea19b42f390b70c1627ac48d86e9083a24fc86a81b3077214ee97e88fa8773246c9b583b91011128e93187bf0946160c4b788fb01a214ec71e40df81be27421d9c8d7102646ac1d98fa28fa3143c80e823d04761d540ec84c923ed1d562568026810719f4007800b000e19dc0c587fd0fa21f7c45f80830eaa106c3c847f5838a356c81b85c28de70b2c1304687849a125c17245238d0e1bcc29191430aca12749038d1512de27e491d87050c66215a291c6870de6450c2b280df13a2127447d8d1513f218cc3fa891b24d2267443288dd10ee148c2928705018e20644b747f583ee1fd2379c687211a037c37989d08feb17ec3fa439f88ee20640738f8701f20e7a379c92b0de615f447d47f5827e126c03f8df90fde3b7a3f0c483090a24ba343c7e124c6159434347e18fea24ac2fe89eb0bce1f82343c7f5125618d424e868713620a9c4b780db0a4a21ec40d933c8d0f1fd449586350bfa209c343860b12351a1e4f58769090206ec343904313391bce2b486f2904f1fd42fe85e70f7e27ac49587e193f21184305891b0d36107495e893f1faa267411c849721aa46c44b78471036645ec0bf85c713623a6c1c58fb103ba419c4c3829109064b041e145c7893e126c3b493f90fc2171a3fac60b0bfa179c28d80df0936246c4f5869b083a24fc24b8d1704c646c47cb8989133a1f744fc871f0ea625bc31993ad0e0a1d9c6ca91590b523d623f9d14b03911fbe01e806701591fb63a689dc8d37194434d9037272d1fae6b890e51af51146228844b014d1fa624a80a68fc3221c43047dd8c7e11dc40c83c91f0d1af60f386bc8f9712f428b91f70f93129c1654787886a24ca39cc53313211cb61c584231a5d1cae33a88830b851ca691d87050e4f237443b852a8e0f11ec05346f3893a42fc31a91c68dd708cc24f849d0c3a208c12d46e98ca24e5c2f98821110a1a6a36ec579216d1b5e0d68f948d97118c95b46c18eea42ca35ec775205d1ae68a083ae8d530294113469f88c61e4c119849f093a211442c88d5256e1e248a9469b893e126c0dc85c28d331b6443346958f5e0da2349d0b90ec236f2265c50f08f625cc6e282370c8618ac4f482f10422164413a82e1254e467c26580268d1f0e2ca0046879a4a465c97f4675893a127c3e6467388f6192c98d460f880a102c1ff8ad68b63118c6c491528b4701b4811457185f6098a296c47b14a1140e2ba90a484a316f42dc8ea28363009c0d880e704a114062268fce89ff04a41b144fb8aea4492156c05f055a411a277cea31d5216e475242f38dea4aca030c15d006e0184843829b2865021617989c88033006404244eb803226ba268c019138512ee00c86868973006447e434780320d1a1eec019120d09ce00c827287930064a1e438980320e221dbc0191ab10ebe00c945287430064296439f8032479a053c019014d0e4e00c945887030064a16437f80322d6a1a8c01920190d3e00c90da81e30064078434d80320e4a1a5c019218d0d0e00c8f98866f0064704432780324cea192c01926ad0c1e00c8738860700646e5430180323c5a17fc01920c50bf600c930085f7006492842f980320d0a17bc01912790bd600c9302832300640c842f18032)) (q (ReplayFast.packedGroup 6 0x18c43e494250fa3216c409824502fe16d43ae82ea8f93190c4c7899b12151e0624280830b6e054c4338631001e002c0038895112e22847c8881310c63e0c12292d7277a1fcc0c5477d8f060da20ffc86702a6118423385f90c8624344cd8992828b028c115408382a6219c3188083028a1d5406f849b1aee4e3c6b8414590ce17e42f589128107219c32781530c62020c4de8461090a07fc24c8d8f086e216443085f51f2221e44e6825d0cba051447a80a5292107fe2028411135227c44cb408383ee1e54433864f02a618c424f849b0bd61fd496a8755112a225c44c88a1087e10e444088130faa218c39e9335048a091c0ff89a509324b5c3be841b0f02263c0a1894d01061d8447980a31a1d07fe43385eb02a618c43aa843f08724b544508863112e204c122849b093e2254440933524fa091c39e89f103fe4b5c4e241ff818e1d9c0d9810d087210fc0fb800f000e126c4c9818b09321ff41fb841b0f02050c3ef83f1129607fc47880a3056a3424680902502c51dbe3a691ea8e974cd44f6472b82a608c424f849d0fd51c9e24287268e5311840e287278ca233fa375c4910ede1ef2371c5930e950b563dd8181088a0b5431586f70f551b0628a870d1f0115ce30081aa8a3336542c686e304c1087e25584ad076e1cac17385731b2906ae32087d082a706ac06f892702a614644f285f3122a26fc36089f50dd6276c10f92712002031c44646eb8d82037c0d5892702a614644f285f3122a49cc73288f68d83037c0d5892702a614644f285f31111146606f81ab124e191411b81530bce163431585190342413c35886eb0d8242742ee87270a6a11142a987bc8e4f037c0d589270a32413c35886eb0d8242742c681530bce42ca360c0df0356249c7c485198356037c2c681530bce24542fd89cf0d8206ac06f89151356102c0a985fb139e249c4df85190ed612843a6872724c227d228cc0df0356245439489ab0816054c2fd89cf124e08dc322858d0c56179c24d81ad085a146416084c51da1146600d8519200640bc25283ae8e5306ac06f8153122a17ec4e78927046e19142c6862b21aa1f2400a80c3113d1c9e10f85b08dd7037c0d5892702a6179c4518834812b027c93b8095004d1a66165825e835706ac49540fb81d203ec01345c78f5e0e82295c027094713242ef41ab8946054c0d5852b1f1217ac4f6452b8356179c2e384a70a5607640e780270b1a191411b862b017e49c22e3c1ab0bea413c35881a113aa501c43e936e8a57068482786b1046e43248fb8699044d06ae2fc8d170c8a08dc2f3891f121249847f085f50bd6243c489858d035618ac4868901017e21fc22e864f090a0b0467f84c5036647da251c153093a18bc25186451a2e17e4484852b0bea21948508f87121e23740638477094221dc48285c7122114ae68b862f0f26179c24f849d121217d42f58865121e244c46a81ab120208cc9994273892e09ca251c1530dd61d34251862f093a4004127927108b6031c3cc88dd10ee14ac382896e8dd7128c31785eb200249c482780c7137a259c382872689472714127845b034218bc3c985e7093e127425182330c9e12143758845036621649b08228894749c4063824f088a4004317887b251a128c394487b849e111493888a7049a03a42f5887b1271229e2f589d6804b009412748a587f216c2451c19f222e49341a781d9011e089a0d5c58d033206ac44f8d3d059646cc013489f8b1a191411b826128764454165476b8c8a16343b5489ba3b6196a447c237203a49e428b82c0911b1c9c382896882a7054c43348899f122452443c5ff2165220ea03864b23fe2772407c775101e451a33bc1ad1332501a0a9c1530c5a277c33b8617125521fe208841d121121f64f081a1280d1b8e2ac85e48caf1c5c7e5415382a624ac32b86e313f121ce1fb8405082210744da89a11b86247a0abc0df093643543e081568dc719dc49586e30c9608dc24f849d105624d4119864f1c8e10fc93e81b31f1224349d889a50eea451c2c6862b101f154c2f247e18c9616343b081ad0ed717fc2da46e38cee24ac3b586e3086e193c40746e387ee101420d841d10e6240c485877509221b8ca2b917912021f849be4873a4ce24aa3b5c76b086e193c49f882b12551e463c8901c8ed710444ce467782a627aa32bc76b137a037c4f28657127219dc3e5d2fd11e919de06f89e50cee345c4cb476b90ce195c3b5893e8f2317fc3e5476b8ed61e5406f87c08ed7126c0ab90d48dc7125c3ba8fba8cfb19f443088790cbe15ac04b89de8cfb118c3ca93bd093211fc33e8775136119f606f867b8f821ee233bc62f0cfa19ec33b87532886104443285b10ed6236c46f887f0faa21e445587910cbe0df42b686e290cf037c4f94755893e1274119864f1c8d16562ca81df032e457234dc09707ba08f411d8687824e1d5232bc64f10f9176e39d8ff8887b118c9de41578ade174c2ed8f5082a724ac0a9868702ae3e2421e81a10d3623ec326821f093a219c4dc856b0cae223c44b896110ea11dc92d852490cf193424f849b291a10dc44a88971102235c99a877d26991a6e0d0843d043e037c47b89db01be26fc322869b0e4e1c1480089688e4f1274393931c8d37037c06380d504a611dc4b4443d91fe278c0d080df13ea18b4326856b093a10f432c889710ea) (q (ReplayFast.packedGroup 6 0x14ee073853a8f4b0e449834409815a45546d042a188120a82342c1cf004d16be833845880db01b401344bfa85647ec1e04175850e3ee419e879f1ba100ce0ba91af13ba1a1401943cb897e4e92003c5af150a001c09c83cb08f21fa233ec0d31bb9001e0038cea8a7703e40134007800e2a142d78cc9106a42143d2400782722a14003867d1992132c29d4007950a0f2c6648139105616bc0038bb12502338a44fc3b707a920d65a986311069223615988898e261c3413a487f8e9a0bb4858878c90e71084143838b10e6358243dcaab1d0d21de23c84210716348c83d875f0eb20bda439d42b1fb6465418b8197004d219e8518e668feb36ac94e82fe827333b4542813907971fd461941398b5e170c09c8a8507963fd46648bb120022d4c24288670e760ccc97a8405195d219e5a98485150a0c5467180d31b92425420887011b663cac6484505880a14121e5c3cb199120d65a9815117611b6e7ec83e387c61d1c36d40bb8926067405d48038396098a3fac37b19911fce23382468fd73f9c85f43a5a4363e4444a864f07491f9ea4e8c88812b025495242e5892e0b940cec4770339087e80d859113d2125c10f47df8c5e19747f2923a8fb3204c9c947d3a0921e2686f928886af193c3ec921a827333b457e813919921e9454241398b8633242d7813906ad0f2e1be8bf882732a1495483cb0e7640cc3b981388e671bb46bc41398c7615d427d89630cda04e46b243cb9f160c540f7873317620f2c657473388c61cca1abccc90f120d5c2d747d182fa009a1abca8506ae338c5a98bb10c66034c242941886af125418a823708ee116439d910f0e8e36cc7ec83570db51cce1be8b530e662fe420e8117050e1414657439f8c7e0e7a02dc2dd0add0006000805a80a30004028470980021c22151c0010545004600080108f9b00043e947c380021f0a3e3c0010f8d1f2e242848316f51f262cb901a807f11cc01f47a586f630ca1c9c49707251e4623b839285bf0b7c953478b9a8a475c6da47899fea16ba3aad0391f6207c23a5c36d18d11cce95e8c908e571284308938a8d7b17e420b88c88d3f36c4a1c467d8ad6338a33acc91221a2d4a30ec4031b49170e44985af950a332429dc37518d105466ee814302a24d2a273c5f9250d127e1578359021a3ad224ec5f92761126e31791db291d02ee9f8826303960b7a01fc63f20ca3e1c01f848f0ae202ec7cb443f88f2029a21cc5af1f8910de238828707165282133d3e3077907fe20e80a883ab0a4c1de41c79f22055e42c889511aa12640a9d48d0f124d3206fcfc50b663702041d067249d003e31b881111aa50446814007862a359a000c1ff1f7e003c43380010bd6001c4de81ff02760dd44c0400f83fe125c94681ff0472025c00085e70d7a163443385f50bf2054c486890b121e24442028481216612f46e4876d11ce04ac2bd80830ac1002e273901c8003219c007864d001626f4000815703fd002e433800f0c9a27ac0a9886701be00040ff84970cf61dd4005865f1142218ca1289b08017219c005856701be00040ff84970cf61db43e089d10106042a005c0df000207fc24b867b0eea219c0e382390016101433e853a838f00044fc400f81be00040ff84970cf61d9c0a988670c6208c424f849b093a391c32d8793087e10e444a89cb01522204439874a8003271400081ff001e277c9548fc5130e0db44b7400f90ce2714007864d13d6054c230861d136219d49de89d110c2159c518400f83fe054c43386310cb6225c40990bf0a75002e0ff8239012e269a003c7cb03fd00060a988670c62127c133865b112e12741188e470872204c12288a110c62254440843f0002003c00580070936271421b942525ae10740c587fb1006071c2e181d51235099e13389c48ceb07fc11c86430f21099e433864d0cea07560ff8497047227ac0ea92eb04cd19d6433864d02a618c434f8675122626a43ae87570ec20b8c17b89970f3e1ccca38848313011a7e0a984610e9a07fc9de840510ba1f543c687671b2a1cd439782828ceb26c430ed29103fd148e408889511aa13dc8b6865c83ff000449f4083894a0eda000c00102a6219c31880830eaa1e4c4fc408381061e4c0ff40838002054c118849d093e219c318864f0fce237c29180830e9a3e8c4fc452382a608c4433864f0c62127424f861d103600040bf872b255a26840d385f9123d020e0a980010106118423789ca8107020c0a98231093a127c43386310c9e1f9c46f87011a0607fe00089f88107054c43386310c9e127424f82310c3a206c12380c70bce4e2c33a88970cba15943f388df0002409c0418d0313f1020e0a988670c62193c24e849f0462187440d82470cea225c32e80010a3e278c4dc815310ce18c4327869e8003054c433863103fe1d546bb808303fe054c43386310eaa10e4327865b112e204c122817f0936148c6b885a90b9e36043bc800083ff020c2c686430bce07fc3c086ad0df61ea43ab83890f6e518416a438987420e242ee47818b1a190c3d287ab0eba1bee222844b09761bec3dd41ff938a121404181ff0bce219c32781530c6208c424f849d0bf21e0440f8f910f9a216424c878b0a451e06433864f02a618c43c0865d0aca020c242858d0c863e0c12e81b3021a40bc3d7876d0eea1f243e892d68f931634321815310ce) (ReplayFast.packedGroup 6 0x114c0be906692570e3c4444913897a244a493d0910a75249605680671226434c2c387af233d2486a158fb880c700f403180ac8b67453c2d987ac80c7018c03391f6923f2e0492c8b7292371ebc99c44bf850e12fa489c56122921ebc2f24907897a44da47ac5610aba1ebc87a48b780822b6c9d88b8a90d3098c0ef81368d571aac3d444b7918612da0f9c1f31bc237cc1048df88ffb1a0479247e58476403a3d4d1c106791d261438dd11f711abea268ec88d3b18bc3168af8857f3fc49299211057e49748b542d185a2383219cc33f0d5e0ce2322c74908b10bbe317862d18c909662b58c6283d3183c2168e4a83b30e140c2931080b311e432187810f521c34141873528c1012e594921b160d00d601a8a7900b2076482181e900b20764821858d006a012c9b688ed0d3a2e7c12c864f0bfe197432282ef112a06cc7c88e2f24363fcc622469d806a23b402c90fe84ff042c2b7876d076d021e62c921b173d016604381d90ca61f0428586530f82076413f80588a17190c4cd41ab807a142a01ac1ab1fe600d225bc4711f6912be12982e0858f1c34389911b075e40ca0d5c035010f0764329910f0eda1dc43e08889217100d60438d87012e00d2043c0350ca61f0487181d8806b00d43008035010e17fc12c40878ca607643e080598ec242e43868713075e1b8c44484b7010d00d601a81ab00b100d602c8035058e3bf4175c4a127010b1e02c827f83b2194c3e08fc50ebe09fc3ac8717095e143c17682f512a2243426390d3175e158a140c4810906293202cc28103ee00d40ec83990b6e0b1c12c84cf097a3b9c2c681a720864c248fb864526a639d40d9805910d22d843fe864f090a3e0c0028f9108c221640ab88b6858f076432984c28503163401a81d90b6e194c2618259099e12f4859864505de3b9c02c82c710d221bc76790170fca0a0421782eb1db50a061cc832105920a1c76182811a161a747008bff1e09130e2c687c10ec242e4321870d0e2616d41d791bf0bba1b8c26142eb85a227fa13fc7af120d01c62c685dd00e240ba01ac1d9006a438c0f4c6530f824b7201ac1d9006a07a43b090b90e1a1c4c1d790330dc60bc20f4c5d9006b07643298913006a1d8485c86430e1a1c4c4cd83af0dc62224043c58d11220edc26385dd0bca17fc5d7858705d500d6329804b122616340ec8399064216dc3e0936d11ea096426785ff097a0bbc85986451dce06cc04382c700b23b3c43486c9202e07a4164828726123b0c801827f006a39d248ac37506fa2f3a489c4b70ca61f040858fbf11ea43ea2ecc653112512be7df90d50262143c11c82cb095e191c7e2862b05da1762257c4970f8219ec085876d095e0eda2f1c6cf0bc524461ba8b30921f15ac5a7490d8c8e0cda483c951075d23ee17884b882a318c40a848eb8c5e18c45a5408b862a022a45bd42514e121ae94886f1885a183c76d41d9809616dc2c681d911f6180447584cf097a42cc17781db1dce016443588b7094a3b9c7f9876d058e3b3c36483af076e1bc48738f1091d723ec30081ab04b122ee01e914e8c8b12f477384cf078e42cc17783e107d23b6c76782d121ad0966329825883b3163432987c10c861b043228601219217740d581d9098e22ec85993b50b0e35cc80e48bb8c86145428b8283034a16d2322c6530f821b044488645085a183c2f38d6b012e241a448c4790c86451c397873510730a0c361c7ad171e2222360c4790c8616343b687710f5e222436084b48c8b190c2c685e10bba2034263875d0eae0a0c29ec3b70d8112de23c86430b1a08e47df862b0a2a155c6ca876d0ee2222425ac2830f59016625b9047096a016476786c31ca646b478842ad8ca623aa12cd3b517d1094e11d91f283d30afc7678b611c5e096408882ac810f51340348063010d03ae45d80eb004d012e23b804b0b1a1914514930f0c020684464825301ce1a1417741cf862a14f20d8c4852741012e11b858d0c8a18ac51481cf08ee16dc04b85171a2e42447c381b1009613240f489070c1e10b42f393811da247dc26784b70686018c037886f1c9637cc76288391121242e1418882921320ac3e048eb8b0e4ed477444c588ee3e1a1f9c64f07e5073e2628909039e1634514930f0c02177c25e88c8839f07640e788ea921313143258477046e163451486770c563e2c84892611fc206c426481e90c1e10b448385e70bbe0f240318e4b028e37ca0f4c1e9101d241e329860f085a3b542ff8587276a3b4a482c37515a1240e325847705da1cd44ee88890b8e1b8a480d1290ac61db43b8851511120cda41ad11b0a0d131623b86451452240498786010342413c46484a504a6039c342902f23ee427426288349203194c68b87c111f7410447d860f8c1e23c247fc37516fd23f65c18865174123d62b588f68c1f183c47a41e183d2078401348fba0822baa47bc37518c523d620e841115a923ce75c83f491e3183c56e841718e123b62b58cc291d714ec7f048e9a5de083241ac477033e445c41a476ba1361daa473c42122f1232690a904e87eb0e2c1fa48c38e2a1c3c13a48bb9176009a460c291078522fe0f282cb20ce031245ec37518c922ee8338f1a8987130c13a48b98ada4d9a458c621018922b618a847722f922ae2f380a89153117497b48a79142228e43193a08d0b0764342483584a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f04252827e80d32bb40d583a10181006625e87650bfe01a400c86b90bb90e862b584bd0ca61f0453c8cd116923f549f28c25112e523c2c687650bfe2e7c2ee81df03ca04ac08587b50556129c45f417188f649e41678170840b1cf493e810d036608121cdc7cd10dd0b560d98764835731640d580c115da0e6c8208aed173e330c650864f0bf2159c81f81b7081632ec41084bd101608340bf858d0c861e042ff85b50bba1e8c3b885c705a90e6e2b28b9f1986122c2fc85670c5a32ec1a4d27d0e7a06cc08689128357030424b856511da0d242b78cc314f2159c65d812b097a097c13f89070aba174c351851703561a621a4c8ed198629e42b38cbb025617fc1254205897a06a48a483a10bc905c611b864b24ea158444784c71215030610280c10c9e1fb40b882ef0cba22547c8834910a612144a5865304ee313a1a4c64f05de19744508863112e235c5678ad308c61f7c3cc8abf0e9a1b2c1fb8463293a4ef420d8ac91596353c55841718b6e081406087ed069205c4242843d0c5e4db41ba836d128e4da4618845d01e6364c64641718d3a05c457c43498c5a10f20b8c4850c9e197444a8f9104b62284431889711ae4d2c08a82330f26118c3cc86cb0692215439f839b02e110f610280c1090a193c32e88951f22228443187ed087a214ca11865d1142218c1b688970ca61f048208c1b12b6250463b443d840a030432787ed0cba228443186530f82410447a8041087a2c023f6c7ed103a2b3c10280c1090a193c2fc89470cbe117c22e8461112a300c61f8b2b1f2200d412d825d03660434041481d8fda081440e836d185d207610280c10fda2bdc40e84851952451c4a3845d08c2322c4818b4e903b193c40e47ed91ce030410287ed090a21ac4aa8c0491cf08143f680c10c9e18b432e88a110c60dc41b68485284622547c8885304b606cc4358c1b0eea124460988e7178121ae06082050c5a193c32e87ed112a3e444298327090a21ac4ad47ed8fda2b42041c0f301051fb610280c106da2b14316934b090a193c32e88951f22096c0d9810d064e00d432e88a110c623d407980830c1e126422e8ada8107240c04140c181822dfc10280c10fda2ab4241894b17711fb606087ed006a2d9a3f6c20501821fb43ffc36d16e11fb610280c1064e120c5568371172a2d9420185f9128e197c22e846111322e2c58587d5050e240c3f691070d21081606082051d961ffc5668b770c9e197444a8f91207e3114458d06120811ffe1028ecb01821ffc01a93410c9e0d5c4588a748fff08143298277040a23f4765864f0cba22547c88aed207e3282008c7ff002123f61028ecb01822a945cc8ba10bf2197c44b88d724762dac5d088d711fa2404a028b06920311c4825861905a52246325847b1fc236e405f901c840b31640608205228e1dd45cf848b0c9e22446618c2515da18b42fc865d24fa225c0d98813178e2d2486982370aa64c62448c205064f1dd4448420581822e7c6618ca115da06dc10241a98af60622041d4070c9624040d481970992020c19347ed8ece1dc43b6878d11121fb21c0cb071a4a2e0a060c0c10ca609dc4b292fd006a25841c0828112b9259697e80351a66258230cc287085d14a63ef923b0e0a18642944961a5fa0e0453c495d947a280c4aac45f128d254e1b68ac490d711844a340c181824bf4435894da522028249dcbc71a4a302a060c94d08ea4bf449d921f0142451c3f880c11ac124ee9488fbf12760284a2a4951a7322ce24a6c4970d7600d24a5c463128f17e420e93a692874fe44ad494188e2120c230849907ee100c1698cb4927b117c9de493588c24b0a47acae3284a2a62458ca7b0fbe290a3f0cb4b24b22cd2379c28f07850b2e16582628b2b05940b481270161092e25e857b11e9052e2ca814b01da038442b86f282971654125886d0596215c0a5424b88e606a412545318d760e8c22781df03ca0d3c9278840870300d41b5803502850dae62c836f1849052e7cb844f116250ea0a1cd3306f63012050c381014224d41c080350286041c0a584fd006a376c4be414b806a050c083904512f9050e0a186530f821f841c040a19f7e08e40a183810ca600d43e084970296041c43481e9127a21a486a836b157614c40508039124b3eb43734531a6b625f21b5c475047212f40d585d31b2a03046d884a9076d07a601a842f014225f449e935a829700d42964143870200d43298925126a0dac164842d097a183c76884cf03d24544762836b12fa051c0a1814b1be638cc76980a11d7e14c495a49259f7e10b430783810ca600d43e084970a5a041c719886912fa0dac050814d1be5161e23d8db8870300d432987c10b0e4ed41c0893b12fa14b494c8941124a39321c0c49704c64ed432985870f8200d47df8131070224ea4a0cfe124c24ac4801493b820e38d44be8f1901a2034c6174939846e4c623ecd1470eea24ea322c6450c5516be00489390f390b4e46b85ae85a30b4479c82d31c1d0b4617482d08b5f48043ec4397872e16ba49fd01914aa0cea443c58d110d24f62a5892e8ddf1b4444443bb8d0a4ca21cac3191bad0afe2ff83ba81fb410415f40eb862a03f418a86ef05620bc41ca80ea92770d741f841b5801206d449cc7011a6124de0ed8764926b2ebc3b2492f8c86407245fc25f03be1a6428b88be925b) (ReplayFast.packedGroup 6 0x218443c81290e7605c42b293b2909f117c2308b20814308e45a185f90c621634321862b0142204c44b865f0aca4c52050cd2518f6028485c41e580321ed40f2881d8bb20062099c13309311ed600c804525ca21cc5d580450c9e1ed43b8863116862cec590848508be18723dac8951f2240fc65447718c9e5072296c07d080e083a1f9c81d16410796249812904be07940ef87f1062a0aac45f84791ff624a2102c6ad0f0106a6201884e808b00647fa804481431ab4989408386f62a72022c04501422ab2022c0a1008a020c01a80190c9e18b4329865d0f6a06a494c8fe10a5a041405f873b256901e603c8aec808b0284441801910e61ed41f992e511ea18b4576934b021a1cec0224079958a24f410240458c961254819836500f21dc4229831d085e0b0c022407988f6125403c903287e70064441862d0c9e19744508863112a212c47c8ad7116e2b741c288f109120fcc086873b206648641b148f9890a4e8456d48f58c5a193c32e889710261e0a3dac62d0c9e1ed2447c8f515d9220e00c8567111e2bca3dac65d112e235c3e64783958a2f1c54c418796024c745764183830e060c02841a9912e204c0d48bc713f60dec54941a994022a3c0a88ac2814302840d487b50f0521be5b888358e0a2ee23dac03516e20dec5cf47838352028451641a98352028401a80190c5a193c2b5865d25ca220a0d4c0a1006a18b40d446918f3e3bba0d4c64f149206a453c45d3a72229ea1e8c48d20f906a624285d28143006434880a110de06a2050c8a110c622544258783116e028400c812d221e1d9c020836708064b0c14f843507a11e0e3488b9e8deb047c379c125004d1a46316864f283a028445b864f112a3e4429ad03f008101e61b292950eda1dc403c8453063a1e0c18082c30de50ce61bb8bda841311dc18a80f314521a447e58339240a1c6437a92f4840711841048535256e2044101945084133e14230853504124ada050c01910e622dc3da80a11026216c58587df973e50945ca41a9825a1cec32f81a90fbd1ed6316864f106a196c32e87b5111f1cec44748358c9e220a163c479092a0c5481c82c70c4600243ce870101de3e343d6850705261d6417842c7892a0c5416391311f1a03bc149883491cf18b4a0e48b9806e02c2209c413214d22de9728018911f04b40d44883912a225c7c88813207e0812439d22f0031148e237862d0a4521be2b28567025a1cec0c48ba490d705940b38037021121a63a992348a1b143449c4855813a0c22429c5670ad6291240ecd251819203e61f8d25165514a631685288fdf2ee491d8b708fdb310c8868b308fbf17d42fc8aa68d570a1c15591210d561d223e6cac524762c023dac5670bf22bca102c95b178e306a050cb71178e2c2a041c56b141d01a6327843c80330064329827700d2020c05082a5040a1e8c2fc8bab0c9e4ec421e8caa8f4718bc67441fb83f62fc2050c0a11f7d16ce02385b28ecb11dc439472989121ca2030c06121851a4e23a86928a6b18c447c436b8c4a14d2041c51b0105050e1b5813f02851cfe23b892683b3119c0ec46b98c4a203a10fc239043d1a8e23892328ae3123c2b8469d806a001a276c4ed0fdd1a6618a86968c431234a2b41b5827e06d2236c41108d917fe2308fdc8bbb121467f45358c4214d21bfc40b2929092e238837e82e34b446ca40c18c621962050c08300d204ac05040198182020c00c8af700d24ed42b2824b0bba05c411b864b24ea1cd414189dd237e220a2eec2a517562d3c3278631098711840ff424b8032030497e93b483d3120c2408c468033020c0348019014300d40f44019814208142fc858d0bfe42cc3ba86431aea3bf449792750496145c00c42a5890612145bc41e98286291a050d2fd0142253490f40a1840a01a420e849725fa00d411c8fbf020e4a4443480a103d23b6a102caf701071a64152862d0182159c03482bf040a2e949da85f9083a193c39e927d015210f408681b308be11742308cdf185632140418b4c840b01a40608699054a08142b5869d057e194c2618277083a17e4316895b27622dfc5dc8b0b06da16c45b8875301e6364c45b44c3883a18b42308d8f03fe147c3278fbd17710816060856b0bba01a434c8205057f120c2428b7e840b0a94034841d0bf21a6431680c10aca08145bf84c316161ffc0799407057e048409382c0857f11ec32581890b8e0afa261c62d0ca651c41b68b8b16e217fc26190428d3b00d44ac8a568d3303042b592fd0bbb00d44be4133890204ca152c62d018215ac2b380690aca1a641524349a84a2a32152ca0f15a22ab457984830c9e0d245718405054a2c0423182d519fd0d263ba90410692179ca2742a5897a193c5688483080a08142f3858d0eca17740d987671f0633fc1528820840b193c1a480a90e7a116c086890704091a66060856b25fa283a21ec62f087917de31784630151174e22f81fe893b118c2308b50887b118c0ffc5f903fd09fe3188461015106ae201893480d306ac034827f087a2e645738cb70bee3b2c32993b104ee326a21ec27f018201a445c81ab0ace2e5c539856715ca32f4a47889711ae4f9491d92591682307ca028c7880d309fc03481ab0ca609dc5768ecb07432e7c24e804084ff030497e803511da25f2034caed03563b2c32980690bf209dc64d93b11732)) (q (ReplayFast.packedGroup 6 0xc140258093027e18b416885ed0ad6193432c8897102622544408f911e1206e46958433021a0f5c043873b221e1d9c2e484b3234e158c28b85871691012e5cf862d012615ac09f82d1060a17b432686591132202c44b8813112a3e447848d2b08fe10cc08683d70bb6012c930817f0e92345c1f74381912a3e4404342d18032001a03ec07d1e6d09e639d86db221d024e049801904f20e4c2f682d1105618b41c9864d07290b46316864d0bda196c44b8813077e309213cc62d07020e8413c82d107020e2c0d68d931d2e1084349438185a209e4049862d00320e0432685ed0cb6225444b8f9110264ddc3da8f091a56356c219810d12a20e8c1dfcbc716910e8e1c58475163e0914123817f018e1d8485c868f078610848db815e87032d145cd8c230c9e220a168c09300320b442f6862d0c9a196c44b88d7184a194c3e0862d24763fcc2e642d19736308c1688cca84f3024c00c827907020e4c415862d0c9a17b41cac65b112e235c97e85d287274bf45424381973e18b40498279124e19342f6865b060a2264405889511023e44695810d070206e4325847b0bda1934887873b0ece172425985630a2e36e4930817f0e92104c307830115650e0631683ef0cfd0c1649386531126242a180c12d04110b46327923b11be21e44734279812618b400c8cc90c9a17b432d8897102624ec5a44209855e0d9a049c3010126501453c409384120c0453c8393092e08e400c809302e70c54094853504c1024e00c85f90726125c238862d113a024c664864d0cb622644058305050e0e0486a817307ee083c106807702fe1e2c55d8279072a0b0c16891d884f3125c55d8d95202a4a746d5827907850e060d983a2860b18b4326865b11321f544058895109610bc65081bb060a2f14243893106fe24cc0bf874d1a910c16203820f041a01dc0bf838085a324ac1e140938726227400c85f90c5a194c3e0856f02164a746d586d304ea1c6409587410e8e09840d98cc90c9a196c44b88991016024c14393fb23b20fdc7d5409388e210bc26883bf01260b420b9c173060913465f6890116250e4e00c922f121633221c0c2d7157624920f2c1e517610c06104862d00320e0423b83010bda4cbc53393b10726289a180c301070318b44368cc909d619342f68315092a196c44b881311ae13449d88381047204a4130835f0fc201bc89a930690db001c50c89b314b513ae664862d0c9a17b432d88971026134444a884b190206ec3b4910d25fe121c59444d198e2443459c41e58c9e0792104c653041221b47d88d870b5e3ec4268812509d61f02436c2091a2e08241c584710c5a0064664864d0bda196c44b886d1432293c0228a271ac222fc86a831711ea0bec53d81af1b390ade1c5849108420ada436c86d0ec223c485c486d88e2194c4858d61117e0c5c1c5886d0786210c3ad8763076d23d646b88131b7523ce0228b9e917f0a1c45f486d835e066c17d886c917f11c46b0831709220e2c11c907b05260a4416e82fb1b2a23cc13045cd98b601145d042b79a460b0c3b982b720410cfe8bc82fd2171082619f85cd14f247d410445cd867e18b400c88bf0c9a17b432d88971026240c31685ed0c9a196c44b8813112a3e442e6810d025234ac1c045cd90260c8447e85cd166922fe9178a84867f23d419f932f082e296a1f7c41712250cfe47a89270c5a24a42098ab3082e296c1fb893507de0cfc2b8c0ef01c615c21f7c643123a1c4c3cf88be867f190c23c84910f5a0fbc19f875d06320b7249ac62d0c9a17b432d889711ae204c3f049298c9a17b432d889710260e044898045221a2ca2493c019199123d6316801911ea33249978a4f008a1dc451349139706011461e490b8c5a2e7c0228c58920f23c44ee48f5803223d466449039432349452d48fda21a2d2247ac5ed0c5a193432d889711ae22643ea881311ea1f8247ccb8f05e923d647a874d0eba1d5c3c6876705e923d623c86430f5a23c638988bf8e1a22de17e8b8f05ed1f8631687e11a4a3202458cb0b1a4a2e2a33ac8130ce90f4618d83d09123212c4994301a65e2a1215ac0f308420a1c7dc942b062e0c0404882b5244d220e5e38813112e239a439c48303fd213e2298449077d20f662481ab165920761b88b7e86270dc4634410f91ae118c9a6879b01521d3438083f727f64e5458840b98626043c05c47b594862f1c50c477188ee20f233fc67f0e9114b60dd852c87df0cfc19e8453062e0a2417d83ee8e9317b49714645850e1d24a0983c08b9b3204612847109d63f4c6684535a4721d520f2ccaf207e3e44676852316a50286094922d049101162458f08803300640228af6803314d401a81e5014208dc00c8771083a17e440e864b08f649847f08db9063602fc24a86450c5643cc76a85cd221d1dc629a8035014208dc44888b08a6b00648e781e50142011445b841d103a47d429a845f08ba19dc60645358c3a126442c8f911756193c29a461d890212145c84203890a18720fdc31b0d2d07960228cc282e33b2c9d88c9a814305c4050804503ca286c01a837b1641079602280a102e200640998ff5006a28ac1bd8b6c82e3028401a8045003229d46108b430c6249ec40988971fea1dc45cc413388c218c432784850406196c05481fb24f9028600c80450f6a04a43f8881d03ca028420e884f0266) (ReplayFast.packedGroup 6 0xcb41de8007047e0cbc025895b19160e141f78cc2865b0cb41ca882b07350fce240827e87df1204454889110b10fa61c9861527610cb697e832c874306ec0dc8b9082e305c45cc432d8032012c1d0832d082619344ca8485087a3232197c32f1a2e0cbc1f7882b0096006432983f3000e104c1f488a110c6224c2198c8d017a3192219c64d104610f42418c3e882731ec4118cc487e70fbc0b5832e87df0cbc68b839487d31e8c03440f38c9603cc48394070eae1d741f285a10a790e5600c804b19c60e5466143e58eae1d7417b43a199ca2ea424d8c88865b0cb45c2432f809600641d083a9077a2d3c248863119c61934661846103fe120c23a8d61071608e46318991065e36bc2108bf6877b0ea41cdc04b00322d3c31883bd00d2225c409839a877b18c465f8c89083a51c488681850bf2120c40a8c5f101623a21d4c04b169e012c00c83bd27da22547c883a8877b32fc0998ba88743012c5a7936d0032012c671806907420ef4674889711ae204c68183bf282230ba1dfc38b117e11c447a43bda6da00640258ce300d2225c4098d25191a235c63d931d093a0e8432681ff09065044407908507e50e869b680190096338c03488951f220e8c237865311260e821d4cbab272e330a1d1cbad272e33121d0c069112a3e4432683a117320a940ff43a1a72e0114629439b9a4a322a0f1c4750ec2078a1cacbab132a322a197d0b90ec21be41de832f20150e4e24487690f890cb64118bac862729ac0688c18860b061420b91a085a3103ca0742cf9fe6310a0f2c185234105ae41688d3023a0b3c42082c1088e03b41a782fb2189033e41d832c81270dd454540698c9a517a025c09300d220ac03492fd0ca6012c3e08ff30515012e02580690c5a006404992fd000e17b4326865b1142218c44a884b047e42140b980cf0ee2250c62740cf83ca36a2034c093009618b400c8069019e05ac32685ed0cb622544508f911096218c9cb8173008212443ff8b7f0e760ad41808672856b2dc41bb8b6482d718b42fc841d1762193c24280a908be30ca067c47b046e18b4067864d0bda196c44a889711423e44425884710c64e5c0b9816b056a09e618a849504f2073a15ac41d103a23fc5ba8b5d144603cc15a940716e605fca11843b26461d3448340cf8c5a001c91787cb176217e4003864f276207fc22e8313047e256c64882b517f101a6049804b00d218b42f6864d0cb622547c89397112e235c32987c11fe6033c241843d177101a602580190ca601a43e08ff3055b1d2c6194069827248bc3e58ced00d22ec2145c14312f90796241837106ea508c51d876514c505ae32685ed0cb622547c893971142218c425823f09060dc41ba81ff28462d945168435171624cc15a895a819f345c48f40938126033c025862d00322c945a9864d0bda196c44a8f91272e0db45858ff51661024e02580cf0032024c32693ed112e204c5e3816b03ca3fd460241e581264fb444b8813178e04cc5b841e3884248920b5c46102d5024e2308007012604ac13081e318662f1c40a881310161f5442d915f18d2443c3b381b3000e3a7c657841d0f1e0c041f483e1041e1b7c8f28bf883c70db4619416b8c5a21ca067c04b0032033c0f1862d0bda193432d88951f224e5c4508863112e204c0f28239092e421414587ed02d62cc2145c5ed0c9a196c4508863112a212c2418371284621cc21a8461166e2c5c499887712b507963168b0b08c242fc0ff8a2d245e0afa0f1c62d000e48bc5a98e9f18d2024c230841d090604ac6c78499128e0984063885d0aca06cc405820f00ee058a0eec33b25961eb20b9c4810f0e4ef20b5c23908c242fc10a915f02fe05ac0988fb114dd05ae23c8c4d0ec20e2c45f83c28263125c11c8172819f012c00c80cf19da193432987c11fe631bc316848309862d62067c04b0c5a04c432685ed0cb6225444b88a11f22218c9cb816b08e24fe432987c11fe6033c5bf8b31189a22fc1c588f482d718b432685ed0cb6225c44a8f91272e204c4589085019e1fb2098c0190096079409c812b04c2125c917813108e2194c33d828b062605ac41e8bcb03c607741f086aa82d7120c0b5428b90b6218443c8b531d3e4f9432f41e5827248bc09886530f9607941c584710f820b8c149816b10b623d45a9416b88c63572098c67510b631a424194231921033e241843c819311c46b040bd8906508a049cb5302662ec2025c093009602f47fa8142817b02f4025882b00964214145889d012615ac09f869d0bda18b432686591132202c7df90d521fe0ab40d984cf00fa03243d785511fee0034763876921ad032600c828b0096024c09f90d5092e46c40f8816b1f7e04c44e981030d3a17b42b580bd055a133c0d99085113a18b43268659112a22046ca87670b92190c4a7854b1d8e38d4136904700be0324067839a8517012c05e80930ad6421409f869d0bda11e411c8fbf21aa43fc098828b055a0b4423c87350f5e15442ab8ee90b32190c36142d1a1aa125c11c8d950dd60f9483d84a905ed0ab600c86530c220ab205ec0930ad6012c32987c121fd012e049856b027e18b4168864d0bda196444b88991026211c43a880b00960c141c9937716d608dc9308fe1253211ec06a817f020a02f44988b8d09223a6c22c8b830706105c23283a90e9a277438085268727))) (q (q (ReplayFast.packedGroup 6 0xddc05c820d17f632540bf81e287cb3a8421a921684930924242851b00b230dc64a845f083a3a845b18ceb0cee2d5a124c24909d6146c02c848508ba103c24c88591096443c3b3892319610f7e31a94708493100428d83df228e1cbc1f28643049216344ee844b0c56145c2ab854910d5100628d83df228e1cbc356871c87bf146c02c899519d507764238443061e077218bc44d08a60e3c910405980b2339a050c31501410c1614a822485930e2c7db42c3825a15eca0a42939f22014412e426788f20c5419d8fcb092a40e414985070e6e1cc488d8623066d016602c8ccc8493190c20541d5871611e43b982dd058607520e8c3190dfd068e97e8b9c816b1834117405980f2016405a922f034632c4677932f16ae31b424192fd080a2ed4394831719d5068e7cf81a317690286124928f092604a40e581d101420aac1ef41a399de18cc3e0932f04ce2d5a06dc38b231502d602c92af0e3e02d202cc0db245e016497e8bb480b301e40d18cb1059210cc02c8cea859332c48fa8b5708c2104c9de8ceb10b6204c24e41a3860a4b4c636848319d6068c0e1c37117f5068e32891f516ae118431a89ef027e0b240518425080232542088d8f0bba37cc06c80cd038606fc0d141dd88f2077228ed07b0ee60b0a24ec21502fe127228ac49108f214543dd87350e5e0c1a28ac5150e6a1cbc3d784790c8620e228ac49108f21ef417e86430f5a371c1f240db80f230dc97e8bb5090a13ac0968f8916ae18d406d8d8f06ee10141b38bfb055e32c2275cc3706da31b21efc0a302bd068e3e383de8327064c0d1802689a310948c844cf85e249aa18bc635080a502c7de85ff0bd23254380874d018e445c300858d062e2eec342852a84cf33bc171940b192a11c41c584230526099c35942ed8e5e0bb41db83af0dc5130e1438427124112a623c87810e1a0c1a18bc3172451127630086430b1a1b042da84650d621e7c3ab84c7076e09d428a8f8088cb180489e4433a7fe410c64a430588f20c14171431388f2109c1894413880a1ca2205c3e50f59100615b838b063247f20f8cabb03e21b9a138c41b17b10046008818a84df09bc138885087df31b41b68ccc85230a4401343c9855641dc0b443bfa16e2bf21dec5571b290ea64a98aec874711d405343a192123a621cdc5a30abd0e561ca840120250e5655a840d15a90d6631c85b4865f4be4365432d889e24fa0cbc4731a8e065c1a79088862705d4a0984be860b1a04341830680f301e457f418787160f0a03cc079030e2bb4562882906da2b42154c57d1a5907c623c87130d4a1eb2044c4790e2602220f2c315091a1e920a4c1491565061e03c87bf054e1ba4378416f959a2414501407980f22c02005d1470eea002a03ccaff00f22bda098c16d0e1101e6576813100f205bc0c381f1239e2ab20c3d207245e2b445568a990906061c7e88ada830f120c1c583bf10b607920b7c13102de1c7c0c381f192a62b420c3c4850c66118c56287cd28161c147ea88e115b62a64431838b06ee18fc2398d4709322af4786906507ee0d641e4897a82df1214119863308c61e4c903922f122e2a64568940b15b60e2c0f2885910b63e4440988d7048a091c0c3851d07662bf4328884504b609740b781c30e110796238846309320dc41fb8abd1a460a1ca4f407995da04c403c81aba5fa2ab203cc13100f2481c54c8ae3111e101442d872907662bf203cc7cd11be23843eb886300f104c60988af6831b1dd404c41738e9a1b5a0b8c23708ee073a098ca0f06f62b140988ae3092205c4556890504720e7c7d88a9915b64b1c85f417186f62b14319940b15b60e2c0da8faf120904c60988aad120a12041bd8ac5073e2a640698dc9212a4edc1fc87010e722b6a098c4810c66118c20293bd0b6221643a687531f222b6c6ad8afd1f2a37240d68a98820714ec40c40b983ca349202fc3051a49014e1968d1700962d3c05c832d065e00641d4804b00be43544e98da3092e46c484c81f11f7e0d0c00385ed0c9a014c23a93ed1132228440587d510c606ac53a92870a5a30845f382870d460f0c1fb887e81730ea424b804b00be46c486a8019000e17b43268239065a0cbc64d8b3b14d64a1c60c875506ea311a03dc6150fb5017e97e83a880a7012c674804b065e0cb43298019005a170c02f80410c5e01a4450886327f229d42f6862f00d22264405852d1142218c9fc89b70faa2254440884b037608fc32683990ed2102c49885c50b924cdc135820f0c36162c02986bf00f6364c0c680c70ff63e6c3e180b90551017e025802d0ca600642e1832d065e4db40348895112e22644508f911026235c405886300be3efc86a8da313a60d0c0818171026217b432693f914ea2d0c29692871a063e8c5f38c210e021d346d34171a6da32ac64d8b3b14d64c749a6837d09ee1c043a68be11b4e0c4a098cb510356331202fc5ed02e20e841d18f8327f22e42016c02d1a2e0cb2016c13f009600646718131081606ec9b680691142218c44c87d510162254440884b0bda1934106820f005a0dfc0b98769198a172499b826b0ea2017a098c04b065e4db400c832d19c60e54034889711ae204c2f6864d1956326c59d931d083a09fc0f49411026230621cac069112a3e442f6864d074605c4231861d03fd017e364805f09b60b6c8c6432d8032) (ReplayFast.packedGroup 6 0x17e41f4402d80e2012c026815f005a2b420afd40d18b22dfc568813316610136026805315a1013632385630ec242e4380870b001250340268ad116fe04cc58c845f1d420124596404d88ea2ddc5668c011652193c2fc863108d6196c9d88897188a204c1c58e9b048a3c846cf831f02fe05940af801500360f0c34785810099012e3298071051600d402587c1055605bc25080528097345c871804b00a62b3c54f8a030cfa2a42087c72b0c5501c6038810f18b1012e566804b18a50bf66098c8b2476325a0b0c4f124be03d4222816b0772066412f919302c101c6038810f190103066d58d9480e3125c35d828b021e0bf453c81a7064e11c41279403000e193432985eb089e1d847e288ed090e2d240608895112e212c4098cc319422fac1eb876900e1121e82181a7086b11c421a444f834e0c9c23890af092e19ec3e08dab02163efc1db8137071e1d6c4604435884e12fa193c47108460c9a17ed2fd05f90fae3c18af685fb043c145803505fa014c57642fd8ca60bf43e084a105550f2e2f58cb8875b1284579410fa5fa043a1d5c37115790d4e029801907560d4c3268afc8757006474f435388c218c424181ff04fe0cde2028ae2866302740b44327917e2f7a182c36d164909661b68c3a82473e9c92680ed01c2048a087c10f1886043c52b810f04b20a2c34e8239060a499c24b8b310bd620bc44b88a11026218c85f837d284a10e4623887717910c1617e8053120909660878d1716620a2c34e85eb08e208e424b86530f82042c39a867b006a1a7c41788971142204c4318f8506fa50940bf8259060a108c626430588a611c450a942b050e2f4212cd0ff0556128412c410f86ea298c1ba810f060a0a2c01a80070c9a499c9d582390632196c450886306e228ec50e9425092e21dc53743198bd6001a182c375021e0bf40298a0e85fb143c3238475047242e4497897313d21c2c24b82f7129d043e68b837501264eac24182fd1a661a74238864d06e24b542f588970bee235c202934d0ede043a17ec3750126118c9d584831a661a7401a84710c9a2834a4685f7112e0fdc16981ff13f50b1e04b8006857316fc77342ab8ca623443088efc8543025c00c427585a6225a134c7530f1a2314463888111ae4aaa10ad27103420c1204dc09b043a1f420ecc9e91185070e287832b204d066e1dc853082fb111c72b4129802e004c0fa41179dee37f41038e7081e739b473182011bc1038e70d8f6705b63cf202cc1290a564bf402c4071886a0a8202cc0f3022e01c402c81f702520c5423c8495058e2b840f78aab01c6355c21783ab1b6222320bac44f063212ea038c0710345038e0f7887a80e303cc038904280eb47e414384790f561e9c29987430c461d6483d87bb0f721b4c13a4071825203cc14384790ec242e403883c3089a114c1c7838d1f72222415582b901222aec1844071825203cc85c870100121d8402c81f70a8a045c570828702fe06bc0cd8175075a05f4071833105564c1c04887b30f62420c44482b906121b3c03a90d300e20d0c40482691026315c6308215165d01d60fb81ef024e01d20bec0f3033606bc0948fb920ce02440be4175a1721d840ba8d2305560e3c04888890572489a0d1cccd038631b208bc0f30252045c18c876121721c4c45b4117825211e408b81a30a4207620f8c7790019076624881290c4618a40f88d7927aa15ec0d181d107960cda0d1c70d0e260bf447182f681e703cc917812881e703cc0d18c571982151402c8129193e2d1c31a81f7085a31fc5a3818508ce0e1424383fd03ee11e41228811102a212c424864312660764663874d0b1a1eb43868713075e0c9c28c81b3101a179c05c4327973a06dc6b68352834701642a280f31896068a181c7130eba2772038c58d00e2365c2f241a399ce32541ef8b5681e703cc62b81a318fe01640fb8ad90252122c2a28b47030a4cc41938cc681e703cc02c81f715b204a41938545093a016464a83030c6a339a181d47108fe120c5be8c670a5a17cc0d980b881e701640fb8ad902520c9c242825500b203cc5ab84611d4212e41ef8ce081e703cc0944261889e114c21283ea82fb049c0af40598b0e0162091c2f90c3e098c130844d0246215c181817c800300048b1452b81ee1c5c29545878c8e04a42b1c0f70e2e512a2a2d1f5025114f611280a3053114d608f9294832b0e440ca90c48a5b04ac12f407b830a083403d80b8825304a466640b5814a02d2295c647289501ee03d880689d7117c961885910b621744258847101614aa094c12919ce078c275452b83b2222c3bd82d0881742e43b08973081623e2293c577086512e65c48f93191d127697e8b0885db0484343425384a61c2c38888fb075e1d6437142538c8e4e1c6b1890d0ebe1cdc25c404988ea191c28785770886094c090812701e2009c89790f7008e1c2c02482ed075e1edc3de879f26f5110e323850f0aee43c48528253053a1324078854521ee0edc1d7859311c618aa219c9730c8e43c414e87350b8e0edc14192f113d1078e09681e284e31044138440b8e161c4416e440181e244ba1f7c41d290d0926388890c83c71cec4724129825232c42408c3704922ed428d805903ee2b844158b6316ad04a6124851b00b230dc5da841d10562d5c31a83ef178e04a440a87f104c2202c67581b30be6)) (q (ReplayFast.packedGroup 6 0x3e447c183e9036618c49f5822a84eb225c450849d1026235c43181b3045612fc2f3862f263a504415541fb890a193c0fb83d7097a3e0c0d9822b0bce196c4508863097209d41d5411f884e0e2c1579277241a0a34013811f03f513c6475864f071e113432d85e7079608ac0d984cf09e223547c8825b09124b5464e44f1a476128466144cfa5aa332a226c8951f2232846ad8cc8878b332c0e28ca2871f305c0258c22871b109c0d38761217225fc1e28e3f109e11341c7838d051e0bc491085350de512be0348427095d12fe5ac9425196912f67c8885926be055c25ccb27284a3072257c06901b6142c32987c10b1a18040d384af1c7e442418f9018895f1d8c3ad84ce893b193c44a8f911f06096c227c4891941036e06d85d886cb071420285dc81b71d8403481a701b6109c1e2897f1c7e213c226838f071a0a3c17882e106c90fae3f78baa844b08bc11285e726f90eae59183ab1639094e240840504fe2d8c326825308162ea2129c25317550aae242845f0c9e196c93f80a924fa22841bb810d07ee06cc4318b1723224ef44ad4275890a11bc3c9864f0466196c93f927d112e204c13a42998c9e196c44b82330f2611bc9f482aa81b701a406d85d908ea0a640d390b90ec246dc9ac83c3089a0e348c7803d05c10a661c5842305310f5e3178631164d0a66072829885d31d3474e40db80d2036c0a3c50b0bb1036e06d8ff5000e17642f5806924ce001c326842307ee287c0a382e907564d52174c2e907a3356c4108885115d051e3268147270a28ca1d5c489038a05bc30a927c85d30df41bb8a40828f1934301848524fa02a40e28146858b16349c64193838a17720c7c0432429051e22f8bbc81cb0e2c90682d70325036e0348fa11fea01a406d80e50a16069c85c8761044a0f04094924a81cb036c2f38ff500d2069c300860d044a04e437682c50c9a063c32d88951f222d946ad8be481b701a44f880690bce3fd406d86530f82380476d8a1f05d203945f5927f028e28ea16bc23d07a10b166f782d700de07d4162801722650d4e5df8bbd284a2c3a034c3eb0732007c9178399003e0fac1eb80690b5e3ec21a4c00d1d1616fc76e406987760fac34e806907ae345c1d592d5112a22847c8886306a60d246ad8ae286930d2455143bb8732007c329889307760faa205c64d03c6001a15bcb39056e305a1f5c3d71a2e0e4c2f5805307560e4c326865b112e204c1f542438c624a1412140e58c62180c58940c58636047c28980e501890fa65aa8d5b167d0926340868304910f5e1eb83991fe6007a1ebc6530f8211d44b98399003e0d1c32987c121721c040048399003e1904287873b0baa14e42ad43ad8a1e12ba1d5c6310c5a2a521c9c05300322bf215bc46b0c6209120bac31508e234a2034c3991fea007a025cd5b038a3e4444a91df25aa185432a8392803f012432685b7059201c402582b7003e2bb42418d1715322c0474f8174803f0eac1d6801f008a04cc3178b58803f120c0a980691616007c5dc43ab875a23ac4794353954a356c56e42b78592012c1eb8d1715da2a6485c870d21c60d4c15b83aa87af012c1ddd0e300a50eb67c5805280970124164807100960ea468b83ad04b318bc12c88ea875b0114189404b9a2e012416483ad009611d41d4840b00a5012e1d480450c620c140258b38875b01c418982c8864f128446842d3a22e067c92680e101da0d3c342808f04490aae237864f0e7a49f432d8fe7026109d69f48130839315ac1ab401f88e2118c44b88a1003e0b4a0bac27f07ee09d20a9c62f0c622c3203acd5f1f05012615582c91a2e05d4327848b009233245a989e70c6204cc230807502a633b203ac13315fa118432780750bce17d466c81a713e202946578405243a177203ac13315fa18c4327865b06e20db444b8bf900ea30ca024c2c902ea0aac68b8049064e07242f383bb0bea04cc32783ad00320c7c66a8cdf0a460dc47c88bf31f06028c0d992a2875b15cc1d643bb8916193c5ac843d0bea2a641dcc31f16990726245864f077218c413f927f24fa196c0868113022a225c409933d1f0a031c018816d2486072400c43b996b217dc21e840515321cb44ad4327859233445a483270bf217d4576831f19750c9e237862f1382122c327927d0e7a196c0868897102604c40fb83dd00a50c7e2c684bd0af6129c1dd8517024215720e4c40503ee072440287c70e5a26b203ac81300e905d60388bb100e20b241558d170ca601243e08b9f09062c2c5dc863120822e5420294250bfe34ec6c7885b10c21d34063881311ae21e42c691ab02fe0c7c2f385f90bea44245568ba5094a129c5d587ef02ea48a41dd431f818e1c0432f851f17561904a2540498556142c024801886271ffc5cf40bf820a02fc49c42c9805a310a13ac47104ea5232026c2950a7900b6038802d009a2dfc327862f03ee1c944c18c5916621214231815382ae3e447c1825d0262204c40d885b112e23840a986ca82630154098824485571a74145415f850e0b22008c03100210136038802d02be0134637802d24ce31646348b31082627c462641d583aa45e20b7c1c5072501365bb8b8116f617ac9338b05105e2284431804d13e22dd20afcc6f0a1600b203ac42701460c4c32292271a8a01d43ac86ee809b50949338b04805b00b4621404b8372) (q (ReplayFast.packedGroup 6 0x330c3188bc71026225c149865a80030004098869b09420f2a000c51b04de0514098813f038e06f432786310cb6225c409801112be302c60087f3255a122c018873d24fa044c00041bd828a193c0e386310cb6225c4098641273a031c2bb944b21ee0a7487881bd0e3509be0a2864f0262071c318826f184a0a146618bc71026225c149c65d0ace32ec18f85eb19910a162f583dd199109be0e38631028a193c098865b112e204c0f18245984a2f1c66141fb8912356c1ff825b197e06cc300858d0b6a4c5c2f041c782622d220c5c44b13d212ac1db414583222e7c098c0110262071c327818b01ae18c40a28c1303f630bc2f58c3325a60c7c60d8c2b1152159c29f41fb8bd61a6c61941458262071c0c580d7090a179c0fd85eb028a0db46318c6916c64b4c1fc8c4c83f717ac1ee874a837f0d2c2da41bd876e0f9c4f4418b838e12143278131027e00441a281e3037e11840c58c1312d630bc2f58c3325a6306c1fc88a90bba17a442c81bd01b20a4a0c5c4850bce17ac0a281fb0bea0914969818b19c50916657831f194d07ee24a8461090a193c2f383f90bba2d8c0d98ce30b1a47dc2f085f50db21d9c3b68cd51292129414f82850ef90516318864f0022322c0a28c910cba159c18f8c84837f078c0e3864f026200445928b37169e06fc316865d0ace2d3418f85eb16a5071e0c88259026206440088b8b16e22c2c0e38bab1faa2f1c5dc88130c86216c1bb88a916ca2e5405182af0d2e4a9415e836308920c7488084b4838f17ac16f413183f604c4318862d169d04c613784850c9e196c44b88a11026218c0e393a1002204c460941c7838e0912137c19100222e2c1378b7117562f1c409885b112e22a44178b9525a62ec20fdc1e305f20ba4242864f0cb6228445181fa85f318c406b42e983c6064412c42df8ae62ec20fdc011166e07ec60942b78c9e267a0c9c3f903250aae1b682c8851b1214453424580222cda0c1c85910b63e444098f8304ba09140c18246828b11843188011112a225c4508f911026218c7c18245256e06cc0bf83f7028a0ce460942758ece0a7c4a441bf912a22847c888631f0622a41bb81b3037d09be0c88b0a84b30c4c5bf425388162dea0fdc64f0c62121493e81b304fe0db41bb82c917b613442028c76838f1214327845d24fa02a40d983f9081a06fe06b8b1709a2256a0c8d2fd1fea0a2a0c5c41116c504c65e38c8a806704c4249823924c2192c0c8847b1b720c6c0198458826309344ab81cb05be0be208ac42524d9035e1828b30818b0bb402ac23b0b224412008c055073203140388011005a0db45cf405580220e64062807116e100461cc80c5009217ac0348725002201541cc80c504b200b2008c0690e4a0e6406280490c9a196c44b8813005a122c93e81bf112a1cf408a811300aa01a40fb80d706da2d24613813127124e744e3801081af122c1cc806903ee2c946138131048a091c4b8801080ab0e64062804901ae17ac02a40d7873201a439289f1018a00b402485b70c6205b41b6804b163901561cc80690e4a27c4062802d0916012432685b703ee1cf432d927d0226225444b81c51f22204c0c5836d16720adc9ce80d700a9062e034872513e22c741cc80c5009200b4245863124fa071460d40db8f124042065c5eb053103160658ff5018a01a43928b0a818b17647fa80cb031601a44f8850b038e42e43b084750c86036c0d3838d018a179c129837716bd071e5b7933f16d217ac32683f28317032c7fa8b9e828f235446f8f910fae071a092c8130261047e665804b1945032e03481250846032c392811f028e27c40c581fb06ee2c5a0fdc39900d21c9408f8147019604944f8842303164d7c0fb863104de0a340fd8274851b4b54676426fa6be225c450881310c609d49bf841b17f9062e59283d726be1214327839900d2069c0fb818b1d3a1d34146879903f609bc46a428da5aa30d20c5c3d726be225444b88a11f22204c4318f8305564dfc20d8bc2824b032c0a3811f073201a439281f7024a4d7c0c5828d10b2216c7c8881305d2256c6ad8b5285d309d465a841319d9062e065839900d21c94092935f090a051c08f864f03ee0f5c61d84bd03163e0c0fd82ab25aa2c8a155c4850c9e04c40ab41258196051c08f806901b61c9432781a70c8611d43b090b9018a179c092828d10c221e432d86310c5a078c5a7428d86ee2c5ca128be4824b193c0c5865b0c622c741e88b22818b12542da8cf50d5a189c2c7935907860bc43de929d07c61c7428080c5095a049484c418b9142218c1a98b2508364162065c069019627c42ec40cb828e01a4392864f071e05b431880cb089a196c26783cb1faa128496a8cbe82db2ce40258b44819701a485c876108ea190c0a3838f023e1c9432781a70196196c2f383cb0b6a128467a86270b1e1a249ac9439221d032e44a8f9101962ce46ad8b448197225c40988951f22193c1cc806903ee11ac123824501ae032c227805584ba096c02a816d03161fec3e189a3038a26ea13ac62f090a193c007826f826251420fdc069034e204c40d885b11c24dfc9a683f705d1051e0a38068838f096c098cf910f2608cc12e826f0261047e1cc806901b61c9432781a7084e028c257838d023e13c4242935f03f609d4146948d0bce08ac0d981c71f050a3632784bf10b2) (ReplayFast.packedGroup 6 0x7340548b530bea0ee20bac001042a121459b847102ea2d640ca80e12936012c3a691eb12b505d659b80010a562d3c316817501c217ac025927d12b606cc114c42309220cfa10ac00100622c2a0bac001092a05d481c82670dea1c04389831700123eba0f2c38b08461acc1714195a45e0002072c42301c90646320840080ab190402a417581de05d20a2c5b70091047e11d81e4811708e4045411385923102075c1f70775007e1cc801e81c30e64024402d873200b2029c1f700a502fe1c487aa816b125424f40a186ba03aa047c45307c5021e27c89d8806302840384001800200c46124001800200c404780b5017e021c316864f0bd6001c53c80d50ad6197444b887501c1021e0188087198502fe05a80010342023c018808703222e6451380d50ad617ac2fa8529000e2e5c05f8ba081c3143429240b5816a03842b580d50a52000401880ed9f123342070c08f006229e205ac087000200440c880311f1202d2047c031010e0004329808f1f12038438f87c100ea3c32070c5eb0bea32fc0708cb6811f000404381a1214203b404780e11191023e0088191010e00c40008f89016a3b2c0d090a10136196c44b88d724762e84641811f02620a541a7808f044e08543068425197a2fb485486e104fa051205acecb173231ec662864f1135026e326864f173501d63828cd0806302d401881950c9e01d43168113037a001c04d828d0cba15ac42989371481026e22e862d090a193c1fc88ab013506f622e81578c5a0a12089c031032a01d40088a3f0c9e18b42b5826f0cb902d603a8087185d026e31684850c9e0fe445485dd10b221840d98f9110f2097432e810d0aca4a844294031832a01d404380010022091405a809b0c5a0044855864f02ae218443c865d0cb6159c2f380310225055e0d8809b802242ac242864f182a055c7c881a121423e0c0d9809b181e012c2f58c090bee04c41fb834f011e085205acc0d293a30c2018c0a5034202d411383f70061065603a82f8817f501c25380be81c3068404d90a1094e03843424075854a06541bd862d08be06f403a801104520a4c32784110bea177416a8a7e84530dec5314195837a065204dc1a10c02163412790a10452089c22380e1011e026a152c075010e00040c88011048a0a9432781bd209e426c155837b293a297a155c45f191a104483485dc837b01d404381bd00010a969a78b85175a413c3a692d3114a2e420dec1a10c02428402180e111921a14354407588be00040c8801103420a943168245037a001c5d8864f090a01d464984110bba02a40d985e70d52336a0dec245054a000400881bd0c5a117c242864d034201d464b81cd8c9a073203ac485247601d446f85e710f252320dec245054a021c0c886530e3e1f040de42a5810e06440088245054a0adc5d442a5848a117c04380010322193415e82a5060a0aac0c982df05de5274189c8bd15050bbe09881a108be428414a834f011e085411383f70bce02a41b682ee860b0db45bc42dfa93a32aa15ec2450bb10ade3f38ce4850b17ac142429388be0a1624282b6839b17ac4cf4075a4761c1446a8d3b1f220fdc03a41bd906a3c32043c001046e025c04381cd037a001c53c93490509021e44a8f91039a06443298293057a224c04342bd852622547c881cd000206442658086852706f453c81cd85260b7c1828653057a1f041ba81cd293a3fcc60342bd80020a4c16f830504de06f40c8879506ea0af2137c4851142218c137430585260be60c88b7085bf0a4c0de8001032200445108a3f0c9e121416f949d2742292c42c847b10fa3e44003825d23be0434174c56508650b7e0de8293032228842428011114e28fa149c37b05250af60d08237012e001c2f586530cbe1594174889318dd0a4e0008237012e0a4c32781bd00020644008800705be0af400385eb034212143278649046e194c32d865f0c2a1594025910505d2299453893a10922216433d8f9111021d9c12e85c1021a12cc8a442e9846e27a4287847b280e132c4b9889e85bf121400888a110c64e8453142bd8bd65232149c1bd032909167c48000837b49cc00041458dda3aea014cc7d009631c2000c145005200040868191052606f40968b9f0c9e3164245825d103e204c1224293828a00a40008191184a2e7c32780c514f24a0c2b68285894232ea112c823000d05165a48029850a051401486310c9e0004086848504ba3e4442c905907ee207c4098f8502fe08940a8801105164f04531809f11520b840988a6e850b06441428b70832b06440ca4285832205140cac37b14590516000810d028a04b4327848504ba3e4442c819504df4e840e6c01118250656242836d27420b220a2c001032204b412c4131839a0652062c641018900a6000810d002200a40a2864f090a09747c888590262117c1bd92b70822285a0e3c37b143905160c8802916060dec5094131a7422c6a014c001025a035a000c191000204c40a28029037b30945cf864f14f223b49414029826230940a28131000206f43278a79250e4a0c2b68cbb00520c620dec13103222e7a0a2cb49026304c40a2819106f605445b8414580022924000814505160ddc1b3910f14760a7c3b382af129229ba0a2c01114c504c6098837b164904c60008a1c82275274616403183661772000c131028a193c0008b49184a))))) (q (q (q (ReplayFast.packedGroup 6 0x36c566415987024b520a9ca07144e0004025851514cd016e02d81590ca61af43b3901f02b218bc02d85f924b2237c43c865b0936208c0a9823700a6025c122825282b3058c0ac805b043e014a0acc6531126016c0a98cd108ba06ac24189470aca014c02a81c302b20bb48788f8b0655070e02d8cd1000e265415541ab98d626545c0416382a6016c30b805282a7016c0a980530ca6208c95e849b0d7a1d9c0b1821508fe19ea0b1cb4527522c1a0a9c05b02c606ac0a981c30d36014a0e1cb5502664bf45d941ab82c6016c0298b4b13661a6c665416382a6001c02d8cd1081e07dc02983990ca609dc0adc097085a35aa0a9c29300b7056c02d81ab1f1600c202dc1ab02a6070c109816302b600c407b84690c5e194c3a992592816085420888a511b611fc21d8849074e09ec19e87c10e2a1c3c25d8aa900b62b7a0b1d2fd02c5084e01888230d362ba20d5c1ab02a5070e0a980290357056c01a822482a7056c5808153210a054c17280290356084c0148035000e06ac22e828d18dd054e0d5845d005200d400381c30486054c7c582a1269d054e22e8153054349240244243806a001c22e81cd090a2ee20e1c1c30c5a084c9878312842718c49d583751665070e22e81cd051a12145c041ab8356176462d41ab837a00a401a80070bd629ec1cc93431742125c0e18f9f0356084c65141c38bd600a453d934317424b5444b8813169611f410f8cc4837b3b2c98788ea82b7070c018815b0c5e090c0de8833240506f60ad925911aa208c0e1803108d21e4c0008ac315d2078c32982a1154a4a443e08d8503790a8611982770379070e000824302b608dc41182a1000d056e12181c302b600045778ac706f628420e1c24300022b1c5578aef08ba012408682d5142200c407a82370aee070c284901a85ab0dec57741bd959a06f456e426780222e2c59b826718250b0e000801115b50af67e1800c856f4bd4157834c8557208c5dc42a580220004560836f14090a665a78a1d16620e94585429393662d62142d2bd1439099e32784e6819718bc065425d8bd64d0a121c00100222b6c0008243158a2a64411875307262bf46a9869b141d090e0008b00811f023c28041e5a6a230820dec31123a106ae11c8477236206744018396832b491c930418383c600c20bad2650061058e014816310462abc242826e82c72a34a4e8a9a82b7056c018c02900a600c4576414580d22b6a018c0290032014c57e802900d200c40298adb00a602960de8af6806300a402981aa805b007c0388aa0805300b416181750c6200c401480e125aa225c40981950592122c2f5927d0e7a04340fb8299009605140008471005a15ec32780a50ca6058c063933d048605fc0c187c103ca0f120c1c63101c24b5444b8813018e4cf42f5818300010756248842303a9060e30685152172121c7ff8bdd0f9e380a014c031032a0b24014802d063e3242014c48b005a15ec0ba80a50c6200040fb85b70bd64b5414c873d112e04344098163018e4cf40148515190500c60168195000200c45cf82c9000200c412e80e103050976000803102ea18c496a889710260a145c54195805a02940ba863104ce193c2bd8195091605a412e8166832b0a4c0ba80a503290a4e000831f18aa012c4118c450a2a316a0cac4850329099e97e802d04ce4bf40ba84670c622dfc5cf828d89060732122cb9b048a2eca12ec10d018e097486f87f284df119c31881cc84cf0c7c5d841958822524a0c1c31f170d00b6000922f005901263278485032900b61338175005a01240fb8183059209bc2f5828c84df122c318829919bd060e65d949d19bd0126133802d0002060c1378c790092012c28a8c9884df0b24137828d81c23212137c1750c6217ac20992d5112e22844098863054a32120c1c17504ce00b409f81831976099c245817508ce000423c864f005a18c40d88411039a21842ee80a9268a21e40d985e7021a19742b28cd90a560a748b284c70b1a0a0c137418388ce193c318897918a212140c181b0824b049442d4267805a4bf45d2402d800248bc01641eb9902509463b402d82ea18c40fb85f504ce0e64024802d03d6225c4098293051a122c14c8cd102ea18c40fb839909160a64000933d1f0a0dc4063817f09862ff2149c17503d622844318897102617d431880010526012c245927d03660a941148ca0854b05d4318848b24fa06cc000847108c24adc99e8f8506e20fdc063817f0f3a130c5f2849107163f8c28e9178852705d40f5889710260a36000839900622e7c142c001073200c40ba8631267a3e141b880c702fe130c5b242678bea05d40fb92fd04ce0a141468c8102ea18c42fa864f0cb6225c46b8fc119a10a36318864f0cb622844318461256e12142088299192d0a165cf8bb9057e08545c542678bea05d413e8267050a32040ba85f504fa099c14281750c6217d4327865b11321f54000847918b23284245804b07fe49f4664852b0366163430090c9262e09ba142c6310c9e196c450886308c24adca12946884cf09f497e817504ce228443187de84cf17d4000865f0ace099a13ec515000109be32185b30b69099e2958baa848b120c10ad3a11f5249620cac411268905d60009001169205d497e8b0b032a52745ac4195a5fa2c2c0ba8001032a18b42958b4e832b1214327845d0822) (ReplayFast.packedGroup 6 0x3fcc39d8ff9064a10d4018c73b092a1d12016c47108460b5c072838b17be4834148402985c200b2000c0010033176400f4001803e060c00f8049003200c4014800114c62b6c9548266805300c400c8647003e00a4024869d14c62cdc2f58151105e2e2c4508863015207aa018c01f09960066014801f0092014c00c80070c9a322c5318adb0c5a15ac000865d112e204c85f816d166d00b6887873b011d00a60248c80803f012403880350052007c5c58049059200b401a8029003e00c4022864f090610f464b404580522b6a018c035013600c201ac03501d600b402482c906ea298a01ac049006a00b403888ff009200d40388a2c806b0124164802d0906016c34e8035008a3e2c1ba8a8b01962872022c2c900b61a7402292d50c5a1e8a022c2c900b61a740228145090601c444a8f912022356c5458a6f0196526c211838b1a4e0a62022c04b0c5a18bc646403580920b24016805b006a011202dc01100020dd45024035809200d431890e31f162cda01ac7170d3a00d402482c9005a120c025801f0bd64d0c93e81b31caa07440ea404b84ba298a022c049059201c4152869d008a18c43168c8b15ee0a644f8804b0081011602482c9054a1a74327802d09064b5444a8f912022356c12d81b314c6283c1148a6e805b012416480710ca600b40148031003e2e0c56b848b0bf2016c022873d276231f40868c71088609da02dc031009218bc04d8c82805b012401680eb190100b632980df00b600b43e08d870bd61f2477e402d80b601240388083005a2e0c87180008107037c041863100920b2412e8a5b0022016c7e2871701be012452d82490eb2012c0e882f714cd037e02480e10d3a000456b408380b62d240248f8b0585016e02482c900e20a9406f8083037a016a06fc04900e20b24152869d02a623b41c091de81b70dec5b8408380a63b2c5738aa5140e0724566405b94f22e7c62c88ed06ad012602492fd009208e402d808301b6014c08f82c701be26cc0e38b24823f012404180db00a608e416389b31691037e06f805281b7012402d80db023e037c099411f81b6047c099c0010149047e00c800701b6020c02d86430092047c099856b121e145484281e904dd04ce00c80070732477c1ba88971142204c43188a9026602a465490bf12b504ce59890bf18c5047e02d8019000e036c22e808300924eac09981cc81530c548778479092e08e47df811f205204d405441338a2a421414040db8092016c06d815901bf08e421c40db8032001c0418a7911da477c44b8813169211f466140a991121eb41a892b8814b02a45074083809220ac02d404980b601240298083013715dc02a809b05da062c878408380b60124052808301b607dc20b805307322c2c4d980070d3a056c5b340db88ba014c32781b1090a04cc43081ff10f24eaca3284a1169902960248053014a036c5838a2727ee15b42508b9681b7193c5348b48814b016c024808380a63e2c265828a8093020c0148031014a037c06d80490d362aa2024c41108ba016c327848500920434018802908862a5c193827e81bf020c0148aad010600a405280db0bd61934208848504fe2a6206dc08302ea016a052c08300522bb204dc05505da149a041c0db0136020c7c580a5000202a61bd8ac4814b036c041805b013610447c580011fc203a4930845d08f627f432781b100921774430810d036621e416082e923be197c00385e723664e02041c09b0032001c054800101be029404140df88ba27f40ab8a0a8153006400385eb0c9a026c208845d00b6036c18180df02c62ab45d5862d01520df447f848116ca010421282b682c7012c28a804081bf016c00c80070bd6193404d841108ba037c515862d0152120428a8a2481bf0064003845d090a012c0e6862d0a2a29aa04dc15900b6036c06f8163173e006400388ed23be22540258f91013641240b685151889022604482b682db11ec11b827882c700640a9800681bf036c02d80df1f1611ec4b9823700022b0c552836f159a0b1c025834715b9037e50380df0001036e06d81630032001c0b685eb08ba064c5858157169d064e0a8882f0fd62eaa0b6c1630032001c06d845d00b64eac0e68485090227f413e8a2482c7036c208805b0732058c0b680350002064c1ba8a9102b74b940ad419380020544041416d80b6036c0b1845d000e19342f5816d092a06ac0e18479062a1c5c7e289731616358c3ab82f10092064c141810d25c2256a0e1c00106f62a3a0d5c63102a20dec41788971026091c06381ab08f2195a0d5c001153905b648882bf04dd058e20881630d3a00044fe89fb0c9e1214175827e82c74eac22e828d039a4b54242889713fa284c51188130002091c23c83150e2e3e3a06dc0db0032001c2f5809b00b6190c0d5816d11da477c44a889711323e4440987d5038614540b18631255a11f40bf8b9903f6326a0e1ca9308fa2b9a0d5c0db0032001c0a9805a8033006401a800081b7036c01a815980022bb206dc0070bd6026c06d805b14f2143c887873b042205b47e281590506233436c8879274a159432f416d80022b0c9438a9282b31cec108910f0ece3f1428a874d05061e3415983ff082a2f7206dc0db006a00045618aa5140e2a4c566864f0fa5036e003805b02a6036c28a81590c62058e0b68b0681b700045618aa51526)) (q (ReplayFast.packedGroup 6 0x29e4a0580ab08de204c46b84f70f360ca452483b320e62a141fb8ea10339070e53f8c5d06ea32ea0dec7bf2399037631c80dc8357427c27a410182024564281419f8aea495c0c5c50f2902409a0bac86f1755058e59291d5169d044e0dc81bb1729023e6a68cf703f2355a044c613241101361c5924d033e2514239804c80030004022c05302e10006072816307ee0114000801d06ea044c044808e82c7062c0b1818b080a014c0ba41138822044a0afc47102bd06a668b808282c7014c0b141a3883a03920cec651015103a60ce932f01d10676213922f032506562a3862a825f24b4223833a81bf111c84b40ab990201de0558a6301be04bc5c58077192e125c21f837b182502ae06f8077192e02ac1108c8a815704bc5c580df239e310c24180ab15b601dc64b841d092e20ac21f8b3716c6304a03bc077166e04bc5c584970f224bf47fa814314c501de640846f01562b6c0ca8c910be610740ce8c77085a07ac24081bb0ed221740d488cf10160a7c36f820f00ee0b6c1858bda833b02ac56d812f171643540d9819d10b62174409880b03464bf453141918b0606420d1c41d01be42fc8e28c8b0afe32120cec12f171602ac56d841d08de12642418c43239e298c1bd837d18264c345ed419581be04bc5c59291015610b42c682390c7218ac2fe8adb092e43547df91b103be030c013803d008e07ca055c0ab01bd04be09780df032a4724648419b8b1a18f42288781040a18ac37b86fb075e0c1c3db86d508c90656328819514c632040988b3701be066c40f8813217e322c7968131166e207c40990bf191615d406f419b832a298c82482ce832b478c06f4001800209c20c9c00103450166000805880f3000403c418f80024aba0c5c00125bd06260008c28830700047f5417d80023fba0bac00114d905c60008a8682db00046774163800229da0b0c00119d505760008bb482b7000457f4159800230da0abc00117f5054e0008c6c82a300046734145800232c2099c00119b902ae31c80ab24a904c60008c950c7e320409887bf08f61fa4621837523de298a098c001192a320464b846302622b6c097841d1d424adc648885d2082202c7ef813318ee298c0db91c5028904c60008c950c7e04c46488005015647ba098c001192a18fc09841458af23212098c6050cde02ae0558131025e2e2a098cc8114c63fd4098412f828a04bc640813300021efc64a41458002320464a8b3708c2051456d841d1d424adc648885b07661efc64b41459902026c09741338002325431f8d19192e118c0998c77026a2b6c20e8ea10d96324442d85fd11ae423c17e4135a4e206844b6860b052a057411341338002325431f8d19192e118c9de885910b63e4446b8d5b05fa209c648412f800232042428c9514c61efc64b8463025e107475086cb1922216442d885d0bfa18e41d98f9110162cdc11b800b18ee06dc12b91c5021a04446428c430af21cec0c4412f8002320464a87bf192e298c56d8083166e0dec609837d17b604bc986813186ea310a097c0011902325463b81eb0826216c1d98c9080c30af40304125825e0bea08fce0103f239d208ac28514c503ee18a93051f9503b631f8fa7010503ae31f8d4681d3026c072c0011999016e0e28f911096016a070c00116ad037e0008c9481774f6ca13800c8137000404d80bb23d233ba05dc0ab017647a497e800108223f04470886320b22ed2065d0d50ed24c8205dc00123d22d5a055c00123d23252054c4850c6e118482c85dd024a216204dc00124160162047c0011b31020e0028007011e020c938803d13c22322049c4950e760b8494a40619df20184780408f8106001400381a1209e49c4300818f049a089c52e80e90d09020e7c48005000e181c0d0858d0ed642ca030c77f001901160008a61082229da01ac0011ba500ce0498a588053000474c40059a2e001200ec0011cc9001601994a5200200d400e8f8903421ceca1b871f068a08fc0fb8f071ce200143fd88b50cf1007600e80331f12182c80080610052020c047804501b5023e516875300823e9442688d724ae4f0c3cb408380c200740228b9e80533e2400e802900c2400402280db151501867fa8034808b4ffc02040299f12007401a8ca327fe3fd45d0401d80663e7c01a8029003a0184305900127e601141bd8b71185e01c6319940a80c300a401980350342182c0989001049e49c49f98c25088e1124030837917d50116127844924e204c4246824d008a1ebc283401d81da00a40198f89006a16dc00e837b187501a624682af022a098434a4029806601a4014807080c318fc336848d055e109411683ed0cc208bc07d87af00c20da2038c035049e4f04212924080d3182c9f94029806600d42db801d846e11dc14d819d039e00740144033800200cc5308e99006a08dc63f87c1105612545c4837b18220c549838515070631d496f93fc80b736b496c83ce80931da4992403380661e5444980348067000401a8049017600cc66790e115110126024805b00023e2461c405b8002016c0348cb327fe2eda034c03502e20654887405b806a14544494053800202aa025c001074101260008f8915110116938824f034204c407d81d7044e01940be4035a0020a2a00fc19b02c1006649c8006802311e49764001803200040088069003e125481c802d062a) (q (ReplayFast.packedGroup 6 0x2ac06c8bab092e08e43d7810b036606ec12f8ca91f62169c1fa842100d6417a085c0a300f2107467180cf007e05f41bd8c2f257a02ac06c8bab047217cc8bd817f001a1da4654818d1f621d3463184830bfd01ee67180a300f203645d58497047217cc20e80cf007e042c2b786d30ece045403d80ab208633a48bd924506f605fc3a68c2f031a11c434f93590c32213a08ac0d91756028c03c856f0ece042c0a88639092e08e42f9841d036606ec12f8ca90aae18ac2c88115054e33a495e924501561d340c681af05cd0456067803f06f630ba06cc0a300f2118475040cf814601e40a880d9022a11842fe8ce325fa033a08ac0d9027e028c03c8151014e17f467140d982a215f48468150819f3a845d540a38146054406c80ab24d2033a051c0d90156108c0a8811519861cb467181350c163e8420d80a317ed045601f811519c6054406c80ab24d2330c09280cf026b054406c80ab24d22d3c0fb8f9f09222eac1d18651015233a2092c405083632a45fb837b06ea30bc9868c62822b054406c80ab24d21cb406740d98732330c055815101b2035c5a7863f003e49bc67140d982a203647cf8bab090a00fc0768b4f1fa20dd4674882918c503660a880ed019d035e11f809a819f32a45a78151239a330c067803f01ae2eac7fa88f681af330c23084052586216c0a88413000e0ecc0be40cfa3d20542012c15d004a182c55640258bce18dc3ca846102ba00947de94711b1e17fc24c80ab0e9a216c42f881310e218248d58ba502fe0ccc0638701175605d428f8da716ca4f74272402582ba120415f8b95257a02ac2fe8609174a00945d58fd516e24c347d893dd0e6500960ae8ff30cd2143c887873b0ab61dcc8f08962803f04fc053802502b6035c03c8583003e01245564025819e47a4070802502b9033e09f80a723d2033a06bc0a715310126067804923d22a62024c0cf01ae02ac20880d9026a01244ad40d98c7e01e42c1925f0b5619b206bd269281a01e2067c0e102b601643e080cd128a05641b68ff302a5033602c87c1015602e602c816d08c612141199273265e06849388151031e1c7c0ac8e83018e48ec23688dd08820e7406740a7807e02d4053805902ba51240b640a7816a07dc2db80a712b607bc08984030ed202e45858d17015610b47548dab0b5a2ee484e87531d4d02e63b4840307c9029e05a803f014e481c31f80b91f0e05fc1f78b7106da2dfc18082b48173116c7508449240e096434682b4814f2c2c2f9841d272e3e4442c80a70d962d62053c639092206e424284510f7e029c21f87b92842112459287670f8a035c1bb8589162e18ac2ab8696816b4bf401f409980b205b201fc09902e200fc68a8a8a813305c404c8a2d0c1617f45078a85016a06cc0dd941b14dd02d60b8860b141e0264516803f151617f453c841d150a179c05a8a6f091e262450e87bf0f720e8c3b380ab00f701ec30980b8816b00fc5458099145a02d44158a1c816b05c43058a0f013228b401f8a8b14f2107431e87bf123a410c52484eb015500fe04c8a2d1f7e125c86a81b3007e29bc05a8a81022a02ac0928a850ed2345c50e863314f210142408463013228b411c92c30b623f542f48fbd10b21d443a78a4901b20334381884b04d60f4c1c183871f5e0a8c52b412594f2101423181712586216c1d9815e822b2a0431981b314f20264516823902e2219446a86391096488c4458a850ece16341de862a816b29e401f8a6f080a026451690d5036605c405a80ab0ea615fc53f8115150a1da42f782690c264eb208ac099145a05c431d82390b1a42dc297862a816b02d43808114816b345c50e8a79007e29bc20284811f7900fe04c8a2d21aa06cc7df8a7902e2074c9488a0f150a10742f980b50e9a1d4c055803f143a45ec0bf818d14923f5454081150e023ef42418a57095a04920c6c8bf26b2032208ac099145a05c411c819e816b026451690d503a6283c9488a850be63efc0b880b5143a1f7414580991fea28b205aca79083a02645168239047e491408a85ff0ece120c52b86211f624f0204cc18d150a29e42428099141e02d41cc8171010628747e88a8b0f7e066a0c6c17114f2121404c8a0f016a001450e8fd1037a2a2a04cc0b5031a2a2c04c8a85037229e4207819c813329e40b8818d151602d420781c514de1dd404c81b30339071605a840f031a2a2c0db819d8ea602220c6c0b5031a29e42078485033a4cc4542419d82e217f468a8170831b05fc0c292611439057e68b8a1c816b02ac0b8818d141e49a453c8a1d016a02ac3b0815e831b057c3a680ab14f210740c680890ec22a2a044c4630d961774044885a831b05c40d981b7037229bc0c68a84816b02d4545415f94f205c4055819d02be2a2a0cec63d288d057e055817108c602d450e9269141e3a8436b8a84816b02d42428fd0816b18dc23780ab016a204c46b84f723563e8c3cd80c7065205fc3a68701149244c46d38a5706e228ea05ac81f10b602d43ca817102be19440ce415fa0b20fdc05a879502e2057c0ced1c90271057e242825b036605c431c80ab016a18dc23785b7272e39545078147034e182c7d1822b0e9a19ac71f84fd278e4dd205ac63708de29e4a0580ab033a207c42d93bd20b229bc1fb841b083a0e2c51d8a0f1a5e2a1432880b502be0a2a0cec1710c6e) (ReplayFast.packedGroup 6 0x31c2029c001090a04fc20e94491b92001c5a6863f1b2606b42fe82c4809b19440dc85f3082e09a2025d3c5096100c618a803080731d3492240358ec24d62014d1cf1139007e02b8f9b030d000601a8153003e03940148145090200040ad942310b2212c09d815d21d6248a01ac03501ca0dd401f809900520514240800102b6007c979804a806b03941b68158803f02ac029803f00b200040ad8029028a0394201915b0156007c0b08053007e02640728029028a00040ad8403090200e40708637006a3ef46c78701018e448419481588073014c01f940500a600fc0a5815d0132039423180590002056c0148145277a080c42d8613281a235c0c7931c806b00a4000842e803f02ac02980e50002056c00f823f014d007e0558053007e016404c80e500520514000815b037616dc201848101c218dc20985f30f8210bc7de85ff1b1e05748bd87010e9a031c11c88430ade05fc6d386d30eee063c2c78641021d000600f803f0002014c0554001803e00fc0008161000a0384014814501ca104c0ae803910b2212c0654001803e00fc00083f700520514072848100a6020c0708dc90ae6022200fc029028a01ec05583850132016c070846f0462013400f8793006a13fc0ae849509120d841878851259901ee02d804d003e00041fb842701ca055c070809903260ddc27f815902ba11c4197405b809a007c997824f01ca0564222844906c20db40a9404d8e7600d60a9800101ca0db401a404ba65e038201ac0e902b1007e0148145003e3fc444e815d01ca00740b08465005205140008035084e02ac13a80e4806b007c02c803502c21f0407e403581ca007c014889d02ba00740a2401f80b2224a00ec4050e52007a000c035027e0074029808301ca000405580e1046200a40a284811b9201ec3238029028a22a442d845d070a1e542408d6d06f605640c181dc806b00fc04c804b01c218dc01a80ab01ca118c0148145090201349de8fbd1b1e216c194907302b101360728029080a0512025c035015603940fb823f05a6048c0b0804902b900d6072809908c61e4c014814509020e141fc804b01c24cbc0ac803511aa236c424836d02a612548e7815d04662144187832300b61d348278160809703941cc80d6807300a40a280e500a622a40554035813248ec93980ce80530394025804d006a00fc014803902ba1214055845d013605841ba865102a600040d885dd10b206cc7c880cd00d335a4086806881374b4c01ac04b007e00e40ae80e5090a0134055803502b6265420780071ad6026c070801d253202d4325901c816b145c0f086b881370f7c04b807a8097013405580e50072057402c804b02b626540cf404b8096038401c815d009a02ac02c80e50f8202e2025c099007205740728485009a3f4405540399f3e056c0258153009a02ac072848300720264979816b01c100e601f809b1f3e056c948882b0071026e00e803e80973e7c01a809b0096473c01f409b83ce1f643f8404b82b6012c01c404d809a014c01f805901690136029803f013200d40ad804d01c218dc7cf815d0e5a058432880e5090a118c02c83990f8202a40a3841b1f46055c3a68e3f051e0b8a01cc1f702c2038401a80530156061401c808b013602f40dc90d502b902f601a8e868137014c433408b882e02aa01cc03900fe129c099403980a602ac20b80e100a602ac0c281f702c200d47338df30072428c74381b92836057201ac0e5013600fc05e815b00a602ac045815d132a001c8a3873b0069022e04590d4817b026c01f84250179033601f80bd86fa055a045c09b07ee06cc045815b03b6108c0e980070156057422e872681170f640d9809b007e0fdc02980ab08ba022c0f3914702ba121495b88591f22095c39d819a811700fc01487c100a602ac22e81b3000e26542f9815d009603840c282d11012202c409885d048202f406881530116056204dc16d02ba06740d0815b019a026a0d0c16d02ba026402c83f708c63e4c0cfc27702c106760b6815d0132118c02c84230f82056c750819c82db435402c83e1203d02d60b680e508c600743e081a3016a05747c9819da08205820cdc11102a504b6096857d02c906360448bc10e0a2ff2023c0470961061e362912282fb17f42ef40d581aa07940688b42808f011c7ca41738c72407206ac0d301aa2c9209dcfbf016a04ec01a80e482e3406471f415f85ba0fb20a8c471030d04d61ca83fb15ad04961288f46822b3a4408a8dfc811f07b4047411583f239c2085c609203103ce1f082f481b303cc06c81f9040e3a3206ccdf903fa37b2051cb49003e2d4a044ccc300f701ec06c8c6280f705440358b4f092a1c1c674846300f6338c05180791d423fd45d5407b80d62d3c051807902a201ec5d580d918c61254383841d19d21b2c42c884b25ca443c6548767036e248c0448173015503660678375007d01ee11b858d0c7e18ac2fe84972286152c7cb406b80f601ac0a8817d239101ee03580a300f2054420e83b310b61b2c9fc8bab252232a2035c07b19c6028c03c80d91756125c0a885f3083a1184067803f02fa1efc95e863701560dec617806b0f7a1d9c922874d021632a494e8dab09024ef40dd87191b1e21748bd80c7101605fc6d3807d17ed042e11c80cf007e3ec447b406b814601e467180cf007e05f41bd8c2f257a)))) (q (q (ReplayFast.packedGroup 6 0xc400084770c7e1cfc84440318002481c80081ab014200c415d8057085201bc03980e708ee08dc2d5800703620492073c00108ee18fc7c380010062039c039806f0b1a05f2073c0010332040a050c00108ee18fc7c38001014208dc23b81cf092a1fa401882b1055e0c543f292470a7603ec81940a1846e11dc0e78031055e02846e09247206500c680080e900024004073842d0c1e06bc0188477073e08dc0e7816d06b607bc0bc8dbf200906c692381ce835f00043048477062a3e2c49f40ed8ce20002018c001240e400401880ed0c1202ca076c0010062182400088ad240e400418a93bb092a0d7a018c001006222b490390011b6651dc9dd403181ce00c202bc05701d906ae0008477241d03e62fe800081cf000423b863f1f0e4c3400080e701f22062073d0010862000423b863f2112039c11b8315091a0d841af83430aae0fc43d7859b0cdd068e81180131cb1064e01e8192813b02740c941a1802a004c01b8840806700cc1ba8c6e833f00b401f419d847a08ec013417b82f600fa0cdc6a71fad065e75585bd1eb9064e0218168831f06dc0ad932c82af055c8e140839a2e020a07ec6090b5616a49bc405781fa015a016c02d011106262eb935c83074234000412d843242ec8aa40ff8cd2000207ac07f007d01c63df8e8480a74bf431f8d19199230cc02980ab01fe0db41bb8c6905522fe2029ccc91762014c676812d01ea01c4044412d8c7e3464156411d9bce04d46f140ff8c7e065a07bc0f701fe05140a58e1a81ff38440998f4c81ef38847b381471ea503be21083c08153052c6fb4075984a01d404440a589d216ac02584cc80b73d7c7a5939f1d5901266fc81451be900e60ab801d80fe083a007c0790002505c5808079001e2ab400e92a902590076576849700f2000431d85830cda3fd413185e715a23efc1d4848306e204747c580f7157a2a640778fd105960bec13980ab15fa2b8c8ab8769080a00e2007cb0115da121405280491fa202ac07f8afd0ca200740548ae307ee106c55e809b158a0ea40078ad11f22016a07fc001104e01e2024c00100f2160c02483be814b062454c8237007e01e4052812d030603fc23b82b303b23f2a0c4c03f15da12147e8837b01562b14238812d03060cbc04d8336825b00fc4828aec81eb03d4096418780fe38020c1cabd06fa2bb202bc0ed00ae2f741fe8bd480af0fec02b41379c3e38940a28e14800b001400340e18c160002060c001027e3fd414580e1280643540e58f9f113a3efc09b809f05120c244b68497157615e42a880c10dc901b631c858d23ee01b431540e1827e2454070417b879a0df41bc8c2482ef03744b1412589de04947a285bf1e9104962dd812482db37cc76a82011d0d01f62f9807c82d718fc00291ed000d0376353904c8177472c00040af81ba05ac057803d0002085c111821d24ae18e40ae896d216a19bc0039079123602ea057c03d0002019c8f480ae82d703740008223043a495c0b0c03d0095057ea108daa81bb0374000415d8c724512070cbeb01c200fa016c5690059056e2fd802c82b3137c01641578be200b20a9c5ef0059052e26d802c828f1364016414589ae00b209dc4d5005904d6269802c8267138c016413189c200b2091c4dd0059043e370802c820312440af4093802a024a077c0ef0661020e09f80828143125405040fd8832103c2018bd281db0e5409a8ab681d33e2c03c40bb81764fd2072c911169101fe03f802c814b029457640e186fa0dcc62c40d9845e07cc03c40d782ee05ec02cc22700b100d60d7803480bf022405180ab0c6a017a068c41f083a2faa067ced11c96062476940cda302059a065c63d00010326692818504350206040802c81870a5c8a7406d818601b2016c02d197502f63488eec808b1634889402d808a00b40e140b98c1601e2022c02d0002014c62e8cdf09060db41b8846318562fcc90380451699014e03b80b4808b011404d82870a0a329a016c02d00ee014c016c02d06423f22029c053000225b457940538172014c016845f1d42078c00090b719a502e6016800106ee2fcc9318d2d19be18cc05c8fd5169902e6000926319be014c31f8197281604c205ad263000101de2be800080a73fd45d2402d985602d409f8ff50002125421f802d169a03b45d28cdf15e602e404486332816014c03b40b9800204fc0768af3046e37040bf83ef058d00b67fa8ba50002125421f80b5027e121405c8007005a011666f8fd1190900b62389039005a207c7e98cde805b12143638d691ab604346538045005a1a6455c40b98002125421f80bd0172216c40983b3217e032205cc461256e50941fb80b881934dc424a843f062a335c31d873b221e258c3b684b7075902f60008485221e4b943b38ca718e650946e4885910b6212c1d98c8719ae248c2b98af48173092c65340b5807e48bc615409b884210da04cc575035644bc080896280f702647bd807b1efd026604c87790f0a3dca04ccf7d0ef63daa03dc77f1ee1011620d807b245e011203dcca7091a40e40168af3194e3ec411b8b4d00f6416442c8f91076a1c0436390b910b6329c7d88237169a33641d98cde80f7329c7d88237169a11841da8701091a40e40168315019211c455384190932216c85c8fd3174d01ae069806a80b7355496d8d6880b3036403c4057880e) (ReplayFast.packedGroup 6 0x7c80c802700b615843d78e5901a21ecc02280cf1dad016e2cb807700ae06c400180cc802f02d400b401f80ae01dc070819300ee1652009c13f047e014c930932f24be029c03a4005800a004c6fe813b1dd900160028ee280270014009801f01ee03fc7bc814b1eb5007e009801f00ee053401f401fa30e38e2009c005002603dc70d8e1100ee066c78581d10b72001a009c0ff1c5500166be80050026007c07881990a1e017402d901d01ba0e6a02ec1990315007e0028d7d003e151c0b98d7d010240642a7854d1196068c105802b00b9007e00980051afa007c0b98d7d034606c47b0862b02b2165c7b3401fa032004c00285550aa6007c46581a31ec2082c0ac8f670b5216ac02ecf331cc23dd47a08f771cfe1c847ce805c803f1554009800501f2007c02dc0e71ec1007e01a8e590086053c01f4013800a35f471086a7003e12c40d880132046407407c854702f1007e6be850f0dfa168c0bb40059afa001400f8e1b0246386402d8e290103151c816405b803e1e1470d402b8a8e167a00fc01f0ba200ac2d58115017100ae00f85cb1afa406a00fc6df1afa1f244658e0b1afa40642d58e05041637a40d885a90b2e4604714862b1bbe01742a98825003e389a002cd7d02620014040802b017a232c06c90190b5606c42d48597032a39f40fc8131026612cc6be8f3b1d6e3d9402d918100ba1b5472d88251ec63e6c68e40d99afa1f2205ec0050ba216ac08a402b800a04c40998f5f1afa151c2cf8116800b04c409986df017a00d47af80d91196038c79e854f0332153472e807920323db40028f2f1a3a20c441b9017005e1f8c400802b0642041c72140d9826604c405e8f5f1afa035e0d893be817b35f43e480b8814b03fc0e7400380ce00f4001408f823a3792046c1b1046e131485085410209016602c8e13028a388a02cc14702663d52026c14b026a3792025c3910201011621883f5085d009e11b844b08ae23bc19d939a802f03fc00b816702ca158403380370007000c0524017824204ac00b85ab004e038404680ff00f204fc0c9804b008a042411f80eb00a6016405380ab0ece2e7c0268cd0808b01e407f804502d1023607f81931cb1011607f801502c20114030ceff1dda04d47714045821605d475e8c331876512403a40278b56005c0908127024a03fc2aa8045230208ec04680092576009c03081bb11960e6c42a812880c3023c03c4045824a189c02f804480b304949b28f86808b049c090802701fe064a00bc5ab002a03fc0938017008a0484013810b00b1017e2c8918080b3164409790c4802f005c1e4404582420d0c0d9932f0bce0054085804b0b524764070805f00f100568a7801501fe07d402c801501fe1c040cf8061273e13cc88580450ff9018600a80ff00b2067c45d8edd01c237dc0a58eeb021616a441f90ad0da23adc07c8eef06421adc76386a113a60f1c19a4059802a03fc45d81f5033e3a2c6fb85ab1cd607e405c4045817a07c4775403580ee060a00ac18300ee22ec8df80590d5a453c0c18035038e1c7c3fe91bb0e3244e4022914f0026005445d91bf00b203649ae82f301ae018409e40d780b23fd498680d6808f38747b4814b1e9d01160228047228e08e422a844b237a246485e40d9a37e22ec06c4061a056365201ac0df03d622ec07f870111661ab400480350e3e1c743d086f902d900d68df805901b21ab401a87a108e246ec079842a806b453c87691bf00b2036435686ed127e1ea401a879f08560f84030416da29e004c8df805901b205b406b842b0a1601120b6d42907b5037e0b681eb117603fc8df805903fa036487688b31f3e08e40ff854b205a037c0e3871e81bf037c238842a81bf037c1e1842a83ff1ab417982651f2e0cb438e41fd8472153c0c482651f2e0cb434441eb83fa07ac45d816d01fe46fc8a780170026016411c80490a9e175c46c41fd80f222ec37680ff03f907ae03c88bb0dda03fc0f581fd9bf63bd410391bf1cdd07ae03c88bb01fe012403b803f0a8e01fc67b81eb237e453c2ce81cd217601620fdc0491dea16e47704049809204cc0a58ede83eb064c8a741f38d9e42b20f6c0f1047a3f1a0c6d0ad0336178a022c1b1008904a682a818c81af04a40fa80d702b901c603b80e8800301c400040a5814a00020f5d3ef0001014e029800081fb03f4000416182c200020b5c16b000105de0bb800082bb0574000406d80da000205cc0b90001026604c800083d30d64000404b80960002023c047000105ce0b980008217042c0004191832200020f3c585000103ae075800083cb0ec400041e38dba00020f0c8290001077e228800083bb0ecc00041db89f600020ecc5030001075e8f1800083ab3f7c00041d38d9a00020e8c98d0001073ea2e8000839b3e5400041cba75e00020e4c9630001071e68a8000838b42dc00041c38afe00020dec723000106ee3028000836318e400041af8f7e00020d5c579000106662ba800082fb19bc00041798cda00020b6c6670001049633280008207198c00040fb8c7e0002078c63b000103a64b6800081cf05647b34073a4ae000202ac00100f2160c039805502d1028600080a124ad01ce03c8073014300040508503011a1f22050c067059a1f2202ac00100f2160c0b3812700aa03c2039c001211e01e2037c4f50001015e30480008063)) (q (ReplayFast.packedGroup 6 0x2741668cf6807b121412a810d0166028c12b81b3007a03e403684c90339005e00b81e30185005e02e81ab090a005c6b480e1021a0a7401f910f0e7615842af85090027130428b8012807f01746ad80330c6e502c01f80d3013602aa02ecf91102202dc0444055883a121405c8088804f070c0cc8255014e01cc02a809f01ba009c0ec80bf00e60664052854300ba003c03f8cf6804f02b42ac8026813f143c0cc809f00df002403740558e76443c0ed81c90db2173ca17403f989a01ec650401d803a00fa000c00100a901660008058811f000404740db80021aba06cc00102f500b6016803e807300e401f407d80fa00fa060c0c1007d035e072803e80d701ac01f40d580024eea04cc001013101fe03f803e8047008c01f4033800200ca069c915007d034606d803e819f050c01f40638002018a066c37d007d03260da803e818b23fc01f40078002001a061c001027102fe00084ec817b0004a2640bba3e200fa05ccdc9007d02de85f803e816700042d240af80023caa056c00105b102960a7803e8147000499340a1a02200fa04fc00107a902766ec803e812700046a84091800202b2046c37b007d021e088803e810b034c01f40838002041a040c155007d01ee1ba803e80ef244401f404f846e013a038c03f0002020c0d0905080cb000401f807901da38f40d586af030d0026039870100121f2202fc5e70396056a00cc001046e006407c81ad00060daa02dc1b3005501460d580b4809f3ec4018404588f2163407c80cb035e0114102868b017e518201fc001007d012e0cc81c4802706c400940478b52011a005c1b1001501160d784a880430084049403d81f247da01ac0010351007e00085970b56007a017c3ef08b6422a014c00101aa00fa00bc6c700f1004e0d281be801b074c0154005996a1c1460d4003894a06c44439275075d00060f38035002e003401a803d0b5601c403c8003000203e40098004801b00f403b81f4800300f480c80350b5216ac017807101f2000c184830d0002232c8ec833d085a15c40064003806a03e401e802f00064bf40064001806a03e401e85a9000240642d5807100f200bc03b8309061a00144658163008a0614a1b84210052003201ec077014203140b3402f8dda01dc04f809d1cb100ae0eb81d5017600ac01e80e109da017c0cc80591cb2012a015c02b01c207542d5802f014a01e2017c11f1d2900ae0ea8e9500a2016c0158e1f1ed600bc7b5814b1ea23734040807a805f387c0a58f511b9a00d42a786d90332035c72f80792032232c266854d1e623cfc7b7802f0d7e0d54027402b80b6014474a802b026e04cc0a38f56805701940cc80d701024064465802b023202140998e071c5a08d46f540859ef63cd411a8e8080cb34440998dd480b7056c01a80f51c3d0146028803500ca0634003805b03363dca032c051006a3a542dd818d000d014601a81f3031a001c0cd80ae809f09b4027816b000e51347228141016e046c02887f703823292030c1b1268d016e2df85b91d5d015601e91b8809b02cc006404b81760036030800d00b6005c04e80e100aa06c42d58597004e019431580c30146013402580ab030a39bc73481351cd5012e04885ab0b52038421080ef01fa021435a81910a22012a026c1ef011a0132030c00d00b6005c04e80e100aa16ac2cb8237265e497c68b805324c2030c030807502ea2654a1b401fa14208dc2a0801e80cb35bc6bc81351ae5016e070800d000e009c096803d2776016c0cf8ef315e20d22006c1b10b2e01dc07f80071b0e02e4315812d007a0194043854902be0032058c089016202aa00ec15b003902a60d780a88167153407f80b2817302e470040b3a84203fc08185470a9a02ca05ccf0502963b9a059c7b703021fd2057c1971ea102a60cd80dd0f6d027e87280a8809306ac0de403b836203840e5803a808f01246fd8ef5028e3b8201dc0e100e600de0d880e1006a069c0748037084e02bc2118227007605742c680070c4e1bb425886811b5606240fd8046807740640d8803502fa005401d938d067a05ea01dc0350c4a189c0bd902d177500de0d880e1006a05f400a81a71f4202cc04f803b006e0d040bd40b381c2069c0ae86270c4a40b40b840b18c6a0322029c053000d016607c8062808f016402340a781c201ca013c027014d02a606e81da804f009c09d81311dc1029e76e80a91dd5023e2628105214102360898caf036e2ec2032c2b91d29017e01e840880b74eec0ec404d9d123a3c09a8e8a808b023c0228e79027639ea022c08f009a04c473b404381c2003a00fc1b1046e4284262862b008645d200bc057003e03fc07080170166011403c819f01ea37da022c01701c2015c022803f00fe003a022c597002e015c37680e101660114683901a808b007c00b805701fe0384059803f0b2e16ac0f684ad011a015c0d88cf71bee011409a814f230237d2022c597036218aca409160804f37ec09a8df4803f16ac2d480e100ae005c0139019003e10c4217815102f5009e0ea8d870a6d007e07080fd02923b6a00bc01700ee007c85280c5002d007e02b801701c206c400f82ed0476017a00fc07702ce059403388b8802f015c03b81d7002a06c400f85972032064c25880270c5601142ab8016808b01dc070807900ae075c00a8167225a064c05880650962) (q (ReplayFast.packedGroup 5 0x440168e4101b6385a008c00f000e0224042804900fe056c11f81f7002d003e0038089010a01240fb81b1047e002c07f8064801700b403f823f03ee37dc06d8014801308e43e440078006087c5cf40059bee03fc6fc4003800a000c0078035169201dc00480070ca200d45a481e116b2118c005836512b5002e01a8b4903c22d64231910f0ece3fcc00480070ca21214005815300221b2c2ee88cf10b206cc0878f9100d22c5a008c03500222d22005c73b006a2d240f08b59221e002c008c41b162e4c340468b24801706ac0048007006a2d2424280e10d9621647c88d69021a157c2848561053a004a004c009006a2d240f08b590ae6071404481ab0c6600dca0580aa801300d406b4003800a000c5a48009000e51245ac81e101ad00260fb81e302b601fc07c80631bf1000e004800300a61944a2485f30372002c0088821101622143ea807d17d6006482d8041007208341bf816f00ae05fc3a6858903d1006602982370032022480d89e90b1217143b384ab05e90066319923b10ca309479180aa8023002ca248d5b1a560284650810d18b21cec02781c9184a48ec044400ba89206e446a88db1f22202c6ad8d2b014201f4650810d18b208245f54003846e025c07c80890c66000c0bf81ad0156502c434800b1941000e11b80f90022236c4058003001601fc0c78040802307343a68237012e022431985b710ca1e64055845b0031002607d8009035607940298011005e3a82008c0b519a1002607d805f00fe002407d81f7034201c404880d50056006c03381af03b23344047841d02fe055c02c80068013007c6fc4005802208fc024800501e2012c0048098802b00b400a8e3c800b00a42428029006606bc11f8083019e0364046806b0042443c0448c3b0bd2009c0cd8023080a025400240339fe6033a014c23f0052020c71e81af0e3e08fc014808300ea38e2013c02d002b00cc71a40118092009c0088015007a056c01d403d804e004400a803d007701e40448cd10176206c4708cd11f8200ec055403d802a004403f802d19a2022401e80bb010a205c40a87f9101602040c780c9010e32847d88c58807b022c058401180a211e412a81af016a02a4008923f0e1a1c4c01e81c7008e038402c804c807b077c0d780cb0a9a151c17f87b6806701e403f815b01fe005e71b8df9017a50ca00ac01500a200540d7805d002e01140034017890a016c6aa4015890a005c01980c3002a00fa019c017090a00cc00acff3002a0c5411f80890172104405580af1b6500ce02e803d08c212140e280610366095c043803300aa077403c885b25a64ef4626406181f2163425180610126) (ReplayFast.packedGroup 3 0x203040014001800a000403c400380062e7c0008003000e00d4556400780062c2c003800583320012003c003011202dc409881b10b62384a128b9500f603345bf8b650e76078497a83ea800b060c0218001809207dc003807f02b60004002821f0059001e0018b9f0006001c5858d170006001c58580d1000600c40624005800a3802003c049000e031c042806f0111001e00681b102f2000c0068007083a002c00480b5004a2ee2005c00b001b01fc0ad8007083a08fc0fb81990112021405b8815101600740d9800f01fe0032007c1991c6e036c6fc4007847e07dc024815b00fe001c0448085001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33171 : (runProg 6 (evenMask 217) (s33171,get4 s33171 0) p33171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h64 h80 h96 h98 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z574,Z4736,Z574,Z574⟩,⟨Z1418,(R Z5420 u96 96),Z1418,Z1418⟩,⟨(R u106 Z2272 106),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z161,Z3716,Z161,Z161⟩,⟨Z905,(R (R Z4872 u56 56) u120 120),Z905,Z905⟩,⟨(R u29 Z1554 29),(R (R (R Z5604 u56 56) u96 96) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R Z7282 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z294,Z4055,Z294,Z294⟩,⟨Z1031,(R (R Z5052 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u98 Z1859 98),Z5995,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2734,(R (R Z7476 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z460,Z4399,Z460,Z460⟩,⟨(R (R u24 Z1224 24) u56 56),Z5233,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2069,(R (R Z6339 u16 16) u80 80),Z2069,Z2069⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3463,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z607,Z4769,Z607,Z607⟩,⟨Z1441,(R Z5455 u96 96),Z1441,Z1441⟩,⟨(R u109 Z2315 109),Z6869,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z183,Z3764,Z183,Z183⟩,⟨Z941,Z4924,Z941,Z941⟩,⟨(R u106 (R u98 Z1749 98) 106),(R (R (R Z5659 u56 56) u96 96) u120 120),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u49 Z2531 49),Z7316,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4134,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1095,Z5093,Z1095,Z1095⟩,⟨Z1944,Z6066,Z1944,Z1944⟩,⟨Z2785,Z7513,Z2785,Z2785⟩⟩,⟨⟨(R u106 Z498 106),Z4463,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1322,(R Z5266 u96 96),Z1322,Z1322⟩,⟨(R u106 Z2172 106),Z6418,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3547,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z692 u16 16),Z4801,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1477 29),Z5516,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7009,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z984,Z4953,Z984,Z984⟩,⟨(R u103 Z1798 103),(R Z5720 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2586 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z354,Z4246,Z354,Z354⟩,⟨Z1146,(R Z5138 u96 96),Z1146,Z1146⟩,⟨(R u98 Z1968 98),Z6142,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2921 113),Z7618,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z528,(R (R (R Z4537 u56 56) u96 96) u120 120),Z528,Z528⟩,⟨Z1357,(R (R Z5323 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2210,(R Z6598 u64 64),Z2210,Z2210⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4833,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1503 29),Z5554,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7158,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z275,Z3879,Z275,Z275⟩,⟨(R u24 Z1002 24),Z4997,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1837,Z5802,Z1837,Z1837⟩,⟨(R u60 Z2648 60),(R (R Z7455 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4327 u96 96),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1196 u88 88),(R Z5197 u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2028 103) u111 111),Z6266,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u106 Z2991 106),Z7803,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z554,Z4614,Z554,Z554⟩,⟨Z1396,Z5354,Z1396,Z1396⟩,⟨(R Z2238 u111 111),(R (R Z6749 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3433,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z581,Z4741,Z581,Z581⟩,⟨(R u60 Z1422 60),Z5431,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2279 106),Z6811,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z165,Z3724,Z165,Z165⟩,⟨Z921,Z4896,Z921,Z921⟩,⟨(R u29 Z1565 29),Z5619,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z298,Z4071,Z298,Z298⟩,⟨(R Z1038 u88 88),Z5068,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1864,Z6007,Z1864,Z1864⟩,⟨(R Z2757 u56 56),(R (R Z7480 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z482 u42 42),Z4414,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1278,Z5242,Z1278,Z1278⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨(R Z614 u80 80),Z4774,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1460 u96 96),Z5464,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u109 Z2326 109),Z6875,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z187,Z3794,Z187,Z187⟩,⟨Z959,Z4931,Z959,Z959⟩,⟨(R u98 Z1754 98),(R (R Z5676 u56 56) u120 120),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2552 113),Z7351,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z334,(R (R Z4174 u56 56) u120 120),Z334,Z334⟩,⟨(R u24 Z1111 24),(R Z5104 u96 96),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1948,Z6082,Z1948,Z1948⟩,⟨(R (R Z2810 u39 39) u56 56),Z7537,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z502,Z4491,Z502,Z502⟩,⟨Z1330,Z5279,Z1330,Z1330⟩,⟨(R u106 (R u98 Z2176 98) 106),Z6438,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,(R Z3207 u125 125)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3566,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z714,(R (R Z4809 u56 56) u120 120),Z714,Z714⟩,⟨(R u93 Z1486 93),Z5526,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z251,Z3860,Z251,Z251⟩,⟨Z989,Z4966,Z989,Z989⟩,⟨(R u103 Z1809 103),(R (R (R Z5739 u56 56) u96 96) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z360,Z4262,Z360,Z360⟩,⟨(R u24 Z1151 24),(R (R (R Z5144 u56 56) u96 96) u120 120),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 Z2006 103),Z6162,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2939 113),Z7716,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z536,(R Z4546 u96 96),Z536,Z536⟩,⟨Z1363,Z5331,Z1363,Z1363⟩,⟨Z2214,Z6630,Z2214,Z2214⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z830,Z4839,Z830,Z830⟩,⟨(R u29 Z1507 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2478,(R (R Z7193 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z282,Z3983,Z282,Z282⟩,⟨(R u24 Z1006 24),(R Z5006 u96 96),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u98 Z1846 98),(R (R Z5812 u56 56) u120 120),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2677 u120 120),(R (R Z7461 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4351,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1200,Z5210,Z1200,Z1200⟩,⟨Z2043,(R (R Z6298 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u60 Z3009 60),Z7821,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z558,(R (R Z4678 u56 56) u120 120),Z558,Z558⟩,⟨Z1406,(R Z5368 u96 96),Z1406,Z1406⟩,⟨Z2247,Z6759,Z2247,Z2247⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z591 u16 16),Z4749,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1426 60),Z5438,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2293 u124 124),Z6851,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z173,Z3741,Z173,Z173⟩,⟨Z926,Z4907,Z926,Z926⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5639 u56 56) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2517 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z308,Z4087,Z308,Z308⟩,⟨(R u29 Z1044 29),Z5076,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),(R Z6026 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z486,(R Z4426 u96 96),Z486,Z486⟩,⟨(R u93 Z1292 93),Z5249,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6378,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4785,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1465 u96 96) u124 124),Z5479,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u45 Z2333 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z191,Z3811,Z191,Z191⟩,⟨Z968,Z4938,Z968,Z968⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5698 u56 56) u120 120),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z7398 u16 16) u80 80),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4202,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1131,(R (R Z5111 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1954,(R Z6098 u64 64),Z1954,Z1954⟩,⟨(R u127 Z2828 127),(R Z7551 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z506,(R (R Z4499 u56 56) u120 120),Z506,Z506⟩,⟨Z1345,(R (R Z5299 u56 56) u120 120),Z1345,Z1345⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6522,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z721 u80 80),Z4816,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5532 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z261,Z3866,Z261,Z261⟩,⟨(R u24 Z994 24),(R (R Z4975 u56 56) u120 120),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1823,(R (R (R Z5748 u56 56) u96 96) u120 120),Z1823,Z1823⟩,⟨(R u113 Z2605 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4306,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1158 24),Z5163,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2013 103),Z6198,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u60 Z2957 60),(R Z7781 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z543,(R (R Z4575 u56 56) u120 120),Z543,Z543⟩,⟨Z1382,Z5338,Z1382,Z1382⟩,⟨Z2224,Z6662,Z2224,Z2224⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4847,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5587 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7197 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z286,Z3999,Z286,Z286⟩,⟨Z1017,Z5015,Z1017,Z1017⟩,⟨Z1850,Z5954,Z1850,Z1850⟩,⟨Z2681,(R (R Z7466 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z420 1),Z4361,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 Z1206 24),(R (R Z5218 u56 56) u120 120),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z6315 u16 16) u80 80),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u127 Z3042 127),(R Z7831 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z562,(R (R Z4694 u56 56) u120 120),Z562,Z562⟩,⟨Z1410,Z5376,Z1410,Z1410⟩,⟨Z2251,(R (R Z6780 u16 16) u80 80),Z2251,Z2251⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z600,(R Z4757 u96 96),Z600,Z600⟩,⟨Z1430,Z5445,Z1430,Z1430⟩,⟨(R u45 Z2303 45),Z6858,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z177,Z3760,Z177,Z177⟩,⟨Z932,(R (R Z4917 u56 56) u120 120),Z932,Z932⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5653 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z7309,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4106 u56 56) u120 120),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1077 93),Z5088,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),(R (R Z6042 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2781 u120 120),Z7494,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u106 Z492 106),Z4450,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1307,(R Z5259 u96 96),Z1307,Z1307⟩,⟨(R u106 Z2165 106),Z6394,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4793,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1472 29),Z5501,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6941 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z218,Z3823,Z218,Z218⟩,⟨Z972,Z4942,Z972,Z972⟩,⟨(R Z1788 u39 39),(R Z5711 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4231,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1142 u88 88),(R Z5127 u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u98 Z1962 98),Z6114,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u103 Z2832 103),(R Z7587 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z519,(R Z4519 u96 96),Z519,Z519⟩,⟨Z1351,(R (R Z5308 u56 56) u120 120),Z1351,Z1351⟩,⟨Z2197,Z6578,Z2197,Z2197⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z746 u16 16),Z4824,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5538 u56 56) u96 96) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2457 u16 16),Z7086,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z265,Z3875,Z265,Z265⟩,⟨Z998,Z4986,Z998,Z998⟩,⟨Z1827,(R (R Z5775 u56 56) u120 120),Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z383,Z4315,Z383,Z383⟩,⟨Z1187,(R (R Z5188 u56 56) u120 120),Z1187,Z1187⟩,⟨(R u103 Z2022 103),Z6238,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2979,Z7788,Z2979,Z2979⟩⟩,⟨⟨Z547,Z4602,Z547,Z547⟩,⟨Z1389,Z5347,Z1389,Z1389⟩,⟨Z2231,Z6694,Z2231,Z2231⟩,Z3339⟩⟩,⟨⟨⟨Z150,Z3677,Z150,Z150⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4855 u56 56) u96 96) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5598 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2495 49),Z7259,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z290,(R (R Z4034 u56 56) u120 120),Z290,Z290⟩,⟨Z1024,Z5027,Z1024,Z1024⟩,⟨(R u98 Z1855 98),Z5974,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 Z2714 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4381,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1213 24),Z5226,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u103 Z2061 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u60 Z3054 60),(R Z7836 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z567,(R (R Z4715 u56 56) u120 120),Z567,Z567⟩,⟨Z1414,(R (R Z5404 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u60 Z2261 60),(R (R Z6786 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z575,Z4737,Z575,Z575⟩,⟨Z1419,Z5422,Z1419,Z1419⟩,⟨Z2273,Z6799,Z2273,Z2273⟩⟩,⟨⟨Z162,Z3718,Z162,Z162⟩,⟨Z906,Z4874,Z906,Z906⟩,⟨(R u29 Z1555 29),(R Z5606 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z7286 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z295,Z4059,Z295,Z295⟩,⟨Z1035,Z5058,Z1035,Z1035⟩,⟨(R u98 Z1860 98),Z5998,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2742,(R (R Z7477 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z465,(R (R Z4405 u56 56) u120 120),Z465,Z465⟩,⟨Z1254,(R Z5236 u96 96),Z1254,Z1254⟩,⟨Z2071,(R (R Z6342 u16 16) u80 80),Z2071,Z2071⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3467,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z611,Z4770,Z611,Z611⟩,⟨Z1442,(R Z5458 u96 96),Z1442,Z1442⟩,⟨(R u109 Z2317 109),Z6872,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z184,Z3765,Z184,Z184⟩,⟨Z953,Z4925,Z953,Z953⟩,⟨(R u98 Z1751 98),(R Z5661 u96 96),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2549 113),Z7344,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z331,(R Z4146 u96 96),Z331,Z331⟩,⟨(R u24 Z1096 24),Z5096,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1945 u34 34),Z6070,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2786 u120 120),Z7516,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z499,(R Z4469 u96 96),Z499,Z499⟩,⟨Z1323,Z5271,Z1323,Z1323⟩,⟨(R u106 (R u98 Z2173 98) 106),Z6422,(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,Z3202⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3550,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z693 u16 16),(R Z4802 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7017,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3855,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z985,(R Z4955 u96 96),Z985,Z985⟩,⟨Z1799,(R (R (R Z5721 u56 56) u96 96) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2587 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u24 Z356 24),Z4247,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1147 u88 88),(R Z5139 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u98 Z1969 98),Z6146,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2928 113),(R Z7622 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z530,(R (R (R Z4538 u56 56) u96 96) u120 120),Z530,Z530⟩,⟨Z1358,Z5325,Z1358,Z1358⟩,⟨Z2211,Z6602,Z2211,Z2211⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z4834 u56 56) u120 120),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1504 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2472,(R (R Z7173 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨Z1003,(R (R Z4998 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1838,(R (R Z5803 u56 56) u120 120),Z1838,Z1838⟩,⟨(R Z2651 u56 56),(R (R Z7456 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z402 u88 88),Z4330,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1197 u88 88),Z5198,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6270,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u106 Z2992 106),Z7808,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z555,Z4615,Z555,Z555⟩,⟨Z1401,Z5357,Z1401,Z1401⟩,⟨(R Z2240 u111 111),Z6755,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3434,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z585,Z4742,Z585,Z585⟩,⟨(R u60 Z1423 60),(R Z5432 u96 96),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2281 106),Z6813,(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z166,Z3733,Z166,Z166⟩,⟨Z922,(R (R Z4899 u56 56) u120 120),Z922,Z922⟩,⟨(R u29 Z1567 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z299,Z4075,Z299,Z299⟩,⟨(R Z1040 u88 88),(R (R Z5069 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1869,Z6014,Z1869,Z1869⟩,⟨Z2768,(R (R Z7481 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R Z483 u42 42),Z4415,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1281 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2096 45),Z6358,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z615,Z4775,Z615,Z615⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z5469 u56 56) u120 120),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z6877 u64 64),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z188,Z3797,Z188,Z188⟩,⟨Z960,Z4932,Z960,Z960⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5678,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u113 Z2553 113),(R Z7369 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4175 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1114,Z5106,Z1114,Z1114⟩,⟨(R Z1949 u34 34),Z6086,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),(R Z7538 u64 64),(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4495,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1335,(R (R Z5281 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u106 (R u98 Z2177 98) 106),Z6498,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,(R Z3208 u125 125)⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨(R Z718 u80 80),Z4811,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1487 93),Z5527,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2365 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z255,Z3861,Z255,Z255⟩,⟨(R u24 Z990 24),Z4967,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u103 Z1810 103),(R Z5741 u96 96),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2602 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u24 Z363 24),Z4263,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1154 24),(R Z5146 u96 96),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2007 103),Z6170,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2942 u125 125),Z7771,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z539,(R Z4547 u96 96),Z539,Z539⟩,⟨Z1368,Z5334,Z1368,Z1368⟩,⟨Z2217,Z6638,Z2217,Z2217⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4840,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),Z5575,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2482 u111 111),(R (R Z7194 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z283,Z3990,Z283,Z283⟩,⟨(R u24 Z1007 24),(R Z5007 u96 96),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u98 Z1847 98),(R (R Z5853 u56 56) u120 120),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2678 u124 124),(R (R Z7462 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z406,(R (R Z4353 u56 56) u120 120),Z406,Z406⟩,⟨(R u24 Z1202 24),(R Z5211 u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2045,(R (R Z6306 u16 16) u80 80),Z2045,Z2045⟩,⟨(R Z3025 u63 63),(R Z7822 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z559,(R (R Z4679 u56 56) u120 120),Z559,Z559⟩,⟨Z1407,(R (R (R Z5369 u56 56) u96 96) u120 120),Z1407,Z1407⟩,⟨(R u60 Z2248 60),(R Z6763 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z593,Z4751,Z593,Z593⟩,⟨Z1427,(R (R Z5439 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u45 Z2297 45),Z6854,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z174,Z3756,Z174,Z174⟩,⟨Z927,(R Z4910 u96 96),Z927,Z927⟩,⟨(R u93 Z1593 93),Z5641,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z314,Z4099,Z314,Z314⟩,⟨(R u29 Z1056 29),(R Z5077 u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1906 109),Z6030,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,(R (R Z7486 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z488,(R Z4427 u96 96),Z488,Z488⟩,⟨(R u93 Z1293 93),Z5253,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z6382,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4788 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z192,Z3813,Z192,Z192⟩,⟨Z969,Z4939,Z969,Z969⟩,⟨Z1765,Z5700,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4206,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1138,Z5113,Z1138,Z1138⟩,⟨(R u98 Z1956 98),Z6102,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u103 Z2829 103),Z7552,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z512,Z4506,Z512,Z512⟩,⟨Z1346,Z5301,Z1346,Z1346⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z6530 u64 64),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z722,Z4817,Z722,Z722⟩,⟨(R u93 Z1493 93),(R Z5533 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z262,Z3868,Z262,Z262⟩,⟨(R u24 Z995 24),Z4977,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1824,Z5755,Z1824,Z1824⟩,⟨(R u113 Z2612 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4307,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1160,(R (R Z5179 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u103 Z2015 103),Z6202,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u60 Z2959 60),Z7782,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z544,Z4582,Z544,Z544⟩,⟨Z1383,Z5340,Z1383,Z1383⟩,⟨Z2225,Z6666,Z2225,Z2225⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4849 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),Z5588,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z287,Z4003,Z287,Z287⟩,⟨Z1018,(R (R Z5017 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1852,Z5958,Z1852,Z1852⟩,⟨(R u49 Z2682 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4362,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1207 24),Z5222,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u103 Z2057 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u127 Z3043 127),(R Z7832 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z563,(R (R Z4695 u56 56) u120 120),Z563,Z563⟩,⟨Z1411,(R (R Z5378 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u60 Z2252 60),(R (R Z6782 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z601,Z4759,Z601,Z601⟩,⟨(R u60 Z1431 60),(R (R Z5450 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2306 45),Z6864,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z178,Z3761,Z178,Z178⟩,⟨Z933,Z4919,Z933,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5654 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z7311,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4107 u56 56) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1082 93),Z5089,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z6046,Z1924,Z1924⟩,⟨(R Z2782 u120 120),Z7495,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4454 u56 56) u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1311,(R Z5262 u96 96),Z1311,Z1311⟩,⟨(R u106 Z2166 106),(R Z6398 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4795 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3824,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z979,Z4947,Z979,Z979⟩,⟨Z1789,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4235,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1143 u88 88),Z5129,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u98 Z1963 98),Z6118,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7607,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z522,(R Z4529 u96 96),Z522,Z522⟩,⟨Z1354,Z5313,Z1354,Z1354⟩,⟨Z2198,Z6586,Z2198,Z2198⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z747 u16 16),(R Z4827 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,(R Z5540 u96 96),Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u64 64),Z7147,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z267,Z3876,Z267,Z267⟩,⟨Z999,(R (R Z4987 u56 56) u120 120),Z999,Z999⟩,⟨Z1828,Z5777,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,Z4318,Z386,Z386⟩,⟨Z1190,Z5193,Z1190,Z1190⟩,⟨(R (R u103 Z2024 103) u111 111),Z6242,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u106 Z2982 106),(R Z7790 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z548,Z4603,Z548,Z548⟩,⟨Z1392,(R (R Z5348 u56 56) u120 120),Z1392,Z1392⟩,⟨Z2235,(R (R Z6716 u16 16) u80 80),Z2235,Z2235⟩,Z3341⟩⟩,⟨⟨⟨Z152,Z3679,Z152,Z152⟩,⟨Z883,(R Z4857 u96 96),Z883,Z883⟩,⟨(R u93 Z1536 93),(R Z5599 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2497 49),Z7266,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z291,(R (R Z4035 u56 56) u120 120),Z291,Z291⟩,⟨Z1025,Z5042,Z1025,Z1025⟩,⟨(R u98 Z1856 98),Z5978,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2719 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4382,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1215 24),Z5229,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 Z2063 103),(R (R Z6327 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u60 Z3055 60),(R Z7841 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z568,Z4733,Z568,Z568⟩,⟨Z1415,(R (R Z5408 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u60 Z2262 60),(R (R Z6787 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z579,Z4738,Z579,Z579⟩,⟨(R u60 Z1420 60),(R (R Z5427 u56 56) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2275,Z6801,Z2275,Z2275⟩⟩,⟨⟨Z163,Z3719,Z163,Z163⟩,⟨Z907,(R (R Z4890 u56 56) u120 120),Z907,Z907⟩,⟨(R u29 Z1556 29),(R (R Z5613 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z296,Z4063,Z296,Z296⟩,⟨(R Z1036 u88 88),Z5059,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1861,Z6002,Z1861,Z1861⟩,⟨Z2754,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z471,(R (R Z4406 u56 56) u120 120),Z471,Z471⟩,⟨(R u29 Z1255 29),Z5238,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2074,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2074,Z2074⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z612 u80 80),Z4772,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1447,(R (R (R Z5460 u56 56) u96 96) u120 120),Z1447,Z1447⟩,⟨(R u109 Z2322 109),(R Z6873 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z185,Z3773,Z185,Z185⟩,⟨Z954,(R Z4926 u96 96),Z954,Z954⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5666,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u113 Z2550 113),Z7346,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z332,(R Z4147 u96 96),Z332,Z332⟩,⟨(R u24 Z1107 24),(R (R Z5098 u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1946 u34 34),Z6074,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2787,Z7532,Z2787,Z2787⟩⟩,⟨⟨(R u106 Z500 106),(R Z4471 u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1327,(R (R Z5273 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u106 Z2174 106),Z6426,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R Z3205 u125 125)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3555,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z694 u16 16),Z4803,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5521 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z7021 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z244,Z3858,Z244,Z244⟩,⟨Z986,(R (R Z4962 u56 56) u120 120),Z986,Z986⟩,⟨Z1800,(R Z5723 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2588 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z357,Z4254,Z357,Z357⟩,⟨Z1148,(R Z5142 u96 96),Z1148,Z1148⟩,⟨Z1974,Z6154,Z1974,Z1974⟩,⟨(R u113 Z2933 113),Z7698,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,(R (R (R Z4539 u56 56) u96 96) u120 120),Z531,Z531⟩,⟨Z1359,(R Z5329 u96 96),Z1359,Z1359⟩,⟨Z2212,Z6606,Z2212,Z2212⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4836,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1505 29),Z5557,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2473,(R (R Z7188 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z277,Z3923,Z277,Z277⟩,⟨Z1004,(R Z5002 u96 96),Z1004,Z1004⟩,⟨(R Z1844 u34 34),Z5805,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7459 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4334,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1198 u88 88),(R (R Z5204 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2030,Z6278,Z2030,Z2030⟩,⟨(R Z2994 u124 124),Z7809,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z556,Z4675,Z556,Z556⟩,⟨Z1402,(R (R Z5359 u56 56) u120 120),Z1402,Z1402⟩,⟨(R Z2241 u111 111),Z6756,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3437,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z588 u16 16),Z4745,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1424,Z5434,Z1424,Z1424⟩,⟨(R u106 Z2283 106),(R Z6817 u64 64),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z167,Z3735,Z167,Z167⟩,⟨Z923,Z4904,Z923,Z923⟩,⟨(R u93 Z1590 93),Z5623,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,(R Z4079 u96 96),Z300,Z300⟩,⟨(R Z1041 u88 88),Z5071,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1871,Z6018,Z1871,Z1871⟩,⟨Z2769,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R Z484 u42 42),Z4422,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u93 Z1286 93),(R Z5247 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6366,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z616 u80 80),(R (R Z4780 u56 56) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1462 u96 96) u124 124),Z5471,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u45 Z2331 45),(R Z6882 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z189,Z3799,Z189,Z189⟩,⟨Z962,(R (R Z4933 u56 56) u120 120),Z962,Z962⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5693,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7372,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4195,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1120,Z5109,Z1120,Z1120⟩,⟨(R Z1950 u34 34),Z6090,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),Z7546,(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4497 u56 56) u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1336,Z5283,Z1336,Z1336⟩,⟨(R u106 Z2178 106),Z6510,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z719 u80 80),Z4814,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z256,Z3863,Z256,Z256⟩,⟨Z992,(R Z4968 u96 96),Z992,Z992⟩,⟨(R Z1815 u97 97),(R (R (R Z5743 u56 56) u96 96) u120 120),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2603 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4267,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1155 24),(R (R Z5153 u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2009 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2946,Z7777,Z2946,Z2946⟩⟩,⟨⟨Z541,Z4567,Z541,Z541⟩,⟨Z1380,Z5335,Z1380,Z1380⟩,⟨Z2218,(R Z6650 u64 64),Z2218,Z2218⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4844,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7195 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z284,Z3991,Z284,Z284⟩,⟨(R u24 Z1008 24),(R (R (R Z5008 u56 56) u96 96) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u98 Z1848 98),(R (R Z5858 u56 56) u120 120),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7463 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4354 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1203 24),Z5213,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2048,(R (R Z6307 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u127 Z3037 127),Z7823,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z560,Z4687,Z560,Z560⟩,⟨Z1408,(R Z5371 u96 96),Z1408,Z1408⟩,⟨Z2249,(R (R Z6764 u16 16) u80 80),Z2249,Z2249⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z594,Z4753,Z594,Z594⟩,⟨(R u60 Z1428 60),Z5441,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2298 45),(R Z6855 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z175,Z3758,Z175,Z175⟩,⟨Z930,Z4912,Z930,Z930⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5643 u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z317,Z4103,Z317,Z317⟩,⟨(R u93 Z1070 93),Z5079,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6034,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2779,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u106 Z489 106),Z4446,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u93 Z1299 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),Z6386,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4789,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1469 29),Z5497,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2338 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z193,Z3818,Z193,Z193⟩,⟨Z970,Z4940,Z970,Z970⟩,⟨(R Z1786 u39 39),(R (R Z5703 u56 56) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z7402 u16 16) u80 80),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z343,(R Z4211 u96 96),Z343,Z343⟩,⟨Z1139,(R Z5116 u96 96),Z1139,Z1139⟩,⟨(R u98 Z1957 98),Z6106,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z7556 u64 64),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z513,Z4507,Z513,Z513⟩,⟨Z1347,(R (R Z5303 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u106 Z2185 106),Z6570,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z724,Z4820,Z724,Z724⟩,⟨(R u93 Z1494 93),(R Z5536 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2446,Z7082,Z2446,Z2446⟩⟩,⟨⟨Z263,Z3873,Z263,Z263⟩,⟨(R u24 Z996 24),Z4979,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1825,(R (R Z5757 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4313,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1167,Z5181,Z1167,Z1167⟩,⟨(R u103 Z2016 103),Z6210,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2971 u42 42),Z7785,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z545,Z4583,Z545,Z545⟩,⟨Z1384,(R Z5341 u96 96),Z1384,Z1384⟩,⟨Z2229,(R Z6670 u64 64),Z2229,Z2229⟩,Z3333⟩⟩,⟨⟨⟨Z139,Z3672,Z139,Z139⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4850 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),Z5593,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z288,Z4027,Z288,Z288⟩,⟨Z1019,Z5019,Z1019,Z1019⟩,⟨Z1853,Z5962,Z1853,Z1853⟩,⟨(R u113 Z2708 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4363,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1209 24),Z5223,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2058 103),(R (R Z6322 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u127 Z3044 127),Z7833,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z564,Z4703,Z564,Z564⟩,⟨Z1412,Z5384,Z1412,Z1412⟩,⟨(R u60 Z2259 60),(R (R Z6784 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z605,(R (R Z4764 u56 56) u120 120),Z605,Z605⟩,⟨(R u60 Z1432 60),Z5452,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2312 45),Z6867,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z179,Z3762,Z179,Z179⟩,⟨Z934,Z4922,Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5657 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z7313,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z328,Z4114,Z328,Z328⟩,⟨(R u93 Z1083 93),Z5090,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1934,Z6050,Z1934,Z1934⟩,⟨(R Z2783 u120 120),Z7496,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z496,(R (R Z4455 u56 56) u120 120),Z496,Z496⟩,⟨Z1315,(R Z5263 u96 96),Z1315,Z1315⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6406,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,Z3183⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3545,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4799,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1475 29),(R Z5510 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2358 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z980,(R (R Z4948 u56 56) u120 120),Z980,Z980⟩,⟨(R u103 Z1796 103),(R Z5715 u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2578 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z347,(R (R Z4238 u56 56) u120 120),Z347,Z347⟩,⟨(R Z1144 u88 88),(R (R Z5134 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1966,Z6134,Z1966,Z1966⟩,⟨Z2893,Z7613,Z2893,Z2893⟩⟩,⟨⟨Z524,(R Z4531 u96 96),Z524,Z524⟩,⟨Z1355,Z5315,Z1355,Z1355⟩,⟨Z2199,Z6590,Z2199,Z2199⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z748 u16 16),Z4828,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5547 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7153,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z268,Z3877,Z268,Z268⟩,⟨(R u24 Z1000 24),(R Z4991 u96 96),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1835,(R (R Z5779 u56 56) u120 120),Z1835,Z1835⟩,⟨(R u113 Z2617 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z392,Z4319,Z392,Z392⟩,⟨Z1193,Z5194,Z1193,Z1193⟩,⟨(R (R u103 Z2025 103) u111 111),Z6258,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u106 Z2989 106),(R Z7796 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z550,(R (R Z4606 u56 56) u120 120),Z550,Z550⟩,⟨Z1394,(R Z5352 u96 96),Z1394,Z1394⟩,⟨(R Z2236 u111 111),(R (R Z6733 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3351⟩⟩,⟨⟨⟨Z158,Z3689,Z158,Z158⟩,⟨Z894,Z4862,Z894,Z894⟩,⟨(R Z1552 u96 96),(R Z5602 u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u49 Z2502 49),Z7267,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z292,Z4042,Z292,Z292⟩,⟨Z1029,(R (R Z5043 u56 56) u120 120),Z1029,Z1029⟩,⟨(R u98 Z1857 98),Z5986,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2720 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z4385,Z455,Z455⟩,⟨(R u24 Z1218 24),Z5230,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u103 Z2065 103),(R (R Z6330 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u60 Z3056 60),(R Z7842 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z569,Z4734,Z569,Z569⟩,⟨Z1416,(R (R Z5413 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u106 Z2269 106),(R (R Z6788 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3432,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z580,(R Z4740 u96 96),Z580,Z580⟩,⟨Z1421,Z5429,Z1421,Z1421⟩,⟨Z2277,(R Z6805 u64 64),Z2277,Z2277⟩⟩,⟨⟨Z164,Z3722,Z164,Z164⟩,⟨Z920,(R (R Z4894 u56 56) u120 120),Z920,Z920⟩,⟨(R u29 Z1564 29),Z5615,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z297,Z4070,Z297,Z297⟩,⟨(R Z1037 u88 88),(R Z5062 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1863,Z6006,Z1863,Z1863⟩,⟨(R Z2756 u56 56),(R (R Z7479 u16 16) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z476,(R (R Z4407 u56 56) u120 120),Z476,Z476⟩,⟨(R u29 Z1266 29),Z5241,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2082 u120 120),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3489,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z613 u80 80),(R Z4773 u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1453,(R Z5462 u96 96),Z1453,Z1453⟩,⟨(R u109 Z2324 109),Z6874,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z186,Z3793,Z186,Z186⟩,⟨Z957,Z4927,Z957,Z957⟩,⟨(R u106 (R u98 Z1753 98) 106),(R (R Z5668 u56 56) u120 120),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7350,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4171,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1108 24),Z5100,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1947 u34 34),Z6078,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),Z7533,(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4479,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1329,Z5275,Z1329,Z1329⟩,⟨(R u106 Z2175 106),Z6434,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R Z3206 u125 125)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3564,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z695 u16 16),Z4804,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1485 93),Z5523,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨Z988,Z4964,Z988,Z988⟩,⟨(R u103 Z1808 103),(R Z5738 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2589 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u24 Z359 24),Z4258,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1149 24),(R Z5143 u96 96),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2004 103),Z6158,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2934 113),Z7703,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z533,(R Z4545 u96 96),Z533,Z533⟩,⟨Z1360,Z5330,Z1360,Z1360⟩,⟨Z2213,Z6614,Z2213,Z2213⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z776 u111 111),(R Z4838 u96 96),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u29 Z1506 29),Z5572,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2475,(R (R Z7191 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z281,Z3975,Z281,Z281⟩,⟨Z1005,(R Z5003 u96 96),Z1005,Z1005⟩,⟨(R u98 Z1845 98),(R (R Z5807 u56 56) u120 120),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4347,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1199 u88 88),Z5208,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,(R (R Z6294 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2999,Z7818,Z2999,Z2999⟩⟩,⟨⟨Z557,(R (R Z4677 u56 56) u120 120),Z557,Z557⟩,⟨Z1404,(R Z5364 u96 96),Z1404,Z1404⟩,⟨Z2242,Z6758,Z2242,Z2242⟩,Z3370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3439,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z590 u16 16),(R (R Z4747 u56 56) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1425,Z5437,Z1425,Z1425⟩,⟨Z2286,(R Z6838 u64 64),Z2286,Z2286⟩⟩,⟨⟨Z172,Z3739,Z172,Z172⟩,⟨Z924,Z4906,Z924,Z924⟩,⟨(R u93 Z1591 93),Z5638,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z303,Z4083,Z303,Z303⟩,⟨Z1042,Z5073,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6019,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2770,(R (R Z7484 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R Z485 u42 42),Z4423,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u93 Z1287 93),Z5248,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6374,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z617 u80 80),Z4784,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z5477 u56 56) u120 120),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z190,Z3800,Z190,Z190⟩,⟨Z967,Z4935,Z967,Z967⟩,⟨(R u98 Z1757 98),(R (R Z5694 u56 56) u120 120),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2555 113),(R Z7382 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,Z4199,Z340,Z340⟩,⟨Z1128,Z5110,Z1128,Z1128⟩,⟨(R u98 Z1951 98),Z6094,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7547,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4498 u56 56) u120 120),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1343,Z5298,Z1343,Z1343⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6518,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z720 u80 80),(R Z4815 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1490 93),Z5530,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z260,Z3864,Z260,Z260⟩,⟨Z993,Z4970,Z993,Z993⟩,⟨Z1818,(R Z5745 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z366,(R (R Z4298 u56 56) u120 120),Z366,Z366⟩,⟨(R u24 Z1157 24),(R (R Z5161 u56 56) u120 120),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u103 Z2010 103),Z6178,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u60 Z2947 60),Z7780,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z542,Z4571,Z542,Z542⟩,⟨Z1381,(R (R Z5336 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2223,Z6658,Z2223,Z2223⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4845 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1510 29),(R (R Z5582 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7196 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z285,Z3994,Z285,Z285⟩,⟨Z1009,(R Z5010 u96 96),Z1009,Z1009⟩,⟨Z1849,(R (R Z5864 u56 56) u120 120),Z1849,Z1849⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7465 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4355 u56 56) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1204 24),Z5216,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6314 u16 16) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u127 Z3038 127),(R Z7829 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z561,(R (R Z4693 u56 56) u120 120),Z561,Z561⟩,⟨Z1409,Z5373,Z1409,Z1409⟩,⟨(R u60 Z2250 60),(R (R Z6779 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z599,Z4755,Z599,Z599⟩,⟨(R u60 Z1429 60),(R Z5443 u96 96),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2299 45),Z6856,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z176,Z3759,Z176,Z176⟩,⟨Z931,Z4915,Z931,Z931⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5648 u56 56) u120 120),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2522,Z7307,Z2522,Z2522⟩⟩,⟨⟨Z321,(R (R Z4105 u56 56) u120 120),Z321,Z321⟩,⟨(R u93 Z1076 93),(R (R Z5084 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6038,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2780,Z7492,Z2780,Z2780⟩⟩,⟨⟨Z491,Z4447,Z491,Z491⟩,⟨Z1304,(R Z5258 u96 96),Z1304,Z1304⟩,⟨(R u106 (R u98 Z2164 98) 106),Z6390,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4790,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1471 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2339 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3821,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z971,(R Z4941 u96 96),Z971,Z971⟩,⟨(R Z1787 u39 39),(R Z5708 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2575,(R (R Z7403 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u103 Z344 103),Z4219,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1140,(R (R Z5123 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u98 Z1961 98),(R (R Z6110 u16 16) u80 80),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u127 Z2831 127),Z7582,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z518,(R Z4517 u96 96),Z518,Z518⟩,⟨Z1348,Z5305,Z1348,Z1348⟩,⟨Z2189,Z6574,Z2189,Z2189⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z745 u16 16),(R (R Z4822 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5537 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2456 u64 64),Z7084,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z264,Z3874,Z264,Z264⟩,⟨Z997,(R Z4980 u96 96),Z997,Z997⟩,⟨Z1826,Z5759,Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z380,Z4314,Z380,Z380⟩,⟨Z1186,(R (R Z5183 u56 56) u120 120),Z1186,Z1186⟩,⟨(R u103 Z2019 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u106 Z2978 106),(R Z7786 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z546,Z4599,Z546,Z546⟩,⟨Z1385,Z5343,Z1385,Z1385⟩,⟨Z2230,Z6690,Z2230,Z2230⟩,Z3337⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4854 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2493 49),Z7257,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z289,Z4031,Z289,Z289⟩,⟨Z1023,(R (R Z5025 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1854,(R (R Z5970 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u113 Z2713 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4379 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1212 24),(R Z5224 u96 96),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 Z2060 103),(R (R Z6323 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z3049 u124 124),Z7834,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z565,(R (R Z4714 u56 56) u120 120),Z565,Z565⟩,⟨Z1413,(R (R Z5386 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2260,(R (R Z6785 u16 16) u80 80),Z2260,Z2260⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z606,Z4768,Z606,Z606⟩,⟨(R u60 Z1433 60),(R Z5454 u96 96),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2314 109),(R Z6868 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z181,Z3763,Z181,Z181⟩,⟨Z936,Z4923,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5658 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z7314,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z329,Z4115,Z329,Z329⟩,⟨Z1091,(R Z5091 u96 96),Z1091,Z1091⟩,⟨Z1940,Z6058,Z1940,Z1940⟩,⟨(R Z2784 u120 120),(R Z7500 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z497,Z4462,Z497,Z497⟩,⟨Z1321,(R (R (R Z5264 u56 56) u96 96) u120 120),Z1321,Z1321⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6414,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z671,Z4800,Z671,Z671⟩,⟨(R u29 Z1476 29),Z5512,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2359 109),Z6951,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z983,Z4952,Z983,Z983⟩,⟨(R u103 Z1797 103),(R Z5719 u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2579 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z353,(R (R Z4239 u56 56) u120 120),Z353,Z353⟩,⟨(R Z1145 u88 88),Z5136,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u98 Z1967 98),Z6138,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u49 Z2902 49),(R Z7617 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z525,(R Z4535 u96 96),Z525,Z525⟩,⟨Z1356,(R Z5316 u96 96),Z1356,Z1356⟩,⟨Z2209,Z6594,Z2209,Z2209⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z771 u80 80),Z4829,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),Z5553,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7157 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z270,Z3878,Z270,Z270⟩,⟨(R u24 Z1001 24),Z4996,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1836,(R (R Z5784 u56 56) u120 120),Z1836,Z1836⟩,⟨Z2628,(R (R Z7454 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4325 u96 96),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1195 u88 88),Z5196,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2027 103) u111 111),Z6262,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2990,Z7798,Z2990,Z2990⟩⟩,⟨⟨Z551,(R (R Z4607 u56 56) u120 120),Z551,Z551⟩,⟨Z1395,Z5353,Z1395,Z1395⟩,⟨(R Z2237 u111 111),Z6743,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3352⟩⟩,⟨⟨⟨Z159,Z3691,Z159,Z159⟩,⟨Z904,(R (R Z4864 u56 56) u120 120),Z904,Z904⟩,⟨Z1553,(R Z5603 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z7278,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z293,Z4043,Z293,Z293⟩,⟨Z1030,(R (R Z5047 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u98 Z1858 98),Z5994,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R Z2731 u125 125),(R (R Z7474 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z459,Z4387,Z459,Z459⟩,⟨(R (R u24 Z1223 24) u56 56),(R (R Z5231 u56 56) u120 120),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2067,(R (R Z6334 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u60 Z3060 60),(R Z7852 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z573,Z4735,Z573,Z573⟩,⟨(R u60 Z1417 60),Z5418,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2270 106),(R (R Z6791 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33171 ok33171)
