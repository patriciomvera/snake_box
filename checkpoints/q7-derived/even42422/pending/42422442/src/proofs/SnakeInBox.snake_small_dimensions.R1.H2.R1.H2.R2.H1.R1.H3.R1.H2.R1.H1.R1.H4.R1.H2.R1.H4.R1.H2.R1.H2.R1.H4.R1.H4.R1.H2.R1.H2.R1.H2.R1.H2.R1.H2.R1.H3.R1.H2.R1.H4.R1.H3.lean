import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s24163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952335257616) (lf 57349) (lf 57349)) (node (lf 319497) (lf 1135017067461705752) (lf 319497) (lf 319497)) (node (lf 1630403) (lf 6789149491433807593480) (lf 1630403) (lf 1630403)) (lf 139104127590605)) (node (node (lf 110511187370119) (lf 1008901980485607470) (lf 110511187370119) (lf 110511187370119)) (node (lf 8781442908838841073806) (lf 1008916279774150708) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 936861435992506508) (lf 6789140490831622602772) (lf 936861435992506508) (lf 936861435992506508)) (lf 1144050111280365750)) (node (node (lf 79724190736521) (lf 1008923977362178134) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 1130481580922486792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134154513055892) (lf 9076689887159191650340) (lf 134154513055892) (lf 134154513055892)) (lf 3293443)) (node (node (lf 1677893641) (lf 963880281084444688) (lf 1677893641) (lf 1677893641)) (node (lf 1564861) (lf 1130511270421233712) (lf 1564861) (lf 1564861)) (lf 17114587351) (lf 3424599))) (node (node (node (lf 1335443) (lf 864774695634100248) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 8264925065921484406828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1468220762288046086) (lf 6051171644292049518604) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 17114734831)) (node (node (lf 11476787339) (lf 1144021519816441908) (lf 11476787339) (lf 11476787339)) (node (lf 97318524526737) (lf 8265105215404137693238) (lf 97318524526737) (lf 97318524526737)) (node (lf 1071971074081079438) (lf 1153011674626949142) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 2089211)) (node (node (lf 5570453523) (lf 138554572824700) (lf 5570453523) (lf 5570453523)) (node (lf 135802505339063) (lf 1130484879725854732) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571270) (lf 7674638259462424887334) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309863)) (node (node (lf 972878684850651272) (lf 1144046256412147728) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8389107765) (lf 1130538758749208632) (lf 8389107765) (lf 8389107765)) (lf 1990885) (lf 3228003))) (node (node (node (lf 11074117765) (lf 131954482806808) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 131954818514988) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502109321) (lf 8707800028486463782924) (lf 119310502109321) (lf 119310502109321)) (lf 132507057660081)) (node (node (lf 11611021453) (lf 963875884313002048) (lf 11611021453) (lf 11611021453)) (node (lf 3557187603) (lf 8265105220901695832128) (lf 3557187603) (lf 3557187603)) (node (lf 15101206729) (lf 7674593222366639472676) (lf 15101206729) (lf 15101206729)) (lf 2089087)) (node (node (lf 1253525) (lf 9371630615761105649680) (lf 1253525) (lf 1253525)) (node (lf 31339772813337) (lf 1130511268139532302) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441666201) (lf 8707800048277673082928) (lf 119311441666201) (lf 119311441666201)) (lf 3506487)) (node (node (lf 319523) (lf 900815593186639896) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 140754334302278) (lf 8523358271) (lf 8523358271)) (lf 16443547845) (lf 3375485))) (node (node (node (lf 9597689991) (lf 918841537910636588) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 1080969475362652206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162635) (lf 1153011674090078222) (lf 59928820162635) (lf 59928820162635)) (lf 16980549861)) (node (node (lf 11745239183) (lf 16107765955) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 138554572865660) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12470512451469747699730) (lf 7305739405685070168100) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 141304358904001)) (node (node (lf 118207768879239) (lf 8264952072126085890064) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 1130512369127571492) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 1153040265150922822) (lf 2056395) (lf 2056395)) (lf 3293509)) (node (node (lf 100617059360903) (lf 7527091320773662916632) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115691389105) (lf 1130538762373087342) (lf 106115691389105) (lf 106115691389105)) (lf 9224444023324234301610) (lf 878285499884830736)))) (node (node (node (node (lf 1106053) (lf 1144003925214478352) (lf 1106053) (lf 1106053)) (node (lf 303113) (lf 1080976070956122136) (lf 303113) (lf 303113)) (node (lf 178125984538690) (lf 9002758780282980319240) (lf 178125984538690) (lf 178125984538690)) (lf 9298240007368015970476)) (node (node (lf 110511187435657) (lf 864790095440904244) (lf 110511187435657) (lf 110511187435657)) (node (lf 1450033) (lf 1080976072835170356) (lf 1450033) (lf 1450033)) (node (lf 16040730827) (lf 9076861015148939018260) (lf 16040730827) (lf 16040730827)) (lf 974965)) (node (node (lf 114908697059465) (lf 1144031961552699459) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508503) (lf 1130500272620437512) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 8781587017975575740452) (lf 48934106488855) (lf 48934106488855)) (lf 3178761)) (node (node (lf 101715094462613) (lf 1144024266179592208) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 1130533260654116912) (lf 1564851) (lf 1564851)) (lf 12986944728738600517712) (lf 3277145))) (node (node (node (lf 872488965) (lf 109961363873816) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 8264952087519248678956) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023060679) (lf 6493992581253686394892) (lf 127008023060679) (lf 127008023060679)) (lf 17114718439)) (node (node (lf 42334217707533) (lf 963877534855512118) (lf 42334217707533) (lf 42334217707533)) (node (lf 132503030849681) (lf 9371954895824997842998) (lf 132503030849681) (lf 132503030849681)) (node (lf 1712209) (lf 9076590800270807924758) (lf 1712209) (lf 1712209)) (lf 14020088513050675347516)) (node (node (lf 945853788350218387) (lf 1144052856904466556) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135801968418983) (lf 1130511268005314572) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 7231952430489609371686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3391789)) (node (node (lf 1540244) (lf 6715389545532692463640) (lf 1540244) (lf 1540244)) (node (lf 1581245) (lf 1130522266879852612) (lf 1581245) (lf 1581245)) (lf 1990887) (lf 3244397))) (node (node (node (lf 13221798021) (lf 1144003925751349272) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 1080976072298299436) (lf 103915460010125) (lf 103915460010125)) (node (lf 936859236700815496) (lf 6493929531958414721038) (lf 936859236700815496) (lf 936859236700815496)) (lf 1153054011731607728)) (node (node (lf 13758472325) (lf 1008911876090257472) (lf 13758472325) (lf 13758472325)) (node (lf 12282405043) (lf 9371954901322555981888) (lf 12282405043) (lf 12282405043)) (node (lf 15101206673) (lf 9076545771971115532324) (lf 15101206673) (lf 15101206673)) (lf 115457101795695841518534718)) (node (node (lf 1220741) (lf 7895981161854204739600) (lf 1220741) (lf 1220741)) (node (lf 3825655833) (lf 140754333843470) (lf 3825655833) (lf 3825655833)) (node (lf 123709622395033) (lf 1153056756349190192) (lf 123709622395033) (lf 123709622395033)) (lf 3440955)) (node (node (lf 1400995) (lf 1080959578281459736) (lf 1400995) (lf 1400995)) (node (lf 516143) (lf 1130537660848177232) (lf 516143) (lf 516143)) (lf 16577847527) (lf 3473789))) (node (node (node (lf 10134610055) (lf 1008913530458210348) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221931) (lf 1080976072432517166) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535388872717) (lf 8707655914397899292686) (lf 44535388872717) (lf 44535388872717)) (lf 8523800691)) (node (node (lf 1187857) (lf 139651400097918) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 1080987069562224716) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564352197) (lf 8781478931584518651940) (lf 14564352197) (lf 14564352197)) (lf 141304224555201)) (node (node (lf 819738705199775878) (lf 900819990696345616) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 864792845495992472) (lf 1130500274633703462) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369933) (lf 9003074071839315427408) (lf 8389369933) (lf 8389369933)) (lf 3260743)) (node (node (lf 1035923583015338118) (lf 9371765728147973521432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 141300197728433) (lf 1152998479547695112) (lf 141300197728433) (lf 141300197728433)) (lf 1639378441399517260) (lf 819744752043212816)))) (node (node (node (node (lf 1597573) (lf 878296495538143256) (lf 1597573) (lf 1597573)) (node (lf 466953) (lf 1080981568514342936) (lf 466953) (lf 466953)) (node (lf 13490495621) (lf 9002803816279254106120) (lf 13490495621) (lf 13490495621)) (lf 69826438324271)) (node (node (lf 900803497552822404) (lf 963877534721294388) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362477615) (lf 9371954894725486215220) (lf 4362477615) (lf 4362477615)) (node (lf 16040681671) (lf 6789140491931134230550) (lf 16040681671) (lf 16040681671)) (lf 958553)) (node (node (lf 114910844559501) (lf 131956429316192) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855638) (lf 1130517864806744072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 9076770951952484466724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162383)) (node (node (lf 101715094446217) (lf 8265105194513416765456) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056371) (lf 140754334122032) (lf 2056371) (lf 2056371)) (lf 1153045214564909264) (lf 3490139))) (node (node (node (lf 4630618117) (lf 918841536568459288) (lf 4630618117) (lf 4630618117)) (node (lf 90673421184014633310388236) (lf 1080963977670213676) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8486466154191170060422) (lf 7674584201973245181964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 141303419363565)) (node (node (lf 9731940491) (lf 131953610481718) (lf 9731940491) (lf 9731940491)) (node (lf 132504104607889) (lf 963880284305670208) (lf 132504104607889) (lf 132504104607889)) (node (lf 184723389906960) (lf 9076770944255903072278) (lf 184723389906960) (lf 184723389906960)) (lf 141304224719085)) (node (node (lf 10268876947) (lf 6715299469142098378768) (lf 10268876947) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 1130533258238197772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 8707800042780114944038) (lf 5973401625) (lf 5973401625)) (lf 3457327)) (node (node (lf 1288081174635397134) (lf 7895981166252251250712) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 16980091061) (lf 1130538759554515012) (lf 16980091061) (lf 16980091061)) (lf 1925315) (lf 3482023))) (node (node (node (lf 2617319431) (lf 810742501865848876) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486540) (lf 9298167914032467279916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5167996939) (lf 6789140487533087719438) (lf 5167996939) (lf 5167996939)) (lf 16443662515)) (node (node (lf 3154255887) (lf 1135012667535679552) (lf 3154255887) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 131955087179852) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724066449) (lf 7305703376888051138596) (lf 114912724066449) (lf 114912724066449)) (lf 9445881521099734106302)) (node (node (lf 5838675991) (lf 6641611572038928285712) (lf 5838675991) (lf 5838675991)) (node (lf 4362543157) (lf 1130533258775068692) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 1153051259327840312) (lf 761931) (lf 761931)) (lf 3408193)) (node (node (lf 810742502000967812) (lf 900818891721572376) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575599) (lf 1130534362850115672) (lf 12953575599) (lf 12953575599)) (lf 16577781927) (lf 3383707))) (node (node (node (lf 13355901063) (lf 1144008874291871788) (lf 13355901063) (lf 13355901063)) (node (lf 105015240155279) (lf 8264961099116549947444) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947084) (lf 9076626824669780443150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986667575)) (node (node (lf 1140973577) (lf 1008918479804039244) (lf 1140973577) (lf 1140973577)) (node (lf 134702859493557) (lf 1080987070233313366) (lf 134702859493557) (lf 134702859493557)) (node (lf 14161584277) (lf 7305793448880598712356) (lf 14161584277) (lf 14161584277)) (lf 1157564759124213952)) (node (node (lf 963870386017198214) (lf 900825488254566416) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105565532897432) (lf 1130517866820010022) (lf 105565532897432) (lf 105565532897432)) (node (lf 794719) (lf 1153056758496673872) (lf 794719) (lf 794719)) (lf 3457357)) (node (node (lf 3825524773) (lf 8265006119719660945432) (lf 3825524773) (lf 3825524773)) (node (lf 1153027620231151792) (lf 6125057697579801018376) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 132507057873069) (lf 109964250185744)))) (node (node (node (node (lf 1597575) (lf 810731500307120152) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 9371954879332323426328) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 1153022668803866632) (lf 1630279) (lf 1630279)) (lf 132507192090799)) (node (node (lf 2885804043) (lf 1008913530995081268) (lf 2885804043) (lf 2885804043)) (node (lf 3288702993) (lf 1080969475899523126) (lf 3288702993) (lf 3288702993)) (node (lf 16040648847) (lf 7969732112650693017622) (lf 16040648847) (lf 16040648847)) (lf 1693418338862694456)) (node (node (lf 936845489248256136) (lf 1144037461594194016) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101717107957911) (lf 1130537656016338952) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 1153052357497307172) (lf 135804250415303) (lf 135804250415303)) (lf 3162391)) (node (node (lf 828746454143238280) (lf 1080987065535692816) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 1130522266074546232) (lf 4362575925) (lf 4362575925)) (lf 140752589619408) (lf 3490145))) (node (node (node (lf 10000343173) (lf 1008889885857701912) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 9298023798844391161900) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 7674593209172499939340) (lf 114912455614601) (lf 114912455614601)) (lf 141303419363505)) (node (node (lf 13758472331) (lf 109964250579008) (lf 13758472331) (lf 13758472331)) (node (lf 1080969475564880016) (lf 1144024269400817728) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14027432137) (lf 6494001601647080685604) (lf 14027432137) (lf 14027432137)) (lf 9445872513900345131196)) (node (node (lf 1220755) (lf 7895891089861657165840) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651826838) (lf 1130493675953225742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 9076897053841562697766) (lf 14564384969) (lf 14564384969)) (lf 3424565)) (node (node (lf 532497) (lf 9371720692151699734552) (lf 532497) (lf 532497)) (node (lf 1564735) (lf 1130533262130511942) (lf 1564735) (lf 1564735)) (lf 8929278100447367282850) (lf 3424633))) (node (node (node (lf 4764852231) (lf 864785697394393132) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060943) (lf 8264952088618760306734) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925323) (lf 7969732108252646506510) (lf 1925323) (lf 1925323)) (lf 8389566579)) (node (node (lf 96216999387275) (lf 112163609403468) (lf 96216999387275) (lf 96216999387275)) (node (lf 29140480991253) (lf 1135024767264325718) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353737) (lf 9002803831672416895012) (lf 132506252353737) (lf 132506252353737)) (lf 141304359002353)) (node (node (lf 84023517546404981246148614) (lf 7084360451406527102992) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543129) (lf 140754333909014) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 8707800059272789360708) (lf 1827019) (lf 1827019)) (lf 3178821)) (node (node (lf 8412526040113556504708) (lf 9297969744653746339864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 1130537662727225452) (lf 17114325167) (lf 17114325167)) (lf 16040960235) (lf 3506559))) (node (node (node (lf 1677860873) (lf 864786796906020910) (lf 1677860873) (lf 1677860873)) (node (lf 131404458746023) (lf 1080969475765305396) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323589) (lf 9076861011850404134926) (lf 130306155323589) (lf 130306155323589)) (lf 140204310323415)) (node (node (lf 5435957261) (lf 1135019269370642508) (lf 5435957261) (lf 5435957261)) (node (lf 134702322458773) (lf 1135039062526099552) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443285653) (lf 9076680879959936892964) (lf 16443285653) (lf 16443285653)) (lf 3162371)) (node (node (lf 31337759301653) (lf 1080969473349386256) (lf 31337759301653) (lf 31337759301653)) (node (lf 516147) (lf 1130537658029604902) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 9076897092324469669996) (lf 15101321431) (lf 15101321431)) (lf 3244369)) (node (node (lf 3288653833) (lf 918844285347528728) (lf 3288653833) (lf 3288653833)) (node (lf 581699) (lf 8707601867903835865096) (lf 581699) (lf 581699)) (lf 132507057823917) (lf 1008885487810928656))))) (node (node (node (node (node (lf 90117) (lf 131954482741264) (lf 90117) (lf 90117)) (node (lf 3288637449) (lf 1144024266716463128) (lf 3288637449) (lf 3288637449)) (node (lf 1663171) (lf 7231871349203642138632) (lf 1663171) (lf 1663171)) (lf 9298240007368016167116)) (node (node (lf 84122371432581) (lf 1135002774548742190) (lf 84122371432581) (lf 84122371432581)) (node (lf 8781505959783715651726) (lf 131954818580532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062963875027697804) (lf 7231862348601457147924) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1144050111280234678)) (node (node (lf 97316511015053) (lf 131955757334595) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 1130484879457419272) (lf 1499191) (lf 1499191)) (node (lf 134154915709076) (lf 1153030367264423972) (lf 134154915709076) (lf 134154915709076)) (lf 3326211)) (node (node (lf 5972893717) (lf 1008916277358231568) (lf 5972893717) (lf 5972893717)) (node (lf 1548467) (lf 1130512369932877872) (lf 1548467) (lf 1548467)) (lf 2089183) (lf 3539287))) (node (node (node (lf 1597587) (lf 864780748853870616) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1080959579623637036) (lf 1417261) (lf 1417261)) (node (lf 14430052551) (lf 6051198665889813790732) (lf 14430052551) (lf 14430052551)) (lf 140203907735727)) (node (node (lf 13624270987) (lf 864791194952532022) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849709) (lf 1080981570527608886) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978771065159822) (lf 6494001593950499291158) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 2056435)) (node (node (lf 10134659219) (lf 139654084190334) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1130494775330652172) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 9002803832771928522790) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326247)) (node (node (lf 12684796045) (lf 9372080975723843518480) (lf 12684796045) (lf 12684796045)) (node (lf 8389107757) (lf 140754334187576) (lf 8389107757) (lf 8389107757)) (lf 1876163) (lf 3260771))) (node (node (node (lf 13221601413) (lf 1134996726496591896) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 1135017068803883052) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311039013001) (lf 9076861010750892507148) (lf 119311039013001) (lf 119311039013001)) (lf 141303419117745)) (node (node (lf 13758505101) (lf 963875879145463872) (lf 13758505101) (lf 13758505101)) (node (lf 7717953587) (lf 1080981571198697536) (lf 7717953587) (lf 7717953587)) (node (lf 16174948553) (lf 7969741127546529169444) (lf 16174948553) (lf 16174948553)) (lf 14093884496544902529086)) (node (node (lf 10268876933) (lf 6641602564839673528336) (lf 10268876933) (lf 10268876933)) (node (lf 3825655861) (lf 1130517865209397262) (lf 3825655861) (lf 3825655861)) (node (lf 15101272265) (lf 1153035865627951152) (lf 15101272265) (lf 15101272265)) (lf 3522871)) (node (node (lf 417827) (lf 7527055291976643887128) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 1130522267685158992) (lf 4228309039) (lf 4228309039)) (lf 16443547813) (lf 3391869))) (node (node (node (lf 10134560903) (lf 963864889196724268) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943849737030778894) (lf 9298023799943902789678) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535388921869) (lf 6494001589552452780046) (lf 44535388921869) (lf 44535388921869)) (lf 16980549813)) (node (node (lf 11745222795) (lf 138551887888451) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593222676) (lf 139654084493438) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761491) (lf 7674674287159932289060) (lf 1761491) (lf 1761491)) (lf 141304358772929)) (node (node (lf 118209782161559) (lf 1080962876279521296) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 1130517866685792292) (lf 101717107974297) (lf 101717107974297)) (node (lf 137453853360330) (lf 9076861042636729712710) (lf 137453853360330) (lf 137453853360330)) (lf 3162439)) (node (node (lf 127005875364007) (lf 8264961083723387158552) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197744825) (lf 1130538762775740532) (lf 141300197744825) (lf 141300197744825)) (lf 1941613) (lf 774708755769425936)))) (node (node (node (node (lf 1138821) (lf 1144021517400522768) (lf 1138821) (lf 1138821)) (node (lf 3825606665) (lf 9298077831044803428376) (lf 3825606665) (lf 3825606665)) (node (lf 1459208065340948484) (lf 1153012773199069192) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 9298226494919463764140)) (node (node (lf 684626317392527492) (lf 864790088998453300) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719405) (lf 1080981570393391156) (lf 3288719405) (lf 3288719405)) (node (lf 16040730823) (lf 1153051256911921172) (lf 16040730823) (lf 16040730823)) (lf 974937)) (node (node (lf 114910844559503) (lf 1144031966183538774) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424633159703) (lf 1130504670667014152) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 9002947946860493013028) (lf 65426915254295) (lf 65426915254295)) (lf 3211529)) (node (node (lf 101715094462601) (lf 7896125277042280857616) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564843) (lf 1130534360165761072) (lf 1564843) (lf 1564843)) (lf 123710025179345) (lf 3359067))) (node (node (node (lf 1409359877) (lf 109964250251288) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 1080962878158569516) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 6789140486433576091660) (lf 118210990497927) (lf 118210990497927)) (lf 16040911023)) (node (node (lf 9887652990688889487364) (lf 1008906383028650038) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 106114751766673) (lf 1135039059707527222) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395921) (lf 1153018271696814102) (lf 53331750395921) (lf 53331750395921)) (lf 14020088513050675216444)) (node (node (lf 1220629) (lf 6346364587667236257808) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 1130512367516958732) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 8707691956389057855526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440941)) (node (node (lf 1540236) (lf 7084324427007554584600) (lf 1540236) (lf 1540236)) (node (lf 16980123837) (lf 1130533261996294212) (lf 16980123837) (lf 16980123837)) (lf 1892547) (lf 3309933))) (node (node (node (lf 1105927) (lf 1143997876692082712) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 9298077842039919706156) (lf 130303739076749) (lf 130303739076749)) (node (lf 972888033719779464) (lf 9076473702282449567758) (lf 972888033719779464) (lf 972888033719779464)) (lf 1153054011597390000)) (node (node (lf 13758734477) (lf 1008913531800387648) (lf 13758734477) (lf 13758734477)) (node (lf 12148170899) (lf 1135039060378615872) (lf 12148170899) (lf 12148170899)) (node (lf 16174948497) (lf 1153012775078117412) (lf 16174948497) (lf 16174948497)) (lf 141304358953199)) (node (node (lf 1482901) (lf 8264916043329066860560) (lf 1482901) (lf 1482901)) (node (lf 466999) (lf 1130494775867523092) (lf 466999) (lf 466999)) (node (lf 1008925627905540248) (lf 8707800052675719594040) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3522875)) (node (node (lf 1466531) (lf 9297942723055982067736) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 1130538760359821392) (lf 8523341871) (lf 8523341871)) (lf 16040911047) (lf 3506557))) (node (node (node (lf 11208351879) (lf 131952939393068) (lf 11208351879) (lf 11208351879)) (node (lf 105015240155303) (lf 1080987067548958766) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162573) (lf 9076590795872761413646) (lf 59928820162573) (lf 59928820162573)) (lf 7986896983)) (node (node (lf 9346855575561) (lf 963882481382768716) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573461) (lf 9371954907919625748556) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443449555) (lf 9002839860469435924516) (lf 16443449555) (lf 16443449555)) (lf 141303419248833)) (node (node (lf 963853893275631750) (lf 7896026197850478526480) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105565532897460) (lf 1130504672680280102) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826911) (lf 9076861048134287851600) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 1035927981061849222) (lf 900825488791437336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197695665) (lf 6051171642093026263048) (lf 141300197695665) (lf 141300197695665)) (lf 1639370194860736556) (lf 864780748316999696)))) (node (node (node (node (lf 1138823) (lf 783715955561054232) (lf 1138823) (lf 1138823)) (node (lf 10920724719606016802824) (lf 9298122867041077215256) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 15369609413) (lf 1153018270757289992) (lf 15369609413) (lf 15369609413)) (lf 201218077835310)) (node (node (lf 900803498022609030) (lf 1008905279020367907) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288719377) (lf 1135039059573309492) (lf 3288719377) (lf 3288719377)) (node (lf 13624729743) (lf 7231862349700968775702) (lf 13624729743) (lf 13624729743)) (lf 958521)) (node (node (lf 114910844559497) (lf 1135030262339436640) (lf 114910844559497) (lf 114910844559497)) (node (lf 93696104703966975552176150) (lf 1130522262853320712) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 1153040262869221412) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3244303)) (node (node (lf 119307280490633) (lf 1080981567977472016) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056363) (lf 1130511270958104632) (lf 2056363) (lf 2056363)) (lf 123709958062288) (lf 3318163))) (node (node (node (lf 4630683653) (lf 963853888912908312) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 900825490133614636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502125765) (lf 7969732107153134878732) (lf 119310502125765) (lf 119310502125765)) (lf 132507192107217)) (node (node (lf 95117487743115) (lf 1135007172595253302) (lf 95117487743115) (lf 95117487743115)) (node (lf 864788446912544912) (lf 1008916280579457088) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1513262256791060496) (lf 9076861016248450646038) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 141304224719037)) (node (node (lf 99516071190675) (lf 7084234350616960499728) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 1130534357749841932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 1153035864956862502) (lf 6510288921) (lf 6510288921)) (lf 3277107)) (node (node (lf 204817) (lf 8264916047727113371672) (lf 204817) (lf 204817)) (node (lf 1548461) (lf 140754334285892) (lf 1548461) (lf 1548461)) (lf 1925283) (lf 3252619))) (node (node (node (lf 4764803079) (lf 810742495423397932) (lf 4764803079) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 9371954890327439704108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 7231862345302922264590) (lf 1679563) (lf 1679563)) (lf 16577880275)) (node (node (lf 3154239499) (lf 1135014321366990912) (lf 3154239499) (lf 3154239499)) (node (lf 1482805) (lf 1135019269706186828) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 7674638258362913259556) (lf 132506252353741) (lf 132506252353741)) (lf 9445881521099733975230)) (node (node (lf 3691175955) (lf 8264925050528321617936) (lf 3691175955) (lf 3691175955)) (node (lf 3825639449) (lf 140754333892628) (lf 3825639449) (lf 3825639449)) (node (lf 778315) (lf 1153055657374416952) (lf 778315) (lf 778315)) (lf 3473729)) (node (node (lf 1026919682631049378) (lf 7527082313574408159256) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114341567) (lf 1130537661385048152) (lf 17114341567) (lf 17114341567)) (lf 15503777959) (lf 3408255))) (node (node (node (lf 13356032135) (lf 1144021519279570988) (lf 13356032135) (lf 13356032135)) (node (lf 131404458762415) (lf 900825490670485556) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939107644646129676) (lf 1153022669206519822) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 69826975031351)) (node (node (lf 44531361898505) (lf 131955086876748) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973625493) (lf 9298167937122211463254) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443449541) (lf 7674728330355460833316) (lf 16443449541) (lf 16443449541)) (lf 9482770506746634698944)) (node (node (lf 1253401) (lf 7527136352371890192400) (lf 1253401) (lf 1253401)) (node (lf 105565532881048) (lf 1130522264866586662) (lf 105565532881048) (lf 105565532881048)) (node (lf 8523604055) (lf 9076861052532334362712) (lf 8523604055) (lf 8523604055)) (lf 3490125)) (node (node (lf 2617548809) (lf 1080969473886257176) (lf 2617548809) (lf 2617548809)) (node (lf 1153027620231119024) (lf 6493992579054663139336) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 139104127639757) (lf 918823943845543952)))) (node (node (node (node (lf 1204363) (lf 878300893584719896) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 1135039057694261272) (lf 11611234443) (lf 11611234443)) (node (lf 179226167271490) (lf 1153035862943596552) (lf 179226167271490) (lf 179226167271490)) (lf 140203907735783)) (node (node (lf 9597722763) (lf 131953476263988) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605713) (lf 1008916279908368438) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040845455) (lf 8707601875600417259542) (lf 16040845455) (lf 16040845455)) (lf 1024123)) (node (node (lf 936845489248239752) (lf 1144037459110920259) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135802102669491) (lf 1130538755527983112) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 9076897052742051069988) (lf 119311441649815) (lf 119311441649815)) (lf 3277079)) (node (node (lf 972861642219094152) (lf 9298167898639304491024) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575917) (lf 1130533261190987832) (lf 4362575917) (lf 4362575917)) (lf 1594336947366019106) (lf 3514795))) (node (node (node (lf 11074084997) (lf 1008913529116033048) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 918844286689706028) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125705) (lf 1153012773467504652) (lf 119310502125705) (lf 119310502125705)) (lf 132507191877809)) (node (node (lf 9731940485) (lf 918839888039215168) (lf 9731940485) (lf 9731940485)) (node (lf 1080969475564863632) (lf 8265060184905422045248) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101206733) (lf 6789149506826970382372) (lf 15101206733) (lf 15101206733)) (lf 1153060609606975676)) (node (node (lf 12147925139) (lf 8264825971336519286800) (lf 12147925139) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 1130494775464869902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 7231952435987167510576) (lf 14564384921) (lf 14564384921)) (lf 3359031)) (node (node (lf 794641) (lf 6641611576436974796824) (lf 794641) (lf 794641)) (node (lf 4362592311) (lf 1130534361642156102) (lf 4362592311) (lf 4362592311)) (lf 16443613413) (lf 3449251))) (node (node (node (lf 2617434119) (lf 864785690951942188) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 8264961095818015064110) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 8707601871202370748430) (lf 1663115) (lf 1663115)) (lf 68727329415221)) (node (node (lf 9731956875) (lf 123158725419104) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864357) (lf 131956429357152) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085524113) (lf 9076590807967389319204) (lf 123709085524113) (lf 123709085524113)) (lf 141304359002337)) (node (node (lf 100615582834835) (lf 900818891184701456) (lf 100615582834835) (lf 100615582834835)) (node (lf 532537) (lf 1130494776941264932) (lf 532537) (lf 532537)) (node (lf 2056415) (lf 9076861041537218084932) (lf 2056415) (lf 2056415)) (lf 3195205)) (node (node (lf 1368103) (lf 9371756720948718764056) (lf 1368103) (lf 1368103)) (node (lf 1144019871287656622) (lf 1130538762238869612) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 15906726059) (lf 3539327))) (node (node (node (lf 9739988966106397196292) (lf 109964250431534) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384938639) (lf 9298023803242437673012) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 6051207677487115059220) (lf 114912724033677) (lf 114912724033677)) (lf 140204310323383)) (node (node (lf 44533509398541) (lf 1144026466477916236) (lf 44533509398541) (lf 44533509398541)) (node (lf 6936804533563976614036) (lf 1144046261780856928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134154915823812) (lf 7674737337554715590692) (lf 134154915823812) (lf 134154915823812)) (lf 3187075)) (node (node (lf 48929945346069) (lf 9298023783451228373008) (lf 48929945346069) (lf 48929945346069)) (node (lf 516139) (lf 1130538757541249062) (lf 516139) (lf 516139)) (lf 1843423) (lf 3277139)) (node (node (lf 401447) (lf 963880281621315608) (lf 401447) (lf 401447)) (node (lf 614467) (lf 9002749773083725561864) (lf 614467) (lf 614467)) (lf 139104396091597) (lf 1008895936393117712))))) (node (node (node (node (node (lf 155653) (lf 1134996725959720976) (lf 155653) (lf 155653)) (node (lf 401445) (lf 7896125281440327368728) (lf 401445) (lf 401445)) (node (lf 1728707) (lf 7674593206973476683784) (lf 1728707) (lf 1728707)) (lf 9298240007368016167084)) (node (node (lf 110510650499205) (lf 1144009973803499566) (lf 110510650499205) (lf 110510650499205)) (node (lf 8781505959783715618958) (lf 1144024268595511348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062962225558880396) (lf 7674584206371291693076) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1112522164304265398)) (node (node (lf 114908697059469) (lf 1135024764781297750) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772698647) (lf 1130485978969063432) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 7969930278730879074340) (lf 1761367) (lf 1761367)) (lf 3449251)) (node (node (lf 5972893705) (lf 131954818285584) (lf 5972893705) (lf 5972893705)) (node (lf 1548459) (lf 1130517867491098672) (lf 1548459) (lf 1548459)) (lf 1843297) (lf 3178841))) (node (node (node (lf 7158066364012550996100) (lf 864774695835664408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 7084360466799689891884) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503794375) (lf 6051207673089068548108) (lf 15503794375) (lf 15503794375)) (lf 16175194287)) (node (node (lf 909820592747806859) (lf 109964250497078) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 106114751783057) (lf 1080987068085829686) (lf 106114751783057) (lf 106114751783057)) (node (lf 1071978771065127054) (lf 9076545764274534137878) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2056427)) (node (node (lf 12013707411) (lf 1144052854756982908) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1130500272888872972) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 9076590809066900946982) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3424553)) (node (node (lf 12617678988) (lf 6420241640352802766872) (lf 12617678988) (lf 12617678988)) (node (lf 12953559221) (lf 1130512371275055172) (lf 12953559221) (lf 12953559221)) (lf 1876131) (lf 3309923))) (node (node (node (lf 11074183301) (lf 1134990677303123992) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 1144024268058640428) (lf 103915728511117) (lf 103915728511117)) (node (lf 972891882211819716) (lf 6051198666989325418510) (lf 972891882211819716) (lf 972891882211819716)) (lf 1153054011731837136)) (node (node (lf 112711552868493) (lf 1008911876090232867) (lf 112711552868493) (lf 112711552868493)) (node (lf 7717969971) (lf 1080987068756918336) (lf 7717969971) (lf 7717969971)) (node (lf 14027399313) (lf 8707610890496253411364) (lf 14027399313) (lf 14027399313)) (lf 14093884496544902398014)) (node (node (lf 12147957909) (lf 7084324422609508073488) (lf 12147957909) (lf 12147957909)) (node (lf 4362543159) (lf 1130533258372415502) (lf 4362543159) (lf 4362543159)) (node (lf 15101272217) (lf 9076770958549554233392) (lf 15101272217) (lf 15101272217)) (lf 3359035)) (node (node (lf 1351843) (lf 7895990173451506008088) (lf 1351843) (lf 1351843)) (node (lf 516151) (lf 1130533262801600592) (lf 516151) (lf 516151)) (lf 15369543845) (lf 3416479))) (node (node (node (lf 11208302727) (lf 1008900885470511148) (lf 11208302727) (lf 11208302727)) (node (lf 97318524510375) (lf 1008916279371497518) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710733) (lf 1153012773601722382) (lf 59928551710733) (lf 59928551710733)) (lf 1135041812513980596)) (node (node (lf 11745222791) (lf 138551888470140) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740197) (lf 1144052857240010876) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 7969822192339821985828) (lf 1728659) (lf 1728659)) (lf 141304224686305)) (node (node (lf 118209782145171) (lf 9297969740255699828752) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719513) (lf 1130533259848810532) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 1153056757825585222) (lf 6510321741) (lf 6510321741)) (lf 3211591)) (node (node (lf 819750800901554310) (lf 1080963976328036376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 141300197744817) (lf 140754334679156) (lf 141300197744817) (lf 141300197744817)) (lf 68726792478765) (lf 783715955024183312)))) (node (node (node (node (lf 1204357) (lf 774708756306296856) (lf 1204357) (lf 1204357)) (node (lf 466993) (lf 9371864807339775852568) (lf 466993) (lf 466993)) (node (lf 178125514752004) (lf 7231916385199915925512) (lf 178125514752004) (lf 178125514752004)) (lf 9298240007367613317292)) (node (node (lf 7379382255801213173892) (lf 109964250480692) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416622125) (lf 1080987067951611956) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027382927) (lf 6125057705276382412822) (lf 14027382927) (lf 14027382927)) (lf 974905)) (node (node (lf 97316510998665) (lf 131956429054048) (lf 97316510998665) (lf 97316510998665)) (node (lf 93694038668630720082395158) (lf 1130511267736879112) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003799) (lf 9076734923155465437220) (lf 65426781003799) (lf 65426781003799)) (lf 3195149)) (node (node (lf 119307280507017) (lf 8265060158517142978576) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056383) (lf 1130537658700693552) (lf 2056383) (lf 2056383)) (lf 141302345490649) (lf 3391835))) (node (node (node (lf 4630585349) (lf 918823944382414872) (lf 4630585349) (lf 4630585349)) (node (lf 90671650296583557193433100) (lf 9297969755648862617644) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15503909063) (lf 7231862344203410636812) (lf 15503909063) (lf 15503909063)) (lf 17114718383)) (node (node (lf 9887797105876965343236) (lf 1008906378532118582) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132504104607917) (lf 1144046258962284598) (lf 132504104607917) (lf 132504104607917)) (node (lf 184724396580940) (lf 8707800033984021921814) (lf 184724396580940) (lf 184724396580940)) (lf 14020088513050138345532)) (node (node (lf 1243006692703223812) (lf 6420151563962208682000) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135802505322663) (lf 1130517865075179532) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 9076626837863919976486) (lf 1777753) (lf 1777753)) (lf 3457325)) (node (node (lf 12617678988) (lf 900814493674995736) (lf 12617678988) (lf 12617678988)) (node (lf 12685058221) (lf 1130534361507938372) (lf 12685058221) (lf 12685058221)) (lf 1892515) (lf 3211631))) (node (node (node (lf 1006706695) (lf 1144021517937393688) (lf 1006706695) (lf 1006706695)) (node (lf 6936768500368374268044) (lf 8265105209906579554348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 972891882211819656) (lf 6125057700878335901710) (lf 972891882211819656) (lf 972891882211819656)) (lf 7986913395)) (node (node (lf 7527046280383705464964) (lf 131954281570368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 9372081002112122585152) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 6789194542823244169252) (lf 123709085556937) (lf 123709085556937)) (lf 141304358953183)) (node (node (lf 1237015) (lf 1080958478232944656) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 1130504671472320532) (lf 3825655833) (lf 3825655833)) (node (lf 778333) (lf 1153035866164822072) (lf 778333) (lf 778333)) (lf 3350935)) (node (node (lf 3557138469) (lf 9371729699350954491928) (lf 3557138469) (lf 3557138469)) (node (lf 1040447) (lf 140754334384208) (lf 1040447) (lf 1040447)) (lf 16040911015) (lf 3539325))) (node (node (node (lf 13355835527) (lf 131954482970668) (lf 13355835527) (lf 13355835527)) (node (lf 97318524477583) (lf 9298167915131978907694) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 7969822180245194080270) (lf 59928551661581) (lf 59928551661581)) (lf 8523800663)) (node (node (lf 1140973581) (lf 1008918477656555596) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447589) (lf 1135039061183922252) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564352149) (lf 9076626836764408348708) (lf 14564352149) (lf 14564352149)) (lf 1157564759124345056)) (node (node (lf 963870386017198226) (lf 8264961079325340647440) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 864792845495992472) (lf 1130511269750145062) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338135) (lf 1153051260938453072) (lf 6510338135) (lf 6510338135)) (lf 3342663)) (node (node (lf 8486322024707295297670) (lf 7527136356769936703512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 869299194305118384) (lf 6789041405042750504968) (lf 869299194305118384) (lf 869299194305118384)) (lf 139104396091627) (lf 864770297789153296)))) (node (node (node (node (lf 1204359) (lf 878297595049787416) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1080987066072563736) (lf 1400875) (lf 1400875)) (node (lf 13758931077) (lf 7231952413996934955016) (lf 13758931077) (lf 13758931077)) (lf 140203907735787)) (node (node (lf 900803498022609028) (lf 1008905283517022260) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 35737416622097) (lf 1144046258828066868) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040681615) (lf 7305649325995941199894) (lf 16040681615) (lf 16040681615)) (lf 7852466233)) (node (node (lf 936828446616682632) (lf 1135030259721961539) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407757334) (lf 1130533257969762312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 9076861023945032040484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260687)) (node (node (lf 119309428007061) (lf 9298122862643030704144) (lf 119309428007061) (lf 119309428007061)) (node (lf 1126004373065187498) (lf 1130512370469748792) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 140752589668568) (lf 3375457))) (node (node (node (lf 4630814725) (lf 1008889885857439768) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238057828838834188) (lf 8265006130714777223212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 110514274869385) (lf 9076536751577721241612) (lf 110514274869385) (lf 110514274869385)) (lf 132507192107185)) (node (node (lf 112709673787531) (lf 1144014371850010678) (lf 112709673787531) (lf 112709673787531)) (node (lf 1080969475564880044) (lf 131954818678848) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 184724396580880) (lf 1153051257046138902) (lf 184724396580880) (lf 184724396580880)) (lf 141304224653501)) (node (node (lf 10268876947) (lf 900803498021683216) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 1130537656284774412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549291054346977304) (lf 9076861025044543668262) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3375413)) (node (node (lf 532505) (lf 1080958478769815576) (lf 532505) (lf 532505)) (node (lf 16980091053) (lf 1130517868967493702) (lf 16980091053) (lf 16980091053)) (lf 1990851) (lf 3375481))) (node (node (node (lf 1543626759) (lf 878300894926897196) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 1135039059036438572) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 7305649321597894688782) (lf 15772262603) (lf 15772262603)) (lf 16577880243)) (node (node (lf 3154239495) (lf 1144019869408149568) (lf 3154239495) (lf 3154239495)) (node (lf 31339638579237) (lf 1008923977697722454) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556881) (lf 7969786163542802956324) (lf 123709085556881) (lf 123709085556881)) (lf 9445881521099197104318)) (node (node (lf 5838659591) (lf 1080959577744588816) (lf 5838659591) (lf 5838659591)) (node (lf 466997) (lf 1130494776001740822) (lf 466997) (lf 466997)) (node (lf 12765696389844770111562) (lf 1153056756886061112) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3522881)) (node (node (lf 1026915284114751620) (lf 8264952076524132401176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292335) (lf 1130538760896692312) (lf 12819292335) (lf 12819292335)) (lf 1925227) (lf 3441023))) (node (node (node (lf 1122313) (lf 810743601377476654) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 7527136372163099492404) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 9002983963562884136974) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140204310421719)) (node (node (lf 5435957263) (lf 131955087138892) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025317) (lf 9371954913417183887446) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564237461) (lf 7969876235535350530084) (lf 14564237461) (lf 14564237461)) (lf 1157564758318907584)) (node (node (lf 1677910037) (lf 7896071233846752313360) (lf 1677910037) (lf 1677910037)) (node (lf 499763) (lf 1130533259983028262) (lf 499763) (lf 499763)) (node (lf 778327) (lf 1153051261475323992) (lf 778327) (lf 778327)) (lf 3178833)) (node (node (lf 319525) (lf 9298023787849274884120) (lf 319525) (lf 319525)) (node (lf 1153027620096901296) (lf 6789140484234552836104) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 139104396091621) (lf 963859940119330832)))) (node (node (node (node (lf 1335435) (lf 819744752580083736) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 1144046256949018648) (lf 11745452171) (lf 11745452171)) (node (lf 1468220762288046086) (lf 9076861008551869251592) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 16175194343)) (node (node (lf 11476770955) (lf 1135006073083625524) (lf 11476770955) (lf 11476770955)) (node (lf 4362477585) (lf 8265060179407863906358) (lf 4362477585) (lf 4362477585)) (node (lf 1071978771065159878) (lf 8781388851895389683734) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 1040507)) (node (node (lf 1204243) (lf 1144037463741677664) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 140754333794312) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 6789194543922755797030) (lf 135804250415255) (lf 135804250415255)) (lf 3359007)) (node (node (lf 972878684850667668) (lf 9371954874934276915216) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8389140541) (lf 1130534360702631992) (lf 8389140541) (lf 8389140541)) (lf 1892581) (lf 3162467))) (node (node (node (lf 13221568645) (lf 131952335323160) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577771) (lf 963880282963492908) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013061) (lf 7674638245168773726220) (lf 119311039013061) (lf 119311039013061)) (lf 141303419347153)) (node (node (lf 95117487743109) (lf 918839882200670272) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 1080976073640476736) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 7231871364596804927524) (lf 16174948557) (lf 16174948557)) (lf 1153060609606910140)) (node (node (lf 10268876933) (lf 1080947483116503056) (lf 10268876933) (lf 10268876933)) (node (lf 1515577) (lf 1130500273023090702) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 9076626843361478115376) (lf 123709622509769) (lf 123709622509769)) (lf 3408183)) (node (node (lf 794689) (lf 6715398552731947221016) (lf 794689) (lf 794689)) (node (lf 4362592303) (lf 1130537660177088582) (lf 4362592303) (lf 4362592303)) (lf 15906676933) (lf 3187075))) (node (node (node (lf 4764917767) (lf 109964250415148) (lf 4764917767) (lf 4764917767)) (node (lf 91276186993368266130636814) (lf 900825490267832366) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772246155) (lf 9002749776382260445198) (lf 15772246155) (lf 15772246155)) (lf 8389566517)) (node (node (lf 96216999387271) (lf 123158724870211) (lf 96216999387271) (lf 96216999387271)) (node (lf 93089501971846011145191444) (lf 1135030264822464608) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132505178546321) (lf 1153018272636338212) (lf 132505178546321) (lf 132505178546321)) (lf 141304359002305)) (node (node (lf 118207768879251) (lf 7527082309176361648144) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543129) (lf 1130500274499485732) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 8707800060372300988486) (lf 1728715) (lf 1728715)) (lf 3227973)) (node (node (lf 3691372583) (lf 7084369463003828371480) (lf 3691372583) (lf 3691372583)) (node (lf 1581121) (lf 140754334613612) (lf 1581121) (lf 1581121)) (lf 16040943819) (lf 734170311808974864))) (node (node (node (lf 84122371432583) (lf 918841538044854318) (lf 84122371432583) (lf 84122371432583)) (node (lf 7010555477762724118670) (lf 9371810779537410097204) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 6125057704176870785044) (lf 130305886822541) (lf 130305886822541)) (lf 140204310192311)) (node (node (lf 44533509398537) (lf 1144026468625399884) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857885867424759972) (lf 9372081019704308629600) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118761350267028) (lf 7969885242734605287460) (lf 118761350267028) (lf 118761350267028)) (lf 3195139)) (node (node (lf 1677910025) (lf 9371810759746200797200) (lf 1677910025) (lf 1677910025)) (node (lf 417835) (lf 140754334040102) (lf 417835) (lf 417835)) (lf 17114603743) (lf 3359063)) (node (node (lf 3825524745) (lf 1008916277895102488) (lf 3825524745) (lf 3825524745)) (node (lf 680003) (lf 1153011673687425032) (lf 680003) (lf 680003)) (lf 139104396091565) (lf 1008885487811190800))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135014318145765392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 466981) (lf 8265060162915189489688) (lf 466981) (lf 466981)) (node (lf 1613893) (lf 8707610875103090622472) (lf 1613893) (lf 1613893)) (lf 8855504637150434525356)) (node (node (lf 110511187370117) (lf 819754099167117364) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781505959233624260750) (lf 8265060178308352278580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062963875027648652) (lf 7969732111551181389844) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1144050110474928310)) (node (node (lf 97316511015049) (lf 1135024762163740739) (lf 97316511015049) (lf 97316511015049)) (node (lf 65424767508519) (lf 1130494775062216712) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 8707800041680603316260) (lf 65426915254343) (lf 65426915254343)) (lf 3547567)) (node (node (lf 84122774184073) (lf 1135017066924834832) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056381) (lf 1130522265537675312) (lf 2056381) (lf 2056381)) (lf 6510288977) (lf 3211609))) (node (node (node (lf 1089541) (lf 878307490654584856) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 900818893063749676) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512007) (lf 6125057699778824273932) (lf 13490512007) (lf 13490512007)) (lf 17114718443)) (node (node (lf 1155085) (lf 918841538581725238) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 9298167919530025418806) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071978770662473870) (lf 6789194535126662774806) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2072701)) (node (node (lf 12013723795) (lf 1144052852273938499) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 1130504670935449612) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 1153018272770555942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375405)) (node (node (lf 1212556) (lf 6641602569237720039448) (lf 1212556) (lf 1212556)) (node (lf 12953559213) (lf 1130517868833275972) (lf 12953559213) (lf 12953559213)) (lf 1925351) (lf 3342691))) (node (node (node (lf 13221666949) (lf 1135014318682636312) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 8265060173910305767468) (lf 130304007577741) (lf 130304007577741)) (node (lf 7969930299079227113608) (lf 6051207674188580175886) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1085498367919390896)) (node (node (lf 11610988677) (lf 1008911880586788928) (lf 11610988677) (lf 11610988677)) (node (lf 92487031301390908245950482) (lf 9298167925027583557696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16175079633) (lf 9002758795676143108132) (lf 16175079633) (lf 16175079633)) (lf 14093884496544365527102)) (node (node (lf 12147925125) (lf 900814493138124816) (lf 12147925125) (lf 12147925125)) (node (lf 4362543159) (lf 1130534357884059662) (lf 4362543159) (lf 4362543159)) (node (lf 14564270233) (lf 9076861030542101807152) (lf 14564270233) (lf 14564270233)) (lf 3391803)) (node (node (lf 1368227) (lf 8264925054926368129048) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 1130534362313244752) (lf 8523341879) (lf 8523341879)) (lf 1099008066820014244) (lf 3441021))) (node (node (node (lf 13355786375) (lf 1008900880973979692) (lf 13355786375) (lf 13355786375)) (node (lf 97318524510351) (lf 8265060175009817395246) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162629) (lf 6789194530728616263694) (lf 59928820162629) (lf 59928820162629)) (lf 2023543)) (node (node (lf 783705509597364358) (lf 139651399532611) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740181) (lf 1080981572004003916) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 8707691955289546227748) (lf 14430134419) (lf 14430134419)) (lf 141304224686273)) (node (node (lf 118209782145159) (lf 9371756716550672252944) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288703129) (lf 140754334023716) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389402717) (lf 1153040265822011472) (lf 8389402717) (lf 8389402717)) (lf 3227975)) (node (node (lf 1035927981531652258) (lf 9297978751853001097240) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 141300197728441) (lf 140754334695542) (lf 141300197728441) (lf 141300197728441)) (lf 68726792233005) (lf 810737552788455440)))) (node (node (node (node (lf 1335429) (lf 774702703288090648) (lf 1335429) (lf 1335429)) (node (lf 401417) (lf 8265105198911463276568) (lf 401417) (lf 401417)) (node (lf 13758963909) (lf 7674638242969750470664) (lf 13758963909) (lf 13758963909)) (lf 1957999)) (node (node (lf 900799099506311300) (lf 918833290969448500) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941189365777) (lf 9298167918430513791028) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040845521) (lf 6493992586751244533782) (lf 16040845521) (lf 16040845521)) (lf 7986683961)) (node (node (lf 114908697043081) (lf 131956428505155) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855654) (lf 1130512367248523272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 1153035864822644772) (lf 65426780905495) (lf 65426780905495)) (lf 3244301)) (node (node (lf 119309428007063) (lf 1080976070419251216) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 1130538758212337712) (lf 1466539) (lf 1466539)) (lf 141302345441489) (lf 3440987))) (node (node (node (lf 1409392645) (lf 918817891968114712) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307651620) (lf 8264961094718503436332) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430036103) (lf 7305649320498383061004) (lf 14430036103) (lf 14430036103)) (lf 9372026984762366017710)) (node (node (lf 81000834017446539126980612) (lf 1008913531129298998) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833297) (lf 918844288031883328) (lf 132503030833297) (lf 132503030833297)) (node (lf 1513262256791060496) (lf 1153035863883120662) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 114852565098911132447113276)) (node (node (lf 10182836929063844724740) (lf 6641512492847125954576) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968320663) (lf 1130522263121756172) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 1153022670817132582) (lf 6510288983) (lf 6510288983)) (lf 3359023)) (node (node (lf 188431) (lf 7527046284777389129752) (lf 188431) (lf 188431)) (node (lf 1548469) (lf 1130537660042870852) (lf 1548469) (lf 1548469)) (lf 1990891) (lf 3285391))) (node (node (node (lf 1543577607) (lf 783720904101576748) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488486564) (lf 1080987067414741036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 972891882211803272) (lf 6493992582353198022670) (lf 972891882211803272) (lf 972891882211803272)) (lf 16577896691)) (node (node (lf 1171471) (lf 1135012670153392192) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 1008918480139583564) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579145) (lf 7231916400593078714404) (lf 132505178579145) (lf 132505178579145)) (lf 9445881521099734106334)) (node (node (lf 3691192343) (lf 9297933711458680799248) (lf 3691192343) (lf 3691192343)) (node (lf 4362543157) (lf 1130522263658627092) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 9076861034940148318264) (lf 761939) (lf 761939)) (lf 3375425)) (node (node (lf 29140078338053) (lf 7084360455804573614104) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575607) (lf 1130533263338471512) (lf 12953575607) (lf 12953575607)) (lf 16577781959) (lf 3359103))) (node (node (node (lf 11208417415) (lf 1135001675037114412) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221927) (lf 9371954891426951331886) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827885064449117683724) (lf 9002839848374808018958) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8523800631)) (node (node (lf 44531361898509) (lf 1008918473160097859) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447573) (lf 1144046260438679628) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443400389) (lf 1153022670682914852) (lf 16443400389) (lf 16443400389)) (lf 1157564759124345024)) (node (node (lf 7896026202252887867526) (lf 1080963975791165456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717040857240) (lf 1130512369261789222) (lf 101717040857240) (lf 101717040857240)) (node (lf 8523620447) (lf 1153055658985029712) (lf 8523620447) (lf 8523620447)) (lf 3375437)) (node (node (lf 3288653861) (lf 7896071238244798824472) (lf 3288653861) (lf 3288653861)) (node (lf 1153027620231151800) (lf 7305586267904576503816) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 132507057873101) (lf 878307490117713936)))) (node (node (node (node (lf 1335431) (lf 810737553325326360) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 9298167903037351002136) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 8707691939896383438856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175194347)) (node (node (lf 1006739467) (lf 1008905279020490804) (lf 1006739467) (lf 1006739467)) (node (lf 4362477613) (lf 8265006136212335362102) (lf 4362477613) (lf 4362477613)) (node (lf 14966907023) (lf 7674584207470803320854) (lf 14966907023) (lf 14966907023)) (lf 729145)) (node (node (lf 936845489248256140) (lf 1135030264486920288) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101717107957927) (lf 1130534357481406472) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653084887) (lf 1153051257985663012) (lf 135804653084887) (lf 135804653084887)) (lf 3277077)) (node (node (lf 119309428007049) (lf 9371909838938003128336) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548349) (lf 1130517868027969592) (lf 1548349) (lf 1548349)) (lf 140752589668560) (lf 3408225))) (node (node (node (lf 9463472261) (lf 1008895936929988632) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307602444) (lf 1080969475228434476) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311039013063) (lf 1153011673955860492) (lf 119311039013063) (lf 119311039013063)) (lf 141303419363537)) (node (node (lf 11610988683) (lf 1144021519950659638) (lf 11610988683) (lf 11610988683)) (node (lf 8855301943827497320592) (lf 1135017070146060352) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1513262256791060496) (lf 1153056754604359702) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 139104664527037)) (node (node (lf 12147925139) (lf 7526956208386795044880) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 1130538755796418572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 1153051258119880742) (lf 15101272279) (lf 15101272279)) (lf 3391797)) (node (node (lf 794649) (lf 9297933715856727310360) (lf 794649) (lf 794649)) (node (lf 2072765) (lf 1130522267014070342) (lf 2072765) (lf 2072765)) (lf 1990819) (lf 3408249))) (node (node (node (lf 2617368583) (lf 819749701120606252) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060967) (lf 7084360467899201519662) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 7674584203072756809742) (lf 13758980235) (lf 13758980235)) (lf 2007157)) (node (node (lf 9961448974183116652550) (lf 112163608428579) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325255864371) (lf 131955758268502) (lf 64325255864371) (lf 64325255864371)) (node (lf 132505178579089) (lf 8707655926492527198244) (lf 132505178579089) (lf 132505178579089)) (lf 9408965512754617893054)) (node (node (lf 5838921751) (lf 9297942718657935556624) (lf 5838921751) (lf 5838921751)) (node (lf 3825639449) (lf 1130504671606538262) (lf 3825639449) (lf 3825639449)) (node (lf 1827027) (lf 1153030369411907652) (lf 1827027) (lf 1827027)) (lf 3547567)) (node (node (lf 1026919682161262724) (lf 1080962876816392216) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325175) (lf 140754334449752) (lf 17114325175) (lf 17114325175)) (lf 7449976939) (lf 3473791))) (node (node (node (lf 1140924421) (lf 819750800632234030) (lf 1140924421) (lf 1140924421)) (node (lf 131403384971431) (lf 8265006135112823734324) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 9076770939857856561166) (lf 112713566560397) (lf 112713566560397)) (lf 140204310421687)) (node (node (lf 44531361882121) (lf 1135019264605519939) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025301) (lf 1144046261109768278) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443449493) (lf 9002893903664964468772) (lf 16443449493) (lf 16443449493)) (lf 1157563658807279808)) (node (node (lf 13745439023113) (lf 8265006115321614434320) (lf 13745439023113) (lf 13745439023113)) (node (lf 499755) (lf 1130534359494672422) (lf 499755) (lf 499755)) (node (lf 1040479) (lf 1153055659521900632) (lf 1040479) (lf 1040479)) (lf 3211601)) (node (node (lf 3825606695) (lf 9371810764144247308312) (lf 3825606695) (lf 3825606695)) (node (lf 565315) (lf 7674584199774221926408) (lf 565315) (lf 565315)) (lf 132507057823949) (lf 963849490866397200)))) (node (node (node (node (lf 1597579) (lf 819738699561877528) (lf 1597579) (lf 1597579)) (node (lf 15772016811) (lf 9372080980121890029592) (lf 15772016811) (lf 15772016811)) (node (lf 179225160597510) (lf 1153051256106614792) (lf 179225160597510) (lf 179225160597510)) (lf 132507192058031)) (node (node (lf 13624254603) (lf 1144013272338382900) (lf 13624254603) (lf 13624254603)) (node (lf 106114751783085) (lf 1080976072969388086) (lf 106114751783085) (lf 106114751783085)) (node (lf 999913480043151502) (lf 9076536757075279380502) (lf 999913480043151502) (lf 999913480043151502)) (lf 2072827)) (node (node (lf 1543675923) (lf 138554572562556) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 1130481581190922252) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 7231916401692590342182) (lf 135804116066455) (lf 135804116066455)) (lf 3490079)) (node (node (lf 972878684850667656) (lf 1135039057157390352) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094074925) (lf 1130537659237564472) (lf 4094074925) (lf 4094074925)) (lf 1925349) (lf 3195235))) (node (node (node (lf 10000375941) (lf 131951596429336) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511141) (lf 1008916279237279788) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 7674674273965792755724) (lf 114912455598217) (lf 114912455598217)) (lf 141303419347121)) (node (node (lf 112709673787525) (lf 918841539252813888) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691421747) (lf 9298077853035035983936) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 7305658340891777351716) (lf 14027432081) (lf 14027432081)) (lf 1139548161054703804)) (node (node (lf 12147957909) (lf 9297843639466133225488) (lf 12147957909) (lf 12147957909)) (node (lf 3825655861) (lf 1130504671069667342) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509721) (lf 1153022671488221232) (lf 123709622509721) (lf 123709622509721)) (lf 3424567)) (node (node (lf 4362280977) (lf 7084333434206809341976) (lf 4362280977) (lf 4362280977)) (node (lf 532543) (lf 1130538759688732742) (lf 532543) (lf 532543)) (lf 15906676901) (lf 3219847))) (node (node (node (lf 4765048839) (lf 918828892922937388) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 8265006131814288850990) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 9076536752677232869390) (lf 1679437) (lf 1679437)) (lf 16980549875)) (node (node (lf 9731956871) (lf 123158725681248) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593337380) (lf 1144037464077221984) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353681) (lf 7231952429390097743908) (lf 132506252353681) (lf 132506252353681)) (lf 141304358904033)) (node (node (lf 100615582834823) (lf 7896017190651223769104) (lf 100615582834823) (lf 100615582834823)) (node (lf 466969) (lf 1130504672546062372) (lf 466969) (lf 466969)) (node (lf 2056403) (lf 1153035867104346182) (lf 2056403) (lf 2056403)) (lf 3260741)) (node (node (lf 10846928735012479320070) (lf 900819991233216536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11806208975238779568176) (lf 1130537662861443182) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040943787) (lf 684626312694005776))) (node (node (node (lf 110510650499207) (lf 1008901984982138926) (lf 110510650499207) (lf 110510650499207)) (node (lf 8781505959783715651750) (lf 963880283500363828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062963875027697860) (lf 6493992585651732906004) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1144050111280365782)) (node (node (lf 5436219409) (lf 1008923970718318659) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759956) (lf 1130480481410842632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134154915823764) (lf 9002902910864219226148) (lf 134154915823764) (lf 134154915823764)) (lf 3219847)) (node (node (lf 5972893719) (lf 918844284810657808) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751533025017898) (lf 1130504673351368752) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 1827031) (lf 3408215)) (node (node (lf 466983) (lf 131954818351128) (lf 466983) (lf 466983)) (node (lf 1614019) (lf 6494001586253917896712) (lf 1614019) (lf 1614019)) (lf 132507057627309) (lf 1008913528579162128))))))
set_option maxRecDepth 524288 in
private def p24163 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15543c087bb0f1d3b3e7678d0c9db301440278cc1192e3b5e1918dac9dab1a346864ed389ea11226ecc5d11bb13b461078bf69bd718b46f54ecf8d123b3627b8d0a9d97047c0bd81589d87064476144ed89da158a24bc4970ac53b2620080710a3e10c2252c4530ac51286250855909491c463de87109d8f08a42368e969d8b064c761c039012139162bf8e449d831b7c75fc57d0b2d3af62c18d909d7707a475cc0e101251d163e8874506fd3ade27281289d6b0f4c37083f09d6703c403d441d87f2107273ac50f061239d2758c06b1d0d3abe6da8ea69d5b071c6d64eab8072022a754c17519093a9e018811f02593a9602f810d020e30c462b809704b63a8e71080d71cd61d9a750c55d0ab2148274fc38f04f93a463ad87bf00be3a4238cc033023e10340ac87590f7a1c6274ec55d0a4111f61ff804308f90bbe177837284cf099c1ca4e9b85ee0dca309c2550c250b9e17782e707293a6622984a29d2f175c2f54e959b6a1032749c1df04aa38d2097c2d305de321408f812e8d6f03c462b447d88fa105a196c4770ac50ca6194832d072908f630186070d6e08f2748c7651c41376619281ea831306246ec4e8f81c20462746c02d0a511ace35986649d1713cc2068cf29d13071c0f54e87835e315a742c197012539fe271852a848b39fc5fb80f118ae01ac1008cc08477091411d83949d0709ac6854e819b5e1d9273fc06118ae018c0d78c968df71bec3ac4e7d8b5e18ba73dc1c10b3514a61fb840c8a4f149c2ab85289cf314ec6f24e7787ee01742878e759ce2399c0ac4e738d2e1a4467182f71a15399e73387689ce3143c2104389831a018c04843398b9e019c2184337866e0e2419c4e6f806e04043434e6d80aa025c0034e6b8f661c4a734c00d001205a2733c7af0e3539962648df09cc715fc21185209cc315e42c94dad80e636b272fc14109fd39762638e5b8af6165a72cc4cd0c19395e2c186210d9d37161ec8dc49cab28b453d83a3144928b61ce8399073628b20b8c0370116004c066416d82e200540b64e53869e393a728c1c500820742727c35f06b6273a726c453093d18362a185928c1318342cf86089c971a6c2b480a90d7a179c724c2331c8f1f24396c7b10e593916252849d0146039a721c5c503b113c627885629c83193c3324e3f8c9e17043324e3d86420c6c1ca4c418152310271dc1b30372208a71cc12302d538de0d981bb138d36162ad849e84c3098434e8d849c6b026c0734e338afe158a343c09b01991a0e350869f0de116a634185a90d0d381615f837f1c0a1f02718c139035138be0d981bb142907b62e881ec8fb71f6c3a5c37f0eae1d2a39fc7bb0e7d38b627c81a89c5706ec0d981b913e138a6340867f065e148a713c3270a45389606f81188df71bec3b18e209c47005c2dc4e2187f2107a70fc19106e538761fc805f0841386e16483949c33071c2e685b89c2f173403281e89c2b02440498061022d384e6ff87749c231d8c3de87089c1f2e34706c689171d382e5e48e098d122f2a329c5b90d46194c2b14e078f7a1be2702c7d10e89380e1de83de8f731f1c34c87058e0a1ee2700c39d0d51106e1fc841a9bff1ef43b14dfd956a06d44ff46a98d361aa2275c4eb0ac537ee34d83a10d511ac62dd86310d6237e63018df7819618126fac3f7081537ce2298480847b08f41ca4df18af6164a6f7c6630d75375e20784809b331a842c0867d0da531de330865f0b711af61d185e70d59154635083d30afa1b8c36985c907561af42ec83f488eb15f463b446f88de154423a4c778d421b8c63ac3d30da90fd634f86bb0d7a193c2dd85b887e7071401d85c305ea075a04ac3f507020fca049c0950012024a37fc06301251bf600386ff0df931c63e7879498df0a7c6cc4c6d8ba6375c6378c7718da147c19786850d26193c63a4c6f8ba61a5c3488c7118de37b628f8de29bd70f6436b4de9838e0c8c0f54de787ae1b426f2c4e30a4913be27785629bc70cbc1354de18b9e193c19386849bbf0b3c1ca4ddd85920cca6edc75b08193766091816e9baf1a2c3468c6c8daf1a8436b4dd589c6158a6e9c5c50092105a6e8c7930ec109ae327868484cb09ac13283949b6f36dc20647898f5e1e226e7c48d09160a0a6e6c5d103d5049e09381689b97048c0b44dc9876635f26e3c149027200920a1c135028600926e2c6a10b0618b436a4dc3838e174c0f64dc187520fc26dfc75d0e1f1ecc3874dbd87560fc26ddc717025d36e66dc86e30dbe2af26dccae90dc22aea6dbc12f1b6b1d7c6d9c7af0e2d1ea63d987a89b631a7c35e4daf8f7e1d6a6d6c5d303d536ae3d487b30eb91df63e8877c8e531f143944da98e0a1e026d3c3a903551e1e3ad87bf0f0d1b4635086d09b4b0edc0d54da38cba0e843554da18bb218126cfc7390f761f1a6cec21904fd366e3e787c09b330e9c1f64d978392072c1ca4d95843209426c9cd8d07bd1cde3e287369b23100c2028562875b08641d683949b1f1a6c1a8865d07be1aa46c6c7c30ea1362e1ae835113a136261d7813f0351361e0dc89848eab0afc18847078e0e1d523cec6fb0f3a166a6c2c6c70fae1cc63d887308e5f1f443974d83824600923e1c7c50f851c763e8871c8e3f1e6c38f47cf8fa21f3a6c0c3a507d9032e06583b3035535fe1db8d7d828206a26bdc4590939) (q (ReplayFast.packedGroup 6 0x644642837100b600ac03381af047a023a1b8c005007a00dc1b88cf31d5e30c21b8c005004e00f42948cf284ef001402d802b00ce070418d80050122024c01e810719e609dc62b432f800a3b0c7544321800a016c015843b035e315c18d81071d0909166718245192e3304671805b00560014159c2671da909de1fb8005004e00e401b8c851862047c2948e6d1c0e1d62138c0330a51099e21d84010a320ce2015c267005605cc002827119c609dc682868b1a1a343c35b8327081a330213bc27119c6099c00282b3190a1c246798cfb07f23884205876484e30d7c01541eb8d2e07ac68242678056325c754802b02e611f4669826904ce3412134c6971ce6338c1978d0e84cf11f46698005007200ac0b98cfb16c61754660826719c6107c6868d0f07d609c41b8837305920c841ca827701d23a9468485c90c721b2c2ef82690c5d09de0028b63011609dc03086390941175623e8cd3000a00e464b802b02e601942ea808a88fb11f40fd8cc088fb001423e8ce30d6e3434344868b1a1613dc682447d8d2e099c68242ef8b7a11f213bc2b9075a0aea097c065038e385c2e6827704f204ba138c3e705dd00ae002802b04e2341434b868b0d22338c6868d0b1a1e064435b84f919821114206832703f6024c3358cd28d6f01946ec4271805600140c9803919f609c466081c104ce338c1598d0f03f6334c1f58371060619ac045806118ae38843b587930e42077c12a825b057218e4684466b992e00142eac1071d0d10863a68722883f1a246878d0b03f60bdc669832f87d60dca159c00500c613dc68586891a1a0c9c28e818884e30014015806504e2338c6ec8ece84e300ac133c6931d9907ae3468d0d0ba214741978e82825f07ac050c317072900ae67d800516c6321401586b7198204bc34586911a1a342c687841f081a062c0fd8c9719a606bc1f58c5706d6018408382f105d2028413882668143039c1598e350572028431f8252883f0fe41818327192e14247658e67084110360fd8cd3063f0fac1b8423b88a6120a097c02b1a0a1adc6608c8519f60fe411d8c97063e342c3448d0d1a1e04bc18dc1fb19a504be0028197190a0fac1b8837306360c040978cf30882024c08681a6825f00cc74a812e88171efc0198dda863f13cc679803307f238843b287bf0eb63a2a18cc5c91dc908f60838c56847700146828197190a0fe4031870919e600cc11d8d0b0d12343420683270a3a1d7c1b7816f0f5e0b4c08e8dba847732140028d050e1233cc01983f9047610843b287bf000a1c2467983f91bb508ee0028d050e1233cc0198063032e0fe4282823b06060dbc0b782d3023a36da11dc505000a34143848cf30066065c1fc8713064e0c7c18c8d0d0cd6343c0fd8cd304761efc3b2841e847700145b1879f0eb639ec20585d508be08ec618846d1a0e16ec31f823c8e270014031837102de07ec0068cd313ca0ac40454709807a11041c446b7805600140328dd91a1a3bc4002802b032e01946ec8d0d038e321467d8b630d12342c2798cf30d6e325c08f8e77060607941b78371074a0ba41e8839504ea3a1a35bc00500ca376468686891a16065c0e38b63064607940f5836f06e217341d282e907a20e5413a84a0848b1a5c682402b99c600ac0ff8cc0805700140158c9700c6338c0be8ed48477043411d817082fb071c1978dcc8057338c6428cfb000a047c1228d0d03fe3304032817d0ba200aa122c3f91ce900ae0e3802a82fb338c1068cd280ef1574295400597ee0844671800500a63b6467d400597ee084467182011982001476b8c971da2334c0e380730ba600ae0f4826d1d0d00165fb80051a0a06140028cfb07f22fdc759850508421d9c3d987130ec61ef4384820119820844671802b00de01ac122852718ae01ec779800304aa035a015cbf7040233040e3821119c63b446698dd90a4e0c8c7744005805632145fb8201198208446718195000a325c191806f1b9500165fb817d17ee08046608eb119f60fe45fb8eb30a0a10843b487af0e361d9c3d98713040233040e38ed119a61adc001800500ee056418181e504aa09b406b8c568d6f2fdc67d83f91d66141421087630f7a1c241008cc11da2334c03d80e90d6e071c13681e90b9a3912015cbf70056080466081c70422338c7688cd31dce325c191806f03ca09b462b818119f60fe45fb8eb30a0a3bb42104eb397ee33ec1008cc1038e08446718ed119a63b4c191806f03120794642826d1c4200ac62b87630f7a1c2477b81731d653bde5fb8201198208446718ef5864605b2769cbf70402330464b8eb11da53bce0e383250ba2079a769cc9717ee0804660821119c637646868ed31de31a2c6824ed397ee05f47694eef838e07ac0f4831704c93b4e5fb821119c63b9c642819519f608046608dd91a1a143c76989fa9dcf2fdc67d8201198200ac0bb8ee700d6315c5fb8e211ddb1d8c3de87091d653b9e5fb8177023e33ec1fc82011982071c1088ce31da2334c6ec8d0d1ce2143c3b487af0e3605641818ee703d537660e38dd89dd71744192826a9cfb39f433f4ee99bd23b9e0f285cd04da1282772c6cb0cfd07b603781c7065e07b2741c6931d053b5e0e38ed69dc71a2c6864ee181c6009276fc69719c53b660288ed9038e330276ec1c7064a36b276dc1c7065e36b23c7c5110f03) (ReplayFast.packedGroup 6 0x6bc648820d191d1dee1d481a8866f0cdc0b98321000a1dec6238d9918b11dee3bd8321066e019400284a11be217340f48625035e1e8464c477b866e05cc19080050ef6311c6268c5918aa017c6874cc1883a1da43c485348ef70cdc3bc83210ef60434660479f8f3e3232660c0051be2342456ac1af0f3f07ec647477b800a37c407a8ad4866f1de4190800500ce0ce43c58d0b032e33cc19b810d0f3e334a19bc33719a6338c660877a9a170c846858339035e37aa6f7c1fb19a937ae64c868b193d37a601b808e9a17342c62c4ddb80ca023a6e9c79f197607ec66640ad815a1ef26e6ce810839370e27e855d090136fe2ac85929b7701941374db7984a325464980590df700c437d87bc9b5b11a46d1c0310f7a12bc682c7210eb902b66df80ac8ef334141908779000a316462381731a16366662a805d1a1f142420e87690f12161c29a4d0b86721a2c62f47798ef234160c981a68ef334143bc4d07835e326256acd0b13051de600287a31a0e2b5403287791a1b1e6c08b477986421de40028d0b835e161c64c4ad59be2341c19080051a1207fc6488ce115aa3392684cc8d197e330c56ac5870a122b5267dc19719f51efe34b87be9a0f0c84033878b19f634160c881a699f7334c0ff8ce299e7317c3468c5099c706bc6464cd3835e3242660c305060e327a3e2c06302d50c863e2806304d60c823d7c7af19c1325e65f81fb19a11f163e28321007a00e40c687b309f91f16190800d00c605ac031878b000a0c8401b818d010632146f887a30f8932160c5818d0f231e446724c75984e11a465e4c6f99be11a46154c579b5e14a2618c38503512fde22d84a286430e241904b638fa21ae23c9c72109690c863c98063000a0c84047809101d2062c6288ce519c225a602c85871c421f4670984b48f8b161c4c143218f26018c19087c5031602423e2cce50f7f1a2c67647bd88d237d23ddc5bd06e11ece2ab855d093d1ec61ea83328f5f083466847a7816200923d2c3af03551e8e07a80f918411e4e031800507121e4c3cf878b094237c42e681e90c4a1e841068cd48f43161c56d479f83fe083465c479b894209be13787998b9a07a23c9c063011e04340488187034d1e460ff8cc28a9716142a5478d8d1a336a3c5c5d3081903fe07a80ff189d1dee07a89688ef337c44c147738d1a344238cc17b0e311dc62e88e288ed7172473e476383063a9a3b0c3a31c951ac62ec86b080ab0ffc02a4245806e0912096c06102591d6e1fc8e708eaf0f7472946bd8d361af23a6c69f1bdd15462a884748d5f1a6c357440987ee10220efc1c103bd1b0e34e86c28d931a7436446c58d3a1b123a4c69b1b451aae34d86aa8d5b1a6c35646c78d3a1b1a3a1c7570e851c4e3cd87128e8f1e6c3cc473b8f361dca37fc74d0dfd1c063c987008e731ec43b847338f761ce2392c7bb0e491c0e3e287028df31f1437c45558fa21552391c7d10e7513863d784e0858f1ebc16347218f661de2386c7bf0e19001e3de80068b371e9c2cd471b8f4a166a38bc7a30b351c563d0859a8aab1e2c2aa47138f221552381c78d0aa913863bd84e086ff1d241bf46f98e8e0dfa163c733058d001e37c80068e031c0400346ff8e06001a36ac0591c411b4e29b8e608673100419c46cf838a390a35fc1c71c2d1aee3508e568d73017c710466b87a231ba2f0c6a118e917560378de884430724110451f8d421b3a28dc6a10da511f635086d483d3071c0f441e7838e079a0ecc1c503b1075e0e281d683a707140e941d5838a07520f2c1c703c910c635285e0883f1a7c35d44178d3e1ae2206c40108610b460e582d083a307140e8440b8d3e1afa1b8c3ff082d05f6037817c865f160c6f543218b9e3b22159c3d71b3109de0398dc283d70ffc6e9415980b2017c626405588f6105a015c0250b5607a2002c2b302b233ec015805f1982071c02c8c57000a0154031827703d6022c06d80e103d207942d58165004907ae0f5815904ee001401e8539088909de159815919f600ac02f8cc100aa05b4191827683d70acc0ac8cfb0056017c660800500aa018c0f58ce3064639a4048431b89c61482159c15919f600ac02f8cc100aa00140c5827783d6338a122c10d011505660028055048a056468282670a3634343468ce300c6062c048826b801a05aa134c18b0dfd0916002843b1a0a056602a86970d161a446718d0d1a16047e28f8de080ab01546718005192e056402e811f19f508f603281c704da07a20acc02b000a0154671811f823e0acc682411f80aa3b7a02dc6250c8d0156002805b00ca325c1228d0500aa00ac08f843b065d015600282451a0a065c02d8065038e325c02e805519f6315c2e9843b1d75047e00282451a0a065c02d8065038e325c01584010ba636b421d81e906063b0c04880930862095475c8c85006e03a42828c57023e30c40ac80970e3608f406b4245800a016c35b8ee2847b1ebc38a405b992e330412283211a0a05fc660831b192e3304122805b190a09ac19082691a0904b6083808a80b7016c0158005047a10d4679811f04e200cc3af87af0e2e04b2135c05b0056001411e843519e6019c0c88089190a09c43b0875f0f261ebc39087171d4e30c40d78c57084609ac02d81c11d2509ae1908d0500b600ac181830b1a1a173c13586911a1508f618d800504ee))) (q (ReplayFast.packedGroup 6 0x119c3448ce719d61ac4250471182fa1e8237fc78d19991bf637e8ce50d1a34440be8d068dfb1efc0be869719a51bee04c8419000e152e032879a895f1064250426b8b4e180a122c5070b0e1e8a04cc007015a026412284af080e09ac5b084450a96065c35b8d010d1233fc68182f1894204bc17883e706e5152e14487ae896b177c190c09d044109ae00380ad087608346728ed71a0d0916003824504d61a2c35b8d00848b001c34b868b035e091476b86b7193d09163df8edb1921026600280f5015a0264257800700ca001419084b519a209141098c2e896b019421d8cd5048a084c61943218132001c03283210f363342190c0ad000e10ec683818b02fa1dcc6724099800a03d400380990d2e1a2c66686b719b5026604c800700ca091413784a1000a02b40038587086a12d43bb8daf0d2e1a2c3bc8c6f06721adc61a4213867211a408e4099800a02642c38001096a1ddc6d785290ef10266002800700ca09bc2c384a1015a022400380650a5a076c03a80050ba607a412a8df1096a26643ba82a705461c444bb894b01ae0e6c04c8097045a1cac39286970425056634b8ccc80af14cc2978a10800f015c62680070641015e0ac800500ae02b407a854b00b238843b287671b5e1c8425a85871986110465e8529006631f467b8ce28a9707ec0568159000e015c2a58cd50882333c0d7879f00c61ae43b28daf04e238e463f454b9936056218fc0f5190505660568159197e10ec37d81af0f79056600380ad02b2325c21d8dee82b3001c56a8159000e325c00381fb0d161a4466d8de119b1015e00280f500ae016471087670e42323464286fe80af0c7c0568cbf00ae10ec21a86fb197a062c3c9431f82b2062c18f8c9b0dfd0c7e0ac8197000e37bc0ac818b000e1e4c61081fb199d05666e98007800e3134056800502b2316421d844118aa314c685854b063e1bf435c431f821a117c2338171048e316a0bac68d0d26317c62e817518c1056600380050a5a161c5b18c5502b21a5c6288c23063e311c284817f141e16641f589ef06e606e449c810d0f490c7e34b8c510d16317c18f8c60984705cc0c58c470a1233025b1c0ad086a1a5c345869118a2317c62e8c6107d6173c32781750cfe160c251855d16c60dcc17b82f103512d8e296819109f91e8e6f889908dfb1d946d784088df730b4661426b8d2e3382003c26b000e1bec37f8ce31a0e001407a80ad0882001435c87651b5e308c19c86fd021a309237ec0ad000a1ae43b28daf083201643b38e6b0882308c0ff8cd3035e36dc37e800301ae095412d8c9d19f2328237ec6fd0f23119c6fa46ff99f6341a37dc00704d602b4683843b1a11047668284b0800f09ac056800500c63214122800700b21bfc08e86fb184d0476203800507f2018c12286b90eca1db4210811c8dff1bfc661844119791bfe02c83f900c609140e086b90eca1db421086ff0882047237fc6ff0f21001e0038057997e10ec6614007895e321403181c100ae001c21d8c86800f015c0e08007186512be257843b192912be67e843519e909ae5b1877904d61e4c00280ad0a5a101c2228067048a1e8c2578c25835e30923c9c00501ea1a5c0028587096a1ddc6d782710f2606446694793835e31ea135c0ad0a5a2d8c3bc8407088a019c002879318ea015c0e08245080e09ac34b868b000e33cc61a831f186d1e4e5b18779000a062c0c380f50b0e1a5c64082710f261d725b1cb6319c6326e00286b90ece1c8407a8c8d800a12d42c3800496c72d8c64686970d1632ec664831f199532360028063048a1e8c35c87670e42320e2c384b496c700140c580f50b0e2d8c616c69719751de605687791842308e0d78c92984302b421a868b0d2232346804779829a308421a86970d161a443bc8cde98431a5c3458ce11a02340c0c5831f864e0c7a135c06304d5152e2a58c208dfb04346498c9b1bea091c22f8170823b36bc02b81c102d605b471c811d0606077c06986fd190630b40198c2299070ce40178c8299f30fac31c82b8990f001c61746ff80c6062c1228c33012e05ac71c811d190e00bc37f4cf780c638e263ac245184e03bc2c38cbd184e31d46d144af867211a43ae87210b0e12ba003c3f7012e0ce401880070eb109ae135808a99e703a4086858718df30ac6378da2800f001c08e816a99e315ec3064c95888233c2646ccff1a0605d42504c458a6614bc49c47bd991a330c3458691199237846634779992633e46f08cf68a973a4419c43379d020ce2056c0ad00ca0cdc0498091006e1e2c686413b827604a219cc0310f7905d63278318815b02b46268175064307ec6274175815a31341908c47066e001419c8c55012603a40868c210d721d9c390877902ea05fc6228c590a9612bc23484f518a51de64fd850918b2152c25a433980ce0ce462f868d18a2091476181a6815b0c8405681af0f3d02b60d783370126043407480ad0642001464a8c8d184a016435c80970ece39ac39080d704b632743bc81b709691de625889ff08d618d464d40ad866e0c840028067012602440748027007a00dc0d78c93184a025c23480ac866f1de419b819719e6343c0868d989bb70ea41f64d9998a208346274d0f866e33cc3bc80371bb63134685c19703fe3142679c3370ef20c846794d09835e3252679c197006e33ec6ed810d0f43) (q (ReplayFast.packedGroup 6 0x5d63a28727046504be2e2804903a903de32882d081d701142e182f903ad02ae2ef822080f70bd40eb405580860152017c493092d00a617981d6804f0b2419a400b8052009c004800b005e30741008211041e082469a8d4f1a8e345402480450082356c6448c4300f6358c02980ab19660c8c0f2825504da31e404b80eb1d4502ae0178c1d02ee035c07b8d6b18f209b408580e680f700bc60e82111a9e080469a859f1dae31e4659804d01d605dc03d8c570e1500a60ba8c43005e3074097807900522f6c1008211041e082469a8d4f1a8e345411c807300de01ac6b18cb318f205dc04b86d519121d94179870d03a2088c0554239847e3bbc2ce81d703aa0b9411c8265072a0c740f2412f805e30745ed812f1ac60804108820f041234d46a78d471a2a01cc2e98eef047f08fc17681d08b3f01b40178c1d0402083c69a8d4704da09a62e981e8825f00bc60e8bdb01ee31e41008211041e082469a8d4f1a8e3454035826d03ca07a418b831d0b3a075c0ea82ed04720e5207bc02901d604ba06bc053005203dc06b8e20825f01340974175805e30740ba82091a2905d60178c1d04d2353c0ba82011a6909a60178211183905d60178c1d17b605d41078d4682eb05d412081d51ca216742cf82e51dde099400981e704420c741ca412f8daa035e708807a805f2f6c0178d4701ae1c946a7819704d200dc384843b088608140fd8d151a6a01940458101025e05d617681748e1309a401b80d70e4a353c0cb802f1a8e024403281fb1a691bfe0cb86fe84d31c2465980d70e4a353c0cb875f1ad6110c049810904d11d7e01784a901ae1c946a781970ebe00f42208e148ebf00bc6a38c4301f6084c6ad47099886035c0178d470e12356c3af84431ad603ec109411d823a0ce23afc0d7005e351c1c4803b040a3452392c02f041a351a2a5c5c303ad0cde0ae81288657138c719431f8aae164a124c063011508f6031808e82eb09240e840ff8a12107206bcd73005e351c106820501fd01662e281d6805f05d469a8065047a31e419b8d6300b21b543b287671b5e39ac390854b1886025c0178d6b01de035c12a81e90b3a0ce42588d5b08be00f41b88441063e35ca017c1751a6a019408987251ab60cac644854b188600bc11e8c79066e358c36a8c570ec91c9601e843f011d152e11e8c7902ea34d419b8d630daa1d946d780650656322401b810d011e152c21f82711ab5152e19b823d02ea152c69a433782ea34d4032823d18f23ab43928c43006e0434047843b1ae61a5c6a78323066d1c9619580a7034d063612081d482eb05d41958c89031a110421d8d5b1ac60ae601982b8831b0cac0c6810d03ea069468a83b3075e1c6601d81d0831b08f463c8093031a0cde0d78cb2865700e41958d7303260cdc6b180670dff10ec0484337865635cc11e8c79066e044c0868d6b18861b543b28daf035e32cc38483391ab50cde1958d73032600e437f8d35066e024a37fc06501150cde1958d730882356c2218d6b047a31e402c8e210eca36bc19c8c43007207fc6a781f51a2a090417981d0865700e41958cb300c6061c045823d18f200e41958cb3030e0cdc6b180e9022625a46b546fb8fa21b5219bc063011603a4089810d1ad6310c2c380911ad610d46d68d5a865708f4134c1af18f108f60308107047a356c01e808f011611046b982690df63222134c6ff0256069a11ec10700c209a46a7823d011606440cb818b191235cc659832b0ebe36cc3b186ff18850cae1348d4f00c2041c11e808b032209c4644423d847a34d401d81f51a290ae67488528847b09a46a7810700c208f413685d303ca358c181832319660ae4045800b01cd0ae602e83f70322065c6448d730a121c62134c269020e01845ed82071a2a00ec37f81ff188634d411e826d0b3a174c0f281d503ae358c164823f04720e5419583cf19660ae402e84c31c420cdc6b54269820e0184049808f004e00ec01c80371a2a32246218269040e353a134c19704d235cc65987631b6a14a237fc037020e018437f808b1a2a09046c48e508e230ebc0d446ff80c2041c0fa8d3504da38d237dc6970322353a178c1011c6905d60ba8d72806b00d4294417583ea07fc07fcd151a9e0fcc3488d78815b1be439e8310800f09ec3cc4003800a02b40018175000e315421d8c5916c603fa003c175000e001420c84a11b7603fa0bec5d11bc505d600380030df605f459c817518a21adc62f868918ba0bc4630412f825e12820bac0030df605d20bec0030df605f462c819718a205d60ba84a082fb000c0be8c47015a022437d8c55000a14b42c385090f4509161b283ec82fb000c05680890df631540038005031a05f462c824518bd1bee37d800700ca000c056843b0e22311c62c817f000a161c6f886ff141d1c4676b8c6c8df7001c03280ad0112000c21d86fb188e001462c85871be2264437fc50b18be1a5c6ec8c508df7062c63645db8bb60c8235fc7770d6336bc6fa44af8ba207a204cc5570aba128a001c005000e1ac404c805900ca02b437d8441095e173435f8e8904aa0c8c71080f500b21d943b38daf1cd606bc06b8c93000614a237dc6b1000e1bec0d78c990dfb062c77a46fb800a03d44b480988d631bec056800701321bf4220800501ea016420c8e210ece1c8438886ff041a12c46768cdf19de) (ReplayFast.packedGroup 6 0x262420f840b025604c454085e30c7e18f4012807d06a204641bd80dd051a2992636c1bd18da35fc56e4c6d837a35f41d7865d15012d8e5fc820119890a1655981bb12e20a146cc8aae95cb1ccc6824ab5897e37ca52ec5e3090e135c55a428594662b9452e85e7050907662e181d895cb0e8c1cf8ab7131229ca52eca5d050b35fc55b4281850a0e2c1404ae1814e2b660a081a6950b0ebc5b14a5d956615940dd8971146635f40a08381070a0ebc0d38a73014e1d243e4872d156a2a0c5228a5c9507038431282a9050529fe2b28bdb0d7929161458a43842e08ca520c5fb08fd28f636f8a278c46289a51dc6670a35251e0a084fc833f05840cf423d8a8a251c7328141034206740d380370479289e1ec847c928f36244a34989827e26024a3cd7f128d261e0618da493030edc0d44947867a251c0568969146629cc55b8ab50cba0e8c4ad8ceb1b062aba4adc1cd0cba0e8c3e387c90e661cb468282df02560df40d380a7046a08b42f38299155e030c4b84947867a25a41df81b9145a251c57089871486137c14b8ec1185e2b9456c879f8aee1e7a4a3c1b9077e25a44ad8a41144e251c26f8ec1185e291451e85770cda1b143e987c30e9215a40a08d931475256e1df895b12ff0a5c1ef495b83720efc3a787cf12fe2a0c4ad84df0a8a3b046178593150a32cc53f497f8ea21f0c3a787cf03720efc32e874919d615344bf8d871b322b424bfcd9f12fe134c2a986d3131231b44c04d9f89be15142c98557028213fc27e81a70086170406183709b3305046c9c0c3034d360e26985451be1360632e85e719d6363c3e087c70e8a1ccc6644d798e461cd26b9cd0519a608b26b5c5d103cd358e2b387488ec3085c147876089cf139c0944d5b857a0e526a7c4bb0b25351e1d58db0815b342c0564d3580d6079268acead0941344626486d29a1f0f342bb86c69a1b15f42ca4d0b875235f2684c73305bd341e1e986dd07dd34161cf81cd06aa0b8a67ac45b014930961e882a507d92d8e09f81a495c716fc0ea4adf8dd236c256bc69d0cde0afc3ed86c4953707841b7493589ee3092132c65504c916663748596815b25a4056859915aa27fa2ccc969015a06cc5b183a9035224d4374841f0992166249accf915aa29042648ad115c2179c2b4893515c6277e3718ebe926b2b841d183cd0aee1ab43e087cf0d8a19b43698ad6815b24d456d89fd147e0ea40d98983056233e475a8acf15be15dc0568add0746179c2b486ad0f821f1c3e487cf0e661cb43b98a9b079e19441f68d05150102b61d482b11d6a2b7c1e6869d0dce107c3c9809507e206a4532833d05ee0f3c10b8a8115360e7c337814f057e02b249ac1bb0ae206dc49a89ad13fe0ea41588eb514061a741e68cf913f215946838a010dce107c3c9809507e206a44e082f7079e085c4e889df073e33d415f87da9a0f179c1d183a90d5a1f043e387c90f9e1ccc396877313be0f3c32883ed13a2341619e865d039a0b8c16f812b06fa0694681c0a7046934063a28727045d33fe2df81d299fb367c16f455389a63b02238c4710aa6162267dc1d30b8616fc2054cf98186369a67bc3d1054e0fc267ac56f0ec533ce0e682de99d7179c2b486ae99cb0edc6d84ce38ad21af266fc45308fd0dee1cd8cc10ea20f7c1bd837904660b84669c7330e5533063948737198133261be822505bd330e1bc82e0998308cc1be82e08b3313dc2cc4cbf8dca39723cfc3df0e9e1f3c63645f9875e1e7a2f8c5f90be216e265ec57318d932ce2b58c6c848b0f3c1224c858cba3212650c7cf193b15bc3b94c23855a3ad205ec3b5184502ce05e80b30049326e2ac8482993316642c9857d0ddd325e38987ca992b364c3554c938aee1dca646c1951cc932261ef8d8d0d59321e2be86db0b29321615f8c56861f076c1874c578742315a641c5c106e132060f382770c52128263ec5cd03cd31e631183d904fe01ac1414c1d8aee1d8a4b4cc1d12d231e46e489ea98f715ec263859298f31c2c6e487d08e170ecc3854c7583c2037413e4c238dca308a637c6e509be1662636c66d0d89317e45c81bd11bd316e0608c5a98bb1f043a44c5b834a0944126813d18b316fc0eb4c5785c21ccc3e386aa98ab0f4c1d386dd07e2091e6d282471b611e361d3829f0f19314e2718522989b03046d24c4783ba0c3a621c0c1034930d615f866f03ba0c3c39f87d50ee530ce2a28592985f14fc6f84c2d8a8a399260ecc1d074e35f2613c06b004930962bd8594983b25a460e89fe8b2f15ec2648596983b25a460e893503762b544fe4c238bfa36c25edc7cb0e8e16224b4c17317b630744b44c218cde0c4260ec0c11b4d2f6e0d981b7130606d44b88b6395aa26125b0c4f7083d2ce63378cb695ab1bac72e496987661c2c3e889eb036625c23e8c1b9036a24d23dfce47045d1ef61d587928f5f172433f47a38fa61f0c3a447a187a61b8c1f8479f829606a23cdcd9b0d551e6634c87050fa91e4e152878d87a20fc23bcc3d105051dd6095877a8ce719cc3624773878e1d8e33786c48ebf15e429b85948e4b1cec3e5470d8b86074a385c0c103551c2627d80470f7519461e783611b01177e02281d08b3f074c0e8859d001207a224bc1871c71124e0348d8284cb049416840ab81560e5211fc5c5087a0152003c06b000d08e63a2873505c1)))) (q (q (ReplayFast.packedGroup 6 0x8ba392c0130012033217dcec300760bea237c46f0e4a338a11ec6250479302e0ff8c0a9db7179c57445158a9e145268acd1505013b6629c84e31dab103c27e46858ba21a12769c1c9038e09fa766ce351d993b4622c832a9c8f391c3544ec385f63b0c0ea4ecf8b7e1812766c2810fa2078401242f785ee27f2765c6590f393b26271850109fe14e41774ec385f6170c17f4ebf8b06188422984bd06293aee333852a9c2f385c1ca4eb98d3e360a758c3d31d61319e10b822c81530e8c6758e47015130060ee8c6697e330041038bf09d67157c27e4eb18dc2391217bc2f713013abe20283ff0a013aa64c082f708152ffe5ff8201041232e21afc35b06be27c25ffcbf303ea2ffa753c34b06be278a601c6e70e9907de0fb8c029d4b1bb404a42878c5a0a1a550c66d1541304e60581fb182519ce3e087cf0ce53a8e01b808a9d333a541068b0a9d2b2c241088b7e9d27018c0b44e9183ba0d2c68e4e7b884615fc24e4c4b8b52312a5f6ce7b18152fae5f5820717d939a62e8806b03d1092673482489d170f2c65e4e8980c605ba633c34b18cd3a1e0a783109d0715fc1eb867d1ce539f663e8e7c9d0315a423586ac80ef01bc03b4e7d84ee34d42504e7b83ea2ff273bc39d0d5539d633e86d69ce7188436b4e719b220fd2730c3b11cc139b6333832e9cd70f5c722c6211c89399e2c1823c8bf717ec6d84e618cc6102a72fc5830c420c5272bc4230941394e3e48cea9c9b01840474e4b842e08ba722c58308f9390e29d84e31cbd38d60728ee098cf319c69a8d1c861f09fc391830e990334d46404145828a0bea6d5ce3500121a1a2f5c06f03d1051e6d585ea826f04dc0a380249c73029c5214e3382ae283a4e8c40313a138a64f18151154121a643288690b71388e48689110b71332633d8cc89c2f115422b82209c2b103c2244e118086113a6fec1a91bfa06aa52dc3bd14b5381e0358dd89bfb00fc0664def835606a401f868694b70eec52d4a73880629ca540ca811a6137ae03281e49b7f103c23f42e585ca0e52664c6770b7102a62f380a8928f151c4a34a5d8e5a290a0c6c041031902a605482328c2f185c30e85b88c3f15fc25146198c32187c2dc44e1873e332214ac29514b90a162718284848f0ed412340ff80ba03fa163c3fd09c1070e0e182c69b6f15dc6df4673878e19ca6c7c57b1b6d16462bd85909b0f019c6c34d078756341a24bc063092d33ae1d18cea82fb14740be475b80ba1d6a175c39d1b1d03de17580f695bf0eac56f478b80e61e2a367c0490d9d37a60d5895b0199378e0d481ab0136371a6f0c149035936fe1e686c48ce715cc3394db788a612ec2514db581822a126d9c6e10bc136b637b8dc48b2312ec2c84da38dce36f2613c27f0506026c6134d9f88a612ec2414315862a128a6c5c4bd04750c5671a806d09390c4e1ec86230da1049618a8379062503de09280f69b0f10e45574d8388a60caa659c58f0dd931b625c8e4c95c700647114add889a02b256dc47903d5092e020824a956301245584acf82c60672125c5bf0496075255cc0e7094d2ac61218ae2955f043c6f441d7819e127a03dc07b03ae0bcc27f4a8183ea0012134c07304d11d4e396875294e7100424e495592aa25e452ec28d129928fe022850083b301140ec4a038b5e182a500c4c5015916f622180ac887b16f421e847906e127ee2d3860a935b170c4d64039807a00e427e49f98f5637446fa402b838e00aa4e8c401094d1d361d8874c9383052c0a08368935b0bd40e949718bde17dc2dc49698b7a16ec27d45dd8d4a17742b1495b9b4a00fc4c042f989c614e427e41d985f207623e8c21d05051af61ff840308fd10a62fa85ed0b710dde2148444846f15742ac8524846308dc1bb8230850b14ec4a340778afe01dc253423d897a3a62056c6bd047a1f4405688db050a165c35e823d036a02b446d828512b61af40da823d015a236c14287d109921b4c4fd8e650a5a0efc4b489ad140227e44b8839b19c61f1c3828a3f029627446c5865d1b1e1a6414686670cda27041978a02947f08f44b486bd036a26b405688db050a0efc3e88a0113f2338c3e4872d12e2069c0d480a707020e145218a3e94030e6c26a80c31b4a06ac0d38a01075e274414b8d8f0bc6121c24184f51b7d28fe4e08a831bf928ce06f842f094125c611e89690d7a06d44d680ad11b60a142f3895b9bfa1b9450046bd815a08f446d828512d228cc4f581b312e21af455780c313d606ac1d78a7306ae399406181a703560ebc5398da5156e19741cb84f514ba256c35446bd815a08f446d828513d606cc4b88597015a28fc55c8577079a08f44f581b312e225a451988db050a2a0426f86e5156e15a435e87c10f9e1b1433686d315612a06056823d1bf928fe056823d11b60a1451f86df1bf928fe056823d11b60a144f581b30b2e25c24fec3b7083d236e0db81bd13d50a1655981b513f908f60568969047a0a140de81b91306236c56c8a3f077e362454083510cae0e6c0618acf15b62b744c0812b052e341439b8c5f8ea20f7a56dc39b0bce0a5c6c7437b86a20dea46dc285037a317c46d8ada94cb160c28d48db837a28fc56c8d7d037a06e44c180a701862b3c05880bb18da236c56e85e7073633ac3e4872d148629941c083851505290e1cd828d1485236e46d83b71302) (q (ReplayFast.packedGroup 6 0x3d6e3338f87087a3d5a5a9cf8f1eb63e22022cbb304e22d4a014c04500513e4621e8bd29f1f1a247c6ceb317a53e2e5cd821116293d6e21e86671eb63d5a7c4ccb31f0f1a245f24cb38d3e1a846594f858d122f4a759c0eb1d653dfe1c983871efd3e0e2b08481049611fa7c0c9331c5624ec0da89769eff043c08982509ef73dec0f54f7d847e04ba7bdc56115623b1c2414f6b8d461a845d48f791ed62ec27bcc68d0d122e4c21e8bae947f1a2458c464d960e07ec584459b8d262e5a28cc5c30b7e0fdc2468519009601c40398067160a2c1c5898b1516322c042458b170bae096c2cd8f711635166e0e0864d0616166c21081de8a33170c203855f147e1674206848d0b8616fc6c38b13163214643448b1a9b0f10041c98561070e071478f8d870122044c0528251004a04cc0e84f778c6e2f027bac8b909ba1fba7b9cb9f0d222e62016c02d0f213ce635286a308023ce279ec4f51e793dbe35186a10ba219fa5bdcf6f16e610f45bc8f710d122dea7b8c6a30d423daa7b7c4010d4a15842ad81c50d162dec32985c30d222de27b6c43d16313dae2e785190cfd3da65d7869117513d9e3488bb6977f2ef43448bbe97c31a245f0423f80920e4c1c3823e887b1a8c34f843c9c671a8c34f8bbf0d122ef421ec2f51c6508fe11f843d04a13d963368be69ec701041208f6182061a1a767c6411d9d3d7e35285610ab62ec45d284010ca53d76346800a9eb71a7c3508cb31e9937d62368df49d9f1a9434f82431d9d22de2458b16915322dc33688a89eb32f2c3468b969eaf2e8c3468be69e8b3d145cc4f498abe3d227aac43b01593d4e34b8bb69ea32e5402f8b6a9e9f10e40564f4d8d1a1a2c5cc4f4b8d4a1a8c0e283ff0b8a16e27a4c5c309f53d1e34b868b17413d163468bd48d7f1afc7a1c1fb16751afe6ff81fb0daa2dba25bc4670d7e12da74ec3ab1d390bb603282ec9e83267c2f3898e9e1b0ea40d2454b85ea152a763c241025d27e6236803113f23b1a780cf01151939360e683531999129e72684a69d3b1ba420f4e7787561ba41f84d81898237c26adc7b91ced34ee1d586e70bf534a61ec86d09a430d443cf46018c0219842054d1f879a32f2660c3cd03612fae5f58f0c98b70f146ad4c278746360260aced3184d2b5e1cf8cc0878f0f1c56b4c0f8766316a388c2f30e210b2e2bf8e9c826704cc165420b981e07cc69041f783ee34a40fc8c1483ef082c0fb4c0d981a347c0fe8d3a9e7f13d423f4f3d89e60bfa79dc55b0ac2128a291c57f0a453ce62e985b89e6f010c1b84c5f8d5a1f0c1e08c5e9e6b16742064c0583de080c6024f29838a3ca2799c54708993cc65ff82e516123a661008b689d2b3a6474a4f2f88023cb62ad8561093904ee272813a9d33083c74c4f2b826e06a2794c1c9049d3c9e2df860a9e4b369404d8de887630ec47544cb18ce232c2501c1b7128116862d08a02866f07b429042cb89ca0cda05fc0bf004904ee165813a9e4716942d9860a866f0b2c19b49fb8b3a27ea257c06b095d32064b4860a895f160c64084af07ae1b5a74ece9d09393c7e03382ed8076023a172c2ed05c92fc67908f1f03ea08245f84f21842207fc5f84f1f97ea080465d4f1d87360e744374f1b818606aa738c7c319c5311e1e18c469267161471581b7037a24ca6bcc56d0a2130061458c009ab715d40ab81b08f3f0f043cf45db8bb62a32486cd7905c1176e2ed8dc50b06178431386290f260f4c28d86a1121a29ac1d48e7119f2370457c8ae905120aac1d08f01149e3b6c10b822f0e5a1f2432e8cea8f273c144cc45158a2a1d222edca8d15f61a741d48f05133233e43c983cd14d6176c55282bf1ab6030415581a51b820e2c1268c5984a2011462c4d5b9e02293c1cf828b042e34042f18ce51db5176e1d48f0513321e4c5358cf9079e0fc414482ab1e02293c714839f042e3c6c34f8ce51b4a178c2ed8d5b1a013c6e76d86091a2d3c661b78094986b0cfc61a4f179ca2121a78acc77083d3c4e0f1862b05011c363868d529df33a1c15f8ef90e793b966cd86ac9dc70afc77c4e299ca2177c0d24317872a0c5c13e40ab815638a2719c5c30cc92b8e7798ae30b7102ae0a78e328037006c16680aa9d133b94771400d801a3a22788c03b01153c3e2c0847c95c72b8c00f80e697d708445f54f0d98a208245f54f0b8702107a784c14d036137ae0f28deb00de06620bac39f02e93bfe0dc8ac69ddf3bbc671413d827a3bfa782cf0503722b126c6cd8d1c053c1e2fc89d49e0b342c7174f038402349a6f0c3b3018e3782780c1cd149d3bfe06481a69dfb0e7435646538b9e194a77dc66f1d0d3be610b839f0df13ba62b487489d0f0afc1a08e868d5f0e843574da19b4217647744edb95f23b6c5274ef7876a0e5277ac5bf0c053bce00e801701cd3bc61a083109ddf366c64943479dde0d1c53b4eef86a20d0c54b408d88720232776c5fd0dce351a12fc37d057a097a774c59d0c5d3b9e33881249a1319f4197437f9a120dfa772c35106ae27c273ac3d71ce93b8e53b835d13a90d1e1a38a7086670afc54b425f8666076c12f4ee1857e1f4c3ea87370e7e1c14170831102f61a6202cc7a3192500560248058801b003400a808a8a9701042a54af5880a0ffc27d4aa195ea2a845544af58cde19c457a4edf87a20a9c6d14ec38736) (ReplayFast.packedGroup 6 0x156c0e282f306321a4412b86531ee22d4c5b9820103ae3daa18ccb1917c608045a98b7885e710f47c3868b0c863e4212bcbd505da2f9a109c18d008a2c3c106820116de2d4c719420d84222e520c6c0451e9e2e0c089818d08862edc10686971729083602283f30d222ef20c6c03b0c1e15842ad84a6825b023c05785e3025a063401d806708723c7c0848f7f1b0e3cd40ea418d831a083c586418d811e04b405789f9031a083c57f854b16321a2458d81fb1dba2c1a0ebcb13086e14620c6c2891d29051e12a825704d22c1a096c045041a07ec1078b9516de051c58740af808a02bc5dc8ecf170604b4587817d841a07ec5ca8b6f028f1adc1f98bbe825b3b3c07dc20f170502be0578ecf01f63b3c1768bdc81f72f3c3488eb317b102be1c9838d015e03ec5b482011e9e3e5207dc1fb041e3d3c58340ef9ef23d7a076c393071a02be6e78268811f01145da808f008a2ed420086a50ac2156c0e285c30ca610f47ac40978d4a1a7c793408f97921a243488bcb1ee22f0a022c17d1f061d9c0228419011e2f2405780971eb6177c179859a815f2d2c057409784461d9c0be8045178a025c5e385d701da2cb423681470a5103b6022817d08323e0c3b3808f01da2f2204bc04502fa10647c18767011e2f2404b8b2d01db0904057cb85041e08340fd8b11172e2dc435b8e08812f01140be8bc504461d9c20c83930ac20e1c2ad80a7006211b429482510eba20ac3878b71040207fc5888b97025a2d0c04b80ed015d023e2b0855b0b8603bc5c28b4b031a2f14596846d0a521d743d480fb04463a5c5e3882b16e208040ff808e81f7170c0ea89ad00762e5c1088b1081df083c106808f96220fcc5cb4045808a2c143b3808f08d2084a022cb050ece023c233846901de05f47c184190ac2156c5a5863910562cc45ba82411ec607fc7288b4517360bcc02286d481df05f47c184190ac2156c5a08b3101f6084a047c0ef02fa3e0c20c808f15a21114224803b1606018408385470115023e0be8b050ece10643b8808f023b0ce43ae872101f212c2077cb0502fa3e0c07781d704962d2c08e808f163d075e58281d70c7203bc109c17d083215842ad849f011f05f420c80070426010418c8b69041e0834583808f16d50c66020817d083208040fd81ff16122dfc047c0610202023c7884213964a07ec59141d781de2c140be8f83083215842ad864b105604740eb8f63164608040ff8aff025a2c9a0ebcb3b163e07fc1208b3f0e22394208ec4190ac2156c0eb40fb808209047b0849e81df2c143b3817d042603ec08e864b0ab6158420c817d160a20ac3b380ef06721d646ff86a30d422df470e850506321ebc7ab431982fa10645a4812d1639047607786a30c722e2459e8529000e1d645b48dff040207fc70e8b0916fe14141f983191c1d03ee3b380fb0239084e582863102fa3e0c5a58b0516ae2df40fd8b9081df03bc1094b8f9e862cf25abc41916ab15842ad882a8d7f090435f8d8903a12d06352869f1de92c1620c817d1e592c0e0be84190ee315846c2476782fa2e9c7c18b0316821b543b387210ee22e045a58bab1ef22ec45a78b29031a170c5d7869317262c145a98b0d04022db25a7c46b01de12c25a5c6a50d3e16fc121860a960b0e1c1f98f69032e1afc0d54771841a083c0fd8b93161a2db4032877096072c0c5c0820d041e07ec5c98b0d16da01843b8cdd90ee12c0e0be8419160a2e4c0ff8b02960b05f420c812d161a0804581cb6d000e3cb2096c03b00c2041c096808f811e065c222482b800e127a3b8cf7917611d9670c8f2c8d7f090408681708a5300c46fa42b98d220ae20bec17d0a5a3acc0be852d0897157c27d42b98d2e2e7a0bec2b902fa112c3498b98889705f415c844b0572163c1c3838d0d3e1a8437686830c860fb2225c69317450bb63218cb282fb3e3415c844b01d60ae4176817917422e4c5a680330a521d646ff86bf02fa3dbc5ab850500ba107235fc419071a1a841c88f5116d610741008505161616a47c9833082f308440ff81790b7a2c1a0bcc0eb0b861a9435181c50b7a2c6c581817d0ba23dbc58285b90a7214ec0bc882a88972e7c10881ff041a2c645bc8f9717190ae615c82ed089616f458d8be71966190c1078b8e8c7b06ec49f444b85721d945a98419169e2db42258b4b04e21d645be863d0c8618dc5ba8b6916ee27e410786bf16462c1c08284431d09112e5a78b5300520bcc0ca85df0ee216fc2258643160e083c5b44b538d461a842e883250d012d3e5a78643040207ec2de8b08969f10f42af87710a011d9615c86a30d4232cc3b88b4f0cfe1a04282851d064a1d945b68b4b16aa09c402e8dcc969f0ae465985d116fa0ae465987710ecb0ae4659805f1c4201163b28daf00891dc601482f3032a177c2df836f064a2c74225c4431efe024a15cc2ed08321a8c2ad86a10abe2ea45ea82b9169e00a42ce867f1c4e1a0215cc4190d46157c350855b0ee20ae45b942ed88320bb40568b531f0a112a5a9c0ad05da10f42218a3f16a60bb421e8f4c9eb7157c2804f4d841e1a247ad864317190bb67a68f7916a61a347ad863d0c8618dc5cd8b7f1d2a2e744fc81fb08862c9c5b5810f05d93e5e221811305d93e463448cb31f213e161f98f849f2b2c547678b089f2700ec2218388963b2c747c4c20116f9))) (q (ReplayFast.packedGroup 6 0x1d203dc02d002a00a417a8045097607ac03ac43f1e961a5c5858f470ba208045b540498d2e2e8a022c04509760122022c02d006604bc0228049805200cc016801505ea2e640f5843f04222c4a022c393070e11ec23c825117ae00ee34f86a10c861bb2014c02d006600ec2e280290abe13fa01dc0331ee600cc34982b917a500ce019802d002a0e1c1c88f3c806700c40168f4b002a0bd401985d11c1600b47be82ed1e9600cc2e88be7005a0bcc7be4033811e00b4018812f047e2e140fd8b70806300b400a812f00920e1c1c884a9006200cc22084f309ea07ac7bd82ff032e02440498061018a045a019c02d1e9600cc2e784a900e900ce0198f471e8a00ce018802d0b8a157c1f98044806303ac016803b006600c45dc8ab101f500c604b84a9005a00c47bd843300f500c6016801501d607142e28f39006103ae0168015012e0bd401d80eb161d025e74a803b006600b42e283ff0d4a15842ad81c515622ee45cd86531eb900ee019802d00762ac458a8f8b005a2ac401985c500522d447638b310302035a01dc41909521a9401683ff0d4617143b2864d005a00c400a4033895200b47a585c50ac2156c0e28033011e00ec58480ed093a173404b403b805a04bc2f18393070e023c12884a9007603bc0168f4b0ac2156c24f862b00c20bc201dc02d025e178c1c98387011e094401d80ef805a04bc21a8f1f018a07aa047c02d002a3b1c3d240758b923cb2019c03300ea178c254808f005a17142b0855f03d63dec2418e950a960112047c03300ea12a40168f4b084a113203dc02d0b8a01242af807a808b00a427f4033805a3d2c34f86a1006601142e6808f0a861bb47c4403180ea0e4c1c680311d29023e01680450b8a0ffc35181c50c2d01160168033086600ee2548f2c806701d42f184a9005a3d2c00a85c5025e0e4c2b08387071a0e440e281eb1ef6120c79f84f3018a0bfc0198f390b96191c01d8f30806712a40198f2c807703f44c24033870e00b42798015072215842f184a903d63cfc17f8f7b00ea3d2c1c9838d0b9a00c61078f30805b023c254802d006609a403980f9038a00b40198f390b863ab40188075041e2e3474a83251c1900ce0168031040208445bd8b6a805b00c404784a91f0601140168bb9169603ea016c045174a023c254803100ea11241fb8f830ac2156c34f8467005a2b4c46b8759042208045ca8b6f087a20ac5de8bbb0bae3b2a018c08f008a00c45d28b0f01de2ee42338033023a2caa019c0330076023c2548f830d7d00ce0228b830066023c2548f2d011e12a45aa40ef808a023c2548f83169605f45c1403383f62dba018c08f09523e0c0e2803100662c542df8b4b01db3ce4326409783f62c1a019cf550802023c2548f830d46071475980330d221a2c5ec8be31682025c2e785f08067100435285610ab607145e78bd30b7e1a243298bd4806300cc0768031175a3d540e286a30d4a10042e585b90b863da2018c03b071a0e440188ead01ea03ba07cc26f04da3cea07ac0670876099c0488389032e0cd2077c1c500623d2479c40318076100435286a3038a00c407785cb0b72170c07a8b7901f21a445b940f980ce157c21d8ec50a0103d603381fb03fe2e345bf86910dfe2e1a077cb7703f62e2a018c08f08ce00ec0778b77025a2f440188bd1011e12a47c1855b0b26161c4c680f501f22d1c7b18b32806303a40868b330062161c25b412d80ce10ec04881ff032e2e72077c1c50d461a9420085cb0b72170c7aa844a81db00cc20086a50d46071458b85cb0b72170c075cb190d121a4458d8f71162500ce04785d700662c3423380eb161203b457f83390eb21d743d487210bd22d3c58080ef160e09b413440ef961a0fdc0e081ff0f3a2c2c32c8f6c81db023c30784a91f063d8c79d40eb811e00cc58684670c1e178c2548f8307260e3414481470c8e29a4096827f1d2a01b46ec843d147e2c6a019c08f0c1e178c20084a91f060e1c0e2803b00ce03ac144864701da119c4fc8ad1087604b40778033165e170c3488b34825b0a243078393071a0a0c1348a6904b22e3a076c28900ce183c2008393070e0e3407680ef050609a40fd8b6c81df040404d808b004a04c40d440ed8512178c1c9838704a22ca42358229149103ae047860f09523e0c075859d0b8603bc07680670ac23c7c20681070c3d03b607585c30abe03b2077c60f0bc612a42af8b810c8e119c56880ed887613ea075c03b011e183c2f1840109523e0c35286a3038a16e40ea803304822e043238467084a2b42019c045038a03bc01d81d50446156c20081c50d4a15843298067011e119c74b87ab1ba20ce43c88b3700661a2c7c78b21015f10ec762408f815e023c075804501da04b45878b950b7a3d4a076c0ed025b3d3c45b40ed887a01145878bbd0b7a3d9a075c0af011e01140758bbb025a10f4076844a825b011410640ed9eee32cc5e040eb815e023c075843d09162f7c076820116ed03b6756832517c103ae057808f091608445ce40af811e04b40768213031a02bc0bc81d71b5e095c1088b93173e09c40758b4c84af023c057812d042603b40c6817903ae36bc3498e8d1725075e2eb87ad040208440eb8b6a82f32c2c349868d0d2e2c640bc8b1281db084c0c680ec83af184c13440ed83ae2c240768e9883af10f420086a50ac2) (q (ReplayFast.packedGroup 6 0x1540e0824b006104be0da812f00aa0704024860f109a343c3e987c3045203e43f04229845204bc02a81c10116137c385826f1022338c41841478af6051a114c055038200c40458229076e1b945b081a8845304bc46981b5108d04be02a8229038104b6097812c8497150c45c42298a8a00c20fcccbb199a07e45fa40fd83ea3472047c1070005015602a82ff1a160c0402ac0fd011e08a417980550ade092c307840107fe343c3ec87470b1202b42968444811f023c04581f70631023e07e808f1afe08a2047c08b05e601542b7860f1a1e1f643a38589015a14b404742f385fa02b418e80550116183c68781b70fa61f0c1798547011d0bce18c81f70e160bcc42342fd81fa0bf40db8d0b10610c7607e838905071fc425588d880ab0a0c045805507fe10140db894710990a0e045805511d1092e125808b037606f47ba424b8506022c31d863704960d9c04a42838506092e125808a85eb33740fd8cca8507022c319863719ca168c2da866504f30ffc20281410a01092e265830081fb03f4045840307fe09e423f84810c6218d46a182050496001213cc4bd011503f620183ff095211fc04585ff0bc612a407e8055050609e40dd880a84f309e417a87d30f86159c35683a1074621546c4830085eb183c68742e99dca343a168c6dd1b7909ee6b680ed81da248213cc1bb100d022e17a808a81df27f427b89808117022c1c8831d01de09bc13c8545038109e668582fe84df100c1ff826e81df100c1ff826f01de051c2bd80f586020702045c5ab0b6218bc1c8831d08020064008840307fe03d42bd849f01c202b42a4808b0891077e454866f0ce2242a0c6c015049d03d60e085ab0b6218bc1c880f5066a077c0c6827387a20a946e0418d838210041ff80ad031a0c620efc2d10dd903d616881c10b6216ac3178391063a183c37681df1ae203d413c82731a6607ec6a141df8802357c12a85ab080616d433f86810a0a15fc28e83030836127c657876d04f6017421081df1a6503d65e682290a5a168c20185b50d121a346b78d4d0cca13ac174856b075a03d42c442d1863a0b44173c5b10b460edc62689810c0e13dc20542d18b5616c431781470af6070424d869f004616d400f83b7130237f410c83ef0dea0f4414f866b062e0e5417382d087df1e3417f43918722130447043918382280424785ab0b6218bc18e839107a20c041d483f307de06540d443f3828e1bb21c8c1c114020bfa07ac7950f2e1f3c3e18d0f01ea24a21c3c01507260e1c14f824e863b00c40e080ad063a13141c4c301067310141ff894685ff06f417f431d863a02b219ac803095623d218ec40107fe111218cc1b7037a209a180c1bb036e1f8217fc1bb0fdd0bf60de88be85e7338c408423f87b208fa02ac1bd0b06188402a8db3117108a62b3856511f107de37389fd0cae33942fe8d3b076e007c4c0802d1bd204ac1588da3012a3ad41dc83cf067a0bdc27b81f710ba21ec47488a5111a0e7c10b869d057e08e20fbc08f06dd07060e088cb1a1607044658229122e20ec2fc889903ee1f1c3a4856911e233e417941f78452245c0e088cb0bf2226441d83570cba0bfc57a852d03ee0bf4370891d0e0a1a6433689010a72237a17fc5a30b6a17e433242fd845207dc37682f58d423af2179c1b30ffd08a60fb81c111961b9c48841f7907607044658019002224440fb82b10ffe022c03c85ab0382232c1d48cf7003207a400882ad0b4607545f641f7922220ec0e088cb075216ac01180190b6a0fc475a83cf123a1a0445781690cde053c65b41c1838217e444c41eb9e3631340fb41c184520f740da883b028207040f5422985e60b4c2d185b507fe10143ff81bf1076050411442f3876e35f40da883a85e327f431f840a85730edc67285fb05710bb61da85fd082d0b6e0e6829719990ae62fe8de88507100c1ff84d704df030c240426d81861e9212bc6dd0bb509062fe8d46847f188c14142298cca1402109c3b70cc9083606181ac83ef181c67241eb87fe101427e41d7876e06b20e0c9810bf2232c48b85b10b56168c20085b507fe226433283510cba07040cb88df1c46137422441c188020ffc6a986f711be13740c6c089089105f666c8cc703f22fea0bcc39d1929051e34f8d90825f36441c88387002a2bd409781791d5e00545b3819517460b6c0568541028d05e6180819505f904be57a83ff080a14040a5812f028e14e444641478d4222842d585b50cfe3d94448412f802a2d9c1ff8bb308022f0435085ab004600642da82db174604bc29c80350cfe1d645f38dff0eb62d640b783230d722df2097c69f0cba2392096c403080a2f942b1411d98e21622047c40107fe137404740fd88060ffc52040fb897637c207cc1b9104d03d647e8ce310e503be2d885a31bee1af2076c8f50bce21b2018c40107fe00c426080ac81d70e9c61140c58b02158a050c57b14e5025e28b807a81270a94328408f8112111a02ac4010806130c02a407b8b5616d4366867e80eb16346c840558c421272024c6a10afa3642022c1f7181900ee01b8e1080670c740504031888a02b2016c3a919ed00a604a83ed07561bb200ac033006200a45e1802d002a1a5c5cb82f50d222f22014c02d002a17140978393070e00a417a804500f601d456d805504a200ec0244075805a00a4022801505ea) (ReplayFast.packedGroup 6 0x16b434086570702107c1e983cf07a2195c74e838d0dce0f8c49188b10ade071444d866f073e0d0c1e38d3d044a33b21c6c919115621fc2788894801710f4233800b1e46342c67c84590366128a005c4b107a60f3c1e8838d0016134c27d84a689a71bac26985911b3e337c2bd84e9065913ee0db8d0b08b1002e2db85ad0d0213ec28b85e70016197444f866f110d145e32e888e89f7249444e88b3110613c61cf8577042e0f1a275c4cf1b7d10f621e84c1838e071407c8b5d03ea2da207cc1c701f1080e101886a8977136c3064203923e179c479417d8b4a16dc33281c7038a119c0be82031a4607cc60841fb838e07140fd8cd885eb071c0e282f483f707ec66344b78392072c1d383948963226c32e891e894f225432e89128947201432e87e68407080c0f78c08893706cc400449387660332247c5b30b4a032c1d986031e51122e14d886a88ff071c0e587b088f7071c0e2803488f3003c00e80bd0bf6033223bc33f069e228a236c69f076e365a233c8510cba21ba22cc8170cba210a226c63f1c89112e1e7843d8752365a218c2bf1de110a62f6842908fa15646d88385086110a61c08db084eb09d46f344258c461b5a210c99d0cde25b21c9cf41129904be00a8393025e0934318824a883715fc2118c6c882f055c1a18671078a1d52202c4bf0475100e30784a087e72a941f981bd153110061cc8d2087ff0a3470143f39a1627941f981b715490fce4f283f3036625ba1f9c3f30dc62ab41e686e9155633e438584c9153e28c467187c10f9e32f43698aa287e7342c4f281b3036e0fcc4b743f58632146a1f9c59715490fbe33c867503590eb621185228723086405b80e319e90e262be86e307a6146a19cc5810a3d0c2632e83511ab50c1618483051a490c1e654830719450cd678287fa8103021c0408024863b1ecc731409b895a384c7104011813600fc008431b8cc63b2473043198b9236c42ec81c0860317642e581ac85ff15e418d42fd8b06116431384a28023004424942f380223caa173c0111e2904de008813685070044766427b8022185a13cc0111c6909d60088cc884df00446f1424b80223052118c0110be1089e0088618828700440a14213802210a2105c01112e107de0088dc68167004405941df802231da0eac0110aa1070600883f4835b00442dc4025802200920c6c2a9050100f601e8067086a10346c1837082d71b940778c6e825b00540b5812d16bd05ae00a820703fe2d6a096c20703ea2daa07ece710ea103e60fd8015040a2d6a05fc6311b4102ee33284fa81231f3c6874037806e024205ac4e30a6e13ea050c1ad09fa13fc02185c108ee0dc203ac4f11be501560e682308093004405a80be8063004405d87a6802317e400885a30b6a35f41098278802300c400880490fde06d43f04049802201240d98826809300440df80f8806302840e0803100921a7c03a80fc809302840e0805500220124082c6ef0b2d015602a81c10143004418c405580aa137c05040fd81de00c200fc3cf003d03d61b08ddc81db0f4414f8d9c8023342c008404581820932008c0110089025e08e8c9c80231c2c008407b8dba178200fc361004d004603d83a9003e37f45008010811708245f6407b99f2342c022c12d01e900d66e98205040e03f2015c7490a5e2f6a011c0e1050100460568339025a07041808cf9002100661d48244802300d4470812d038200d4008828305620632008c5b10b46004430581f70c0d0046022803500f600440c688e08023168c01180190022007c152802b03aa2a0203dc8d910ba004400f80cd18821fc2022c03500aa178c02288e10dce1912022c20b006b168c0088045006a075400240358b62168c0458607006a339403d840107fe1124045804500aa21b41158227012e30f473784a0812f01ec045886d04560ffc2008449008a004400f83eb012e04340664097840e30fa03dc3ff0b62168c0458607008a100422281051b2201ec6a5868d012e002a03dc5b10b46022c303804507d608146a0403587fe100422284490b62168c0458607008a04140118019080603b40ef8d5d1ab2092c6b485470a7213ac01a807b0eb205ac0058dff0eb632b2125c6930d12352c00583eb0d6e35040fd8d3083bf16c42d1860704f5022e00f808b075237f20a3c2750065022e02280110b46075400282b100aa10040118019003e12840708da7005639bc045404588020ffc02a84a11b4e39bc0088f6104961dec1d480e1019e100c24e85831cf6051c09681c10b6216ac2d18023003216d400f826f03ee00ac33f860b0bf206dc1738245032a077c005804508ce218443e8c01114d0b9e2d885a30c1600440ea88311022205440d8847051607342f38cd684df1dec09681c105ce06dc42081951d49092e008801f019a369a0c6c0550b62168c32486470dce182a0a3c3ff0802111c02a84a11cde369a082c147020a12e40828147097a2382082c147031a04146d3420b91b221742f388e4820b004400f8105019906362ad805513a1051e02a8f2e825b01542008403006204b42c6858f093904be1c9818c825b16c42d18e5d025a051c6fc412d8b2e0ea40d48da70062004400f812f0f1a033427b86bd0b1604b2097c59700aa100400c8403003e15ec55c408b980a082a02ac08b00aa070456a812e8453366c671412f825e))))) (q (q (q (ReplayFast.packedGroup 6 0x3602096c12d1001051627d8b9b03e22dd2096c145055a1f8c1d485f90fce073409683e107d612dc6cb412d828a0ab43f182a70fca17e43f381cd038e08943f4812d089508960e381c503ba0cfc65d41458512051425187e5100a1fac1ce85a50b6e0d6c24581b5044a1f746c488090cca1e7c72187f4894705143f583bd100a0e7414485a50b6e122c0da87dd1b121f9c33284a306a215a470187f30e9e390c2a987cf0fea347c40444a3900a1f9c251847986a205e2129c1c9038a0ecc129424189c614dc2924145876e0514120848a828b051423c81aa8483051400e82408a53050c6e5446f8bce11ba196c58109c60cb4142451f8546365228ec5670cba1ee43a44519876e102a141c3d50505145e6da8c0e88ef156423b44298db210a217fc53705fd10961ec842481eb0f3c07a44fd8aee330227dc01516c913c600a8b5c896f00545b3448f86863b821bcc69b184d0c5e1ea831684bf0de412f42839da60a0a179c3af05e50b9600a82e488ff0cf479043f5878a3a1a1dac3cf1b450a4e2c0807b87560f4c03d41eb89c614e41d6407b8dba0fd403d412f8db217ea010c4e509f9002e144800b00420ed40f540218526002c23f83b3001e072401081c505120934060848f1a1612dc097878c896f1f940d98812891f0a240e481c5049a03046e48e3b0fd606d43ee412f87a204bc278447f80160a2424742938526002a1dac3b509f50a4e23f84b705220a4c3f544b783920714144804483d707240e581eb053911fe14481c503920e9c79484b70bfa17fc022828908fe145c149880510121fcc3f48569040a1bac3fd8c9d0fa61f0c2fc87490fcd145e07c844a896f0a24073848e88ff07240e586a107a60e5214ec69f1ded05f61ec8394808b0ecc022400b8512002c42c829d05221f8c435884f0016216425b8169077e21c42d681c70b6e072c0de886509be3624617885110c619fc65e87d50e7e105c42b83d5067611fc236818b02f912de0058859036a203217ac40d094108160e382f5040a07d469341eb8702039c0a285b30b4a11ec6268f1b0c0e3aa46be837281cf071c0e281eb08da0f940734335896e002a0f5c3ab028a16cc2d281ea828b200419a814501d2122a27dc5fd1e5105a60e381c902d10cd6074801d066a09063738d3b075609046fe4335828a06ec074833489e30f4425b44778aba124429042f1876e0bc21a2c47711120d14443429d853a0a6442c431d88460c720a2c1451afe0f7471d44e98a7a36020a2c3b71afa05143748e3a828b0edc6be81451c760edc23680e90b6616b400e8da707a20f4c12384791de618bc6c78de8828b27f40a289350ef5126e24d883c828b0edc0748da508f205141db8d7d104616b42db80ef0ebe321c460867f11aa14c43368d44828b03a40a28dc91c75134e1e083bd110912c60e381cb0cce19bc33688a31182058c1ea833a88f31b9423c44a7930227f427b85948917122c0de81bb0fd5122e46381b90ff511661c081c9038a1164060825288b316cc2d28c4d0196180a21ec35b0f3d05a61ec816886cf19fc19d430b898e1b4a183c54501f50c1626f8ec0844b15f451e41ef8cce398a0b4c62304fd0516466848b1001002e112800b087a0f441e783d3070216b400b80210b6e072c0e2868103de21c4442828b060a05a41b38144860b071c182836708b221220f7c5b7087a0f4c1e785ad0d02089400583d1002e0084183836702d20c2c0e381c50cde129c409814f193e07bc65244a7838e0a2c0ee880d029e3292185c66f061511660ee814f19450c2e0e38d25195207740a78812860f16dc21e83d3079e16b4340822508b2129a182c4b1060a0c1c653430586160c1468e44b19a7a0c1465444a78cde0d2c69e4459887a16dc1e983cf0b5a1a0411281c7038a19bc1a58d2d03de33b2112c43d079e215c1e783d110ee0a2c11281c7038a039c66e4225879e0f4443b828b03ea071c0e28d2701cf0f8c01a400b887a0f441e785a50b6e071400580e70d4e19941128857110e21dc14581cd19b1089621e83d107a6116444f822510e111662d285b701ce1a9c332843d07a60f3c2d6868100160f440e28459109e21d40e6866f1a3511662d285b70d4e19940e381dd0cde34e2073c43d07a20f3c1e980e7113e21c445a8225910a071c0e2828b03ba073465c40e7801610f41e88d0b01ce213c22c888281cf342c1128021087a0f3c00b816907a2007407383d3077216b42db8681094e1fa40d9881c894f071c25380d109620a3c0d9880c8963318c635830b1891129e34e87e70fc61f743378ef8844b15dc005843d07a20f3c1dc8225109e21d443b839f057e073419f82df0e6a1f3c3b1887688b30f3c1e8887710ea0afc1dc8813029e0d0422c873d184111661e783d110ee0d0415f839f0e6e0b841c6c12b13010896112869d087a0f3c1dc8459094e16641c644a78b32227222cc459112a06dc685881688b315dc21e83cf0772116461a81c510ae07341458cdc88b310f41f1847a871b21bc77188b2844b10f41e787d3044a221c64e889515aa226a112c43d079e0ee42d985a5044a0e344598adf02d633e4303438d8fa63072112cd0b0e7a1f4c1128efb193a20da112c8ab036e2072005c657087a0f441e783d30772002c74e822510e2214442b884f10ca15bc61a4225801616dc21e83d3079e) (q (ReplayFast.packedGroup 6 0x20ba14ec3fd07f20a7218cc5f910a509062bc8240860319741a8856902f10bce36f8e5c85cf15dc2aa42b58bc6195c28c426184c202b214ec22b0efe144a149c7c90e7211ca143cd7f104909fe2118ea11cf509f60f78db684eb0fe4298822704e909ee05c80c900ce005a13cc67d1cc509d61fe83fb0aea14c4381877f04a509be0ef84ff0b820be2130c5431b01089e1138da90faa347a129c3fd07f20544289423b874a386a01ec5cf007908c62c18e72808308641c182cd049e147c020801684570fec1fe8702844f153c2a6866d0a21084e20785470282251c6e184e501720204227420b89c600fc276852b013e01cc00b42058ace1e8c64e4203876e3c920fec017016e06aa0fdc1011d45002e005852880f7002c03d41f780160a4a008c00b002107ce00582748103002c04041f180160c020efc00b07dd075600583188063002c0184049801601220e5c00b05e5072600582e6826f002c09b41c7801609ea0e2c00b04f10706005826e835b002c11841698016089a0a1c00b02850516005821281fb002c10540f9801607da059c00b0165039e00581de806b002c0ea40258016070200ec00b0359005e0058024801f0f641eb81e68017003c00580fd0bf20dca007c01d08f5002e00e81c7038a00d46c481c701fa003c0f881f300162334145887901f200740b488d50aee039c44481cd0b5a16940e485b703960dac25883d50d8a365c13f827d0fb218c4067871f09fa053419d867f0d6600740fd8145119e050429d801681fb007426080fc801f003c6bf88cf0b4a16dc3328145003a071c0e28cd903ea348a07ec1f1003a0f8c19a40178b5a071c2db81cb09fe102c271838106cd003e0e281c7003a2ffc0fe8191032e0f740f8801706d603f437b86ef0afa069c2c9810f155e133400740fd831606441ee833d03e2080c35086df07ae122c198839d07c2364c07e420387ba07c42d681c7002e16dc0e586f1034e06a41c0833b0cfe30bc26c8aae83fb06444c041f3852e002a0f8c01d0409061e1e58260828b197444440e7877e0f3446a40af839a0b8a04cc4bf018608ea00ec099003a16cc2d281c7015e061c08681f103e6039c15583e907ca18142028203028a365a0f9c099015e00740c3810d03e6369400e8187020e026415a82870dde02ba0f9c01d0392072c22c829d0dde007408381f283e300740c3810d020e02bc04c83eb1b4a07cc3774187815e026400e81c7038a061c08584c917e20fac0f986f4830f02bc04c801d03e20fac0c380e10e160ad20f9c6a1050e07cc1f082b483e700741f281f2830f02640578187038e07145f883eb003a040c06082b5050e1bbc236898107aa27020f9c459056902be00e81c7038a02bc086808a830f045400e40af830e032c0574187803a02bc04c85b30b4a061c6268602830f094c057c099003a02bc0898107021a061c0f985b30b4a08ec6d2860483e716cc2d286070455061e0e28003096e360c0e285b30b4a181c27d88f2815f071c0e2808a8133007414481c705520abc1588099015e061c053810d1cba128c672854908ce07f419f8217066207cc0de88ec866306f448941f38bce14f40f98d3683fb06f443f418783fa00742658115013200741588186845707d40e3822a830f071c0e581ab034e0e041d7844b07620d14198818706aa393a225c1ab075e387c0d343b1838e071405dcd2f03ea33ba057c1fd003a132c2d685a508a6030c6c584810c6a128c79d803d0941026600e84cb03fa18e41d88017094204340d380af03560ebc79d85a50b5a00f46d280990b6e02ea1d8c01d099607f40e381c508fe2fc408a80c3014e0074158844b130205041d8444b803a0ac415782a90512152478e844b01fb119c1df81bd07be23b407e891288cf06f4432444b803a0abc78e82a905121b7c26983df0e9e1d443e787c30aa206d4225856919c605e44068d8908cd112e292844b1059154600e82af1e3a0a2449281b50f3e210c22589048a9321e442c88cf1176085c1d185e71c92338a292c8eb1a3e23ea1d8c63f07620dca0fec5490a4a007408181070996071c0e284a31b1615446658bfd09f607f42ac8cee8aa3007408181070946362c2a484cb055e071c2a8822b9a6e34cc61d822b08d6217a2a8c01d0206041c2518d8b0a92149426581f303e22fa460d8c1f08d615622a4c63f0a4a00740818107055e071c0e2847f17e2362c6d28559003a16cc2d685a50b6e06f40da855110d215244064559837a06d44768549105915461cd801d05120efc0de81b507be1d443e18ce31226210c2a4cc8d034d149600e8103020e0ac415782a9051221e442c82170946362c45d85250a7a3694467453d8746338c2f387be8a4b07342fc888889f7001461b846b1a2d128e0e381c5092718fc045c08b17da08046654287838e07241ec828687c30ecc6cb433f838e07145f641f1838e07145f8412d8c42399a00ec01d067e124c156812d07d20f9431f8d970ac202b42758dfc825b04b419f8493054e07c40dd8ad510fd07c6249812d067e16dc2d285b3054e16b457180d10752071c0e28c6518c22d240f88d9707c231ca249c48b092638ec096444b8af230bc29f844a89271514249449b8f36347a249c0fb0282003a225c6430b29003e007801d0352124c0d3433f825a0cfc0dc88cc867f342c24d42258a92) (ReplayFast.packedGroup 6 0x10ac03f88ad02ce094a13ac03d04c209d413e88fe84eb098401e8287122a1a7413a847a84fb098401e8287122a0c6c44b84e3076e1a7c00f852d12b638c46be883911ba09f43ea873f065615fc211845b1cc6314c00b866702ce0fd4456427d807a098400f88dd09c614b413e428784c21b0435386f11a160ea4008c261007a007c41c83f90bf206ac0d4889700220a74225828718b90a76130803d003e20e446e8531083623fa099c261007a007c296813308cd0a1e1fe83fb0d3a0b9a13fc261007a342c46481b915b21ff4053869b04c200f41fb83fd07f6030c06088ef08960dda008c1a300220704036806104a705fc0c28bee8457138c20d84531daa00446eb41ef8172032400b41d7885e148a01ec319003e00f429988451a160f9201ecd7f003e0c640eb803d003e14cc41484e30ade1a7429683cd1d7220bc2b2822b0fa607ba0ebc1d70a6614bc6bf8832807b094c01e8d7f03af14bc483403d84a614b40eb8285082200f40b0815d002e09fc27186a10b02158c04f8ad883af094c1428e430b82050447188e703ae11b479b403d807a09fe6bf8926807b0a140a08e430b821a842c08e7918a600f40cd42538a662114425852f106607dc14e4213899e084a099c13f02662a14018816100fa066a105c6c50d8e199c307827e83df07bc362401f803e082c14383b107de06dc198825303761f7a198c33108ea128c40784b78766310a251c3311b2611d441785670ade1a741fe83fb192e338a23acd930ace15bc34e83fd07f606f42aa87c11afa0e5c1d983a90d5a216c2f388bc86630cc40a0829c8663159c2b7869d07fa0fec67c85550f820cc467184a3050a11d2251c4f91c8611d6385880e88e7138c23a43ef837a06dc4618d0b10650ec61d8820b050e11cc251856f0d3a06dc0dd87df19f220bc2b283ef0dce20fa1f7cda5014e0fdc1fe83fb19ca178c1f744a387620a1c0db884488e70a1c0de847289130cac519845b01f111ce1d88287036e20921d8c3b1028226043bd88d0876306f4143c20b003e098447f847310720ec4113c8c908ce09846bf89151b3223bc2258ad904c2029c0608287044d0ec6130820b003e23fc13083b108e709842448915036a232425188670d3a09841fb83fd07f615dc0d987fd19f223bc22585e70aaa1dbc23984b1814e369a251c26103661c2c3fe448984c21224245c1b5119112266d280a704c206cc3fe870b10ce0c6c44b839f09161ccc2448981025627f432b8d048917098439584891a8e1ef42f18a451101122613086e7121d11fe337836787ea1cfc1b343b19a1620e21bbc55510ce1dbc1d840fd9b06114c25e86a3015a13ac07e8539081e0dda143c5e710cd082e00f826104160a1c48a88ff123609840fb88c9036a11ee6bf883888ef075c76485188637052c18d81d688db1a7c196814103ad0a1e00f820b050e0f940db8d0b10890a1e236828703ee342c0db884a850f06f40db828688eb14e427f446d803e082c4848907052606f4461420b84c2082c47f890908da230c23a81bb0fed11d622c890288db09840de88fe8417082c18cc5670d360ff41fd8571037a1c4c3e581bb08da06dc3a483190bf2222a18cccf90662338c385831888db06f43f683a9036e35f43ef445987a61b841f144558a361b5c31086f68417098448d86a108aa098410588c908b2119e0dc87fc88b3098410588c9077e160413085f90e16225c433865d06120d440bc8667121e0a34212888084171a8410584559b06112a105c2610b020f4c1d486a109c617e47188d7d0ef6369c2b18897107204ac04f865d06ae03e462b82bd057e22b433e8e7502ce0cec1058476867f338c1468d8c8527160c03d422787ee0fec1498efc803f089c00f82611a1635fc6e48ad9067e112c47b85651229112e13085670ad223ba19fc0a704c20fdc1fe83fb067e245447788670d3615d42f383ef8aaa1dbc239433f814e0ff41fd856d07ca1a6c0de85550ede0cfa1f2c1bd11a1057e0ad815f00610cfe1fb83fb10b60ec445e4227803e366400f822704a7342c0dd81bd0fd9089e13087fd04c2342c0dc88c8803f094c1308839003e159c422833f07f2089c1f7884a867f098441c801f0aca20bc2b38845076e18041fb83f919ca27f43a685f30cbe206400e822710960cfc338881f03e6172c6b084f31aad0cfe130883907fa0fe46bc87830e86105c40f867b03e6172c6b2401f84c220e42b683fd07f2007c3338d79067e21141fd83fd07ca1dfa19fc33f1096098441c858300f60a721f2c69b0e05007e1308839003e211419f884b07ca0fbe36e829c87cb098441c8a6507a60a760de8824803f007c40f869b04c220e42b683fd07f20f940ab8512803f1a6c13088390ada0ff41fd829d029a06f438988250f96007c3a4881887cb0ff41fd8780853b098441c856d0539094e0db82528763179c23943458cda0ec2129c26107ca246c0da857502a2094c464877f068a06cc3fe43458ef604ac6d380a707520f4c13085f9112e1c2c78d886711de0d1448a86dd1a0e27f46d883f1067a195c2f1828915ad0d1634d834487d303e40d343e58ae61a741fc8151044e0a721f1c2b11b8104960ee812487c3162c3bd86a108ea122427643b186ae1a621b3c7d51b6d0d162b4829c867f1a741fe83f907f615cc336878e866b115400e43319a16))) (q (ReplayFast.packedGroup 6 0x6f400d41659cae0eb42e4831c8017108c2bf8e830015006e05681b7003624cc2c383ff095216144df89ed13ea27cc1e481cb0de209dc0f5853913ba059c0b28bd7065600c422d83e8839727d434d81d50c42277472b8a330e16036c4d581cb04c9028e13c8ce280d3338c4d5400b8c42395c73d8d7b01461574211857f03d614e4034800b04de14821ffc01b095211dc499833f876e11541ff81c1876e28cc0e0833e88ef06dc4f9442d9b4a37f420dc09f08e90ffe30e81c901ce18c428c433f88aa1a7c2508489085a106a105c4c51cad081614689b483af1bd467289fd0b7611da00dc1bd003506961cd83fe826f26e44d48205134d025e1ce833e803b0ecc06082af034a045c06d80df026d006e2c2801d1266006c0ea81b70ae227b44df89f513ee0f2404b852d0e1627ac4d584c50452082a04bca7f0e1626aa00dc01d126606dc4c08da50162075c00d85710d3e16144f689bf13ee15941e480970b121bd43ca84cb0f9e052a0ebc52d09c603e40b381d682971b1c3078488812f26041db869f0afe33944fe85bb13e6132c04b852d09c6122432f814a812f03bc6b3401b989a36941db869f0afe0f5c33e8e75003600c421781671cfd0076499801d036e27b44df89dd04ee27d200ec1b7012e24cc4fb801d0db227ca00ecc4d19ca27f42dd801d08ef1154303401d8d7619d400e42778d360f0c38585f9135609964e7821719c60e8c70240979266025c2b281b713d9025e360858504ee1bc434181b713ba025c29689eb09c6398c1ed83b71b4a260418d845504ca0e54385832084ef15fc0db89bf13ba025c29689eb03d6138c262827703ba34ca04bc56f012d0a6e530828f146d0a5614a829b14450cde6d289810e4a372a020c219008109de13b833688ab1a9476843ad884615fc72b87b308a90b9606383ac859f0f3c198404183c20e5416781e300810936172824c88eb1a7c19540f58cfa03d2062c6a1018911ce2c08e7488db001c25740b79c6202da10dc21b0149102e3dd84f9081502ee05d81ff040e332a1bbc37718320804697426b8b3a09aa233c5670aca282a03bc2771a6a31f40f28d6b00ed11562ee862e83bf158473d80ac803b007c0ef801d0c360ce21d6c5410759112e67e86ae8857138c29080711bc910a622984bd093905f6350821902f9106e0738476880b059c0b2801682bb057414242f985f238fc239415d9906390a017c02f0a55031e0b0815c816f02dc063408d80ce02321fec53904150e1e1a58c4683fb077418640338066078c0d6838682bb057400b419f8bf206ec0cf81fd07c306dc49e41fd83760f840758eed033e0fe406583fb076606dc49f84e31c6237840fe89410aca1d243e087cf040a15fc4988167085e3aec6db43fb836e24da1fcc1b7125d04c60ae81310339067e68583e08103150400b8081033d0f861d98d7d12650d362d785a70cfd0a760dd8f04818f031c00b41cf839e0a72194c3290caa1a1213ac2751a160f8413a834d07de2b0a1fbc3bf06010fbe2bd84c718650f860dc81f0869b0f841ee834c87c307c40dc83e0869b0d341f043e583de369a1f0c1f103762b021d8c66701410c663708a26853b0a7418c43778422302a1a6cd0b04eb07c40dc827486631a8c6ef41298252005a008c0110e290c66008871a85cf004438b429d80221c0213ac29d04ea27bc56a8a1085a302b42bd8e58819b00ec066868717ed0a760d981f0819303241f442878256341213ac1f104ea06cc5074275837607c2113c65d08f107c613a8d7f132a07c44cb828712ea06f4113899083e309d46e4894904ea0a1c4ba81bd132236244af83cd03e20a2417585e7060e262a143cd0b04e901566828cd300a909f637189df07c2343213ac939132606dc4c881b515aa25d20f8c1f11afe09d20f8c27d03e2265c113c2f3132507c60f88dc904e907c64a4899504ea09f46c4895f044e25d41e08287053a0bac2f381f0853b2524113829712e90a1e13a854504f909d61138975036a24e2113c27d04ea342c13e8227132a1ba473b83cf12d6265c49c816d029e16a459c42279a16265c2bb83cd127217e44af83a10cba089c4b587730cde123a113c3a9044e09f213fc3d305a109f64c8827d04fd01060d6804084fb2644685827c84ff06f44ba427d836e24e213ccd9b193909d61d487a084c31b8c6e242538dd600b2113c3cf07e21bac4c941f181f6262a0eac3d70cfa02820a5c1d503e21482099c0a70bc61012093c6d91e16391201ec3d70cee1b5a00fc6150851004601e8261003e004447f85311072342c11340a18b061152008c261007a004448d86a1003e14b427185810ac6049c68581411c860a1446485c10266052c720852104a602841c084910dad094e130803d024e390c14285c11a162324099814b1c82138c00f852d1cc5052e6bf8127807a0984008891b09c6007c29688dd04f2098401e801f10722374008891b0b021a8427185630a5a22b41e2814f069a094c1d481f707a6245434d877b0256052c44b82bf0cba0e8417087350e461d1421882150cce0e5411b85210856049a129c03d04c2122c41c4011807a09842bb80111072094c13f891484a700f4130847b002300f4130848b04c200f40b983a904a6004448a425384c200f41d4801f11ba14c447f827507f21d3444b81b30ffa3694718803108fe) (q (ReplayFast.packedGroup 6 0x31667587c90e5a0e8c2f380c4819f01cc50a82b1142e1b9c6d180950716033c50b8073142a26cc16f8073142a0ac413f8a191b460f3c4f1866f1dbe271c3738095067a0ee418e82bf0e7a0c4413280aa80e70cac3858072829705b46554073936627c414b8073142e281c4d985e713e20efc1758f0680e701cc626832a80e70cac0a58a150552189426580e1031a128408b8073006204e44c0414b936628540938a190996271c4f8828d077a0e6c1af879f034a283c3a787cf0d3e26042bb814a865738ac49d431b8cda26c210ec385043a37f218cc6d314250c5e4f18a0f01563b9a176ceef14310b7e60189d4853f1ba42bd84a6850717e44d3417d876605f20e4cce50bea007c1db81c884bf19c428e423b8cce097a11cc6e7053d075e15f81d6839307cc30d81c8843f0a2c633420b8e5a08d20a2c1cd1c95049e1db86d90c42049c2658db10d76193c0a285cf0c9212840fec1031b4907de11d895483af0f0c1a481fc80530f3c18b802882d318d431c8ce48293000c08c40e781be05a2017c9811b4a02c40a4401b805e06dc504801b005e082c11c40c5839a08ba057c357073e02ba051cce30f9a1c1c4bf402f805e06f40db80a3018a07dc4f940c58036028c01785851b5a028c073819f0752138c6d38dfd013e0312073c0a30036342417640a3805e028c0738933189a16140eb40e781460eac073819f0859039e051802f036e287400d82a5005e06dc07080e7095204644ff807f03a9039e017801b0632006c1528c4d01c23694053895b0756309434f83171e26087c07385190bc6181c141852d09c625a2141c2e30fb2343c30781379c620a0a051c02f036e028c0de89f2814700bc0dd81b7127a006c1e8802f0b0a0a9406c402f837606dc00d831b033e04dc49983d1054e3b7c0178ddb127e0e9c19e80a30bce0e8c67186510f8e1f241fc87330e5a0b7a0b4c07f0231052607c816901ba27f428c863103c103663768dc080f70aa4070807a8083052409c80d901ba005a00ac015008107861ea82a9031a1f440f080f882d303e4330865f01ba07840b4818c8637006c105c2a901c218942658119022e082c519803686330a941e88ddb06360dba060c2a504320304022420b81c2082a0eac3a91b4e38c401840c181820752176c2a507a2376c2fc836e83830ea46d38e310062078406e8625031901ee2658d14805f160418c402787a20864541401b804e08e400d802f08b2009c0db8a08804f006c01780271d620592013c02f0036009c0db84591391009e0178581003601ec2fc801b005e06dc01383c908b2286c2b2869b13ca275c1d082bf06861d2432e8c570f8204ac3a28f0d042e03044da402788b20f4c350867d08e6009c50d85650d360f241d489d707421d243e0870b136a085c3a282bd072a12d46d3402f805e0bb40e081b713850bb601781b71419070601781c1047306ec1fd41c1803606dc01783cb0d3a070462689af042e282462689af130204ac1d482b10dce368c04a841f079e0cf417b865713c2274c15f839f047107060db802f0036282c38589af0ef604ac2fc89d3017f358c32e8ae50f8d00be05f802f036e2722017c0bf036e287405f802f02cb161471783e0805f00bc6d280b113021a7c0db80bf0aca05940e082ec82cb14b405680f9098a037c0b242ed93021a7c1e5856f0b121e543e7814b098a27fa017c3cb0ade06dc05f82ed095202b438580f50f821c743e786c70d8a183c33381df005d0bb605f81b714361c2c30489b50bce16143768a011ad90b8e2b287470e7611c20e0c4a9015a070429c832b092a059205fc01b017e0b8c37389fd1dda260432b812b036e27344d281bb125a0ac41f18095079e0cf417b89bd13760e7c15f82e119421cd2171c0bf05c606dc0dd892c85c702fc00d81b713962734158870b134a179c1d18ce30f821f1c3e487cf0e661cb464e89bd079e19446ed89bb067a0b7e0e6865d05be0b8c1be82958256094611a80a71e1904de0dd892a817f006c05f86e7026e0ae420d8da4826f099405f40cf85621b9c1d582ed0bfa09442a5824e817f033c0db8379036e0cfc05f80cf00360f8c1dc81371372287c4f4821707461a6c1ff8ce2826f006c05f80cf067e06dc15882950f820ff46718136852b1f3c14a8d0e875b00bc056433f817e033c00d83cf036e0f8c1bc40bf836e033c00d83ad017e0cfc4dc8a1f13d2085c67183a30d360f241ffc7cd0e960afc2fc89da867f0cfc1fec9b713ce32743e9831d07d317e44ec433f899604dc67187c10f9e0cfc687402f8afe39ec0178e56826f17e409b43ad836e033c1bcc63d06f20e9e0dd8a0286f30f2c2b781bb1256338c3e087cf04f309e405640bf89960ac432883a91c52138c6d38e310ef611541908031059e059c519842f0a4602fc0e384f709ea171a19fc60f065b077c244877a814724c4051892a819f1c2c0cf402f8aba033c784802e808b0ea4060804518b23c3218ec3cb0d3a3b8a14fc3e305620f3c78c429b8a7202b2013c3d3004d03d64da8ce31435009e07a8361004e18a42f542958c1e132c324427989860ff213bc4ab127909be1cd839d14950996265833e808f011c205422b8a7208aa126c6a1065908ee14d80e9052902de1d980b683f70f3c11d406180c207ea0eac66b04320f4414f83a70499072e1a883788037) (ReplayFast.packedGroup 6 0x2240c98708833304547348bf082d7031c11b4029989a00a200fc01f0ba20a0209bc4dd023104d617d8198805317e4014410b8552189401140299afe00a206bc6cf1e2d023e16681351d6d00be38c808e805300a411c802f136601be0da8a34805f0edc78d809d130200bc1b68ea7024a035c07b81b5152e053c0e68c911b96048c749806f03f103de0da8a7681af36940588981005e0db409283b700521a7c15482f1021a03dc06b83db072a08842d381e717e1035e0938028805f00a401782b1076900be06b802f0051035e06b8a3514ee073452f828b13e2085c1cf8029024a0dcc72682f11302369432b812b014e35ca06bc3b71e3601c60da809c805317e4546820515f6293c7808029154a0afc3378355073e36dc3e98737071a0b72014ca8d06aa3c040b58ac5005208141d58365048a309467d817300e23144083810b02062fd40028c2b01ae33841348bf080e329ac57d81af1922058c578866d19da1dac0f68ce904b632ea014ca4f151a081457d816b158a0eac50a835700522a941b7866f057e30945358c47063a1cf2014cf01151a08140b58ac5149e01c41d582a5073e2bec34f80e1130236944ad80290256029c10a81370c1e343c3e987290e6e08d415a8d0480e301c40b58ac5041b07540e4c0e7015901c60b58ac5142a2a341ab85db149e29ac1458f0102d62b141f5820515f629ac1e58a4f042e0f3c546839f1b4a04940fe80a70222314411681af03aa1c9c648807108060722102c16b158a1b743a6816b04ae2b1209dc0890275080e2bb83c683f714c401241c98d3a1f3c397874504761b0a0c6c3eb0bb501d603a820c82eb1b3c67f848482673b0c099822c81bf0f7c70183c114dd012606d80df002e012420a848080eb15fc0618453097e01d20b5c1b5076e0f7478d803282cf3a7c19d4125876e33ea012c66d0f323a2a00fc01f004a0c4a076c00508d6339a019cae9158a00cc013812502ce3b6c0768a4e82cf08641508516824b00cc0138a6b0e162be476d8125149d054e24c81148277151c0d040ed877e2be42b4839b1dfa1f3438380ec824b085c14683bd0ad21a6c1cd80971dfa14f43e087c90e8a1cb416a8a43151a029c54240e7898a039a05ec3bf073603b2019cd7f004f009c01980bd024a13a4056412595aa282414f8275143609f450e85690bf2275c075c65d0742126a05ec027008f01cc0564033804e00cc023809d061627b417989f701d609d405e89f50ad20f3465e87d30f861d242fc89ce81d709d417989f713da26ac65f89f5079a031204ec047004e027401940c5845232f204ec4df0da60c144fb83cd13da32fc4fa89ef0e1626ac1d18cbd0fa61f0c07540478066009c0628047013902ce7408463192d011e2638cbf18f63b04059852d0ad2011c36985f904ea19b418481b9125d03160198027018a137c1df8305141a05ac2fc86d31416274c5028cbd0cba0d4433687d50e0a1a642968c7a818b1c2c0624105852210f2062c033018a009a067c5e7019e338a076c29706b60f7a075c56919c61aac32e8282818b0c1406280ed09be31ec08282a90c4a03840754105934a273467187c10f9e347c36989c481db32fc26f89cb055218940708c7b01d70a0408c84a10ba610ec03286d30819033e52e87c8818b033c63d852d0bf215a418280c509be03ac4d383090da60c6a075c757012d033e18280c5197e137c4db83e9051a0e6c1a8879f0631031665f89b9143e0d6c04b403380661c2c06240338066031204ec1b9126d00ce5048033004e02744da89c913e60efc1ce86a719c61f3438389f30992165c0708e6506b61bbc1ef832f0c5a0a2425082670231027604e856913e626d41df85e7044e3bf44eb87c9075e1cb471c81aa806700cc062404783722502019c02700661b040828027008e00ca05ac1670675011e4c083b7099239946788047019e27cc4da85f9052e26040958da5014e27cc4da839b13ae1d5c1bd879f0cae02d450840cf8bc613dc28c40c593e606e449e40b393ea06e449f409d840a27ca019c033143901ce2bd84ba8067165c36d8a1a804f01cc50a8a07004e24ec04e8a17016626cc0758a190ad200cc4f18c930fa61f0c3a48f0680670ea405989b301d628641568569079e19441f689d5074219743a4849b0f82283c38e87cf09c636dc68786670c1e03144e3821901da0b3c01940c581a213f40a6857f0a5610bc05b8da6816703141538761138d02760398027075224ec50a869f1dbe1b9c77682031b4a26044e382b913fa26cc05383c9042e034404e809f051e02cc4f1833701ee0e541e98a190cde11d40558c4a81671b9c67285e31dda26cc34f83a9079e07240fd83951432275415e869d02e9009e0398a15019e06340758a19140e15a4132802713c60d2c2b48c930fa61f0c3a489d50fae1cc43ea873f0cde0f342bb869b106a09540ee8125070e0c5c0a681af02ae054c1be8375058a098c356860f0c220b9c09d84cb00ee0b1c5198703016611842328c38804f009c4e3426581d62864158865113aa0e8432e874909361f04507871d0f9e36dc68786670c1e0f342bb84cb03be0eb20c6ca0700e6285415889b3018b0e8c2f3818d13aa19740628ceb0f8e1f24399872d06aa073468284e1052906361d286511d6a0bb44f140c58cba33ac3e38733074603141be835519e5)))) (q (q (ReplayFast.packedGroup 6 0xec096406d9b3206f40dd8978807718842c1842900da026425e832f038a173c20a840d1be6151c01d4049897e0122047c15b011d036e29d80da82530d3c16d41158516085c10f822f014e11ac08a87190009007e11f8385003d04760448136822714bc1a1825e8133139404c40ed86c603b200fc6230db2007c694410d8c82190c67240438086320a034c06913d901ee312807a820f304c1078f0280e309dc0388936803b132c00e410382ae32c2024c453009102663508583094901d625e807501321a8c0ef85f7038d01d61d7807481ef06dc4f740db89c615fc21184c50112111c20882e508b6036c24f40d781ae17e40de8d0b14ad03b616483af027e2a1406fc15f0269035e2fc81b71375029608e8d1e812f06dc4eb408b8ac2385a042c0ad097208ac0f540838a5e09d2038c4ab141101be1cf812b05b20942032c60919ad00f632e86990f6a1edc3be87c30a2900ce0418191025100be7288174801f1bb42ed4009801e33e4004400f8012003c0d78d991429003e017800f0552002426b82af08be00a40748033146a231452f8ac9158e073404c8217073e0a242f186350c7e33fc1178d190e5a18443e4803c806700a41578a2d001e0aa40048289069e037c3a887290066294453681cd042e04ca019c289077e00240198098807b178c67f86a9000a196c25980118e420042007c00f005f29dc00481b51b322752007c2a90012135c1578029001e28d452f8ac7039a085c34d83c9007a035c032863906aa0214239802f014a36641b9406b9c8e08ba032ce6b068e01aa01ec39f0512178c31a863f0bee17bc68081f30665003e00484d7055e019406b806f0c72021400783d70012135c157834f005228b40e68071034a1d44394821f014e326c36b803d0cf6121c241841306690216154800909ae0dac0d18107025901be735806e80e30aa40da8d99138d01be032834f055e002403581cd001f06d4007406b8012135c15780d706d633ba032c34f00520abc51682a900120a242f186350c7e17dc2f781f314b60f7c3a8872900ca29440a28a6c80cb0a2415480090bee18fc31a85ef03e6296c019c5e305d5003e6cc89b28013003c00480330556293a019c00f03cd00260078009051200a411186091db600cc1528065151a00a41118edb0c1207343768d1680cb1c642cf85db07d60212019c02904463b6c30480330de605cc0378d5106d2019468b81cd151e2a1c53b8a911caa15a462f40658bbe1c646458c1f02ee080465a83231a6d003e15882af001e0194514834f14690196158800f00520a2415782a9001203dc0cc400f8116044c08682af0e32003c15482b1051200a404b806500d633bc615863f01da01c2045c2a905620abc01481030512081c045834f151e28a4543809d14b1040e00782a905620abc1448029012e019403581030c860ddc2cf8cee8207003c1448009055e0aa401482b1012e019403580a50b3e1bc41bb406b877e00a40e6806a814b0aa45f8826901d233bc5fa8005014a338431f8beb00a6040c61580ed013503de0e6839f069e2aec52f8ac9158e0f2410b869d0bce340411782d70e5a394a007c2b1001e0dcc05dc089015901ae5288301148d003e15482b1001e01ac08880f680d709a41b98f330159019651a81cd0115003e00782b1055e002403586cf1ca2132c032408b946a02ec55d406580521bc43228065015901ae01482b100121bc4045406582a61122007c2a9055e00a431a864113f6003c13481e900d61282007c2af19fe124a004c029001e0aac15282b10c123b6c03280090e32044c0c68dbb035506360c6820703fe33120c6cce703ea34aa004c0650052003c15882ab1db61824152818d03a607442ce800903d2021604281ff0422301a0c6c18d040e082460b418d99ce08445fc4065801e0ac40c6400f83ce003c0868111055e0aa4728806503472fc431081aa80cb003c15782a905120434088810300ca188401480a7067a0664102836b07ae0dcc72886a105fa06ac118832103da199c1938e3d072e068c0cd852d03f2294451a85690cba356a0fcc1cd0bce2b1c0fc8a6c840b291c55d826f14ce07340fcc1a50ea6087a0f6cb63039a29445238a350ad20e841df8c88801f003c0f3c033035f06d45624085982e0804695400f899603dc15482af001e00a40cc80850287177c0d34085851200a40388143010901c655d8ad900e106ae134846d0941066653b835b012d0296052800482870d540e680ed185503de56c83728177297c563809d842e14f204bca8f14522a1c52c809714ed021652883f71469003e007809d055e02ec0194017810a01fc00b40bb82e60dca04ec029001e1824032c36b07ae1132007c029001e0a841578243006609ac0b9806480df0d4c1ac8a7680cb1bdc7448cef017608240f480651831003e014860913f6003c04e8635055218fc320806e814b1bec670406f99fe01bc0f4806b00ca0452037cbf101ee06ac1c08f0f005e0734037400f814a00a43048cff0c7e1904154863513f6050c0078bf10112020c03e87bb03320ce429d81e70a05066608382f4828711f436885570286022404187bb03ce14020a1ccff033102960148cff13f606bc1c5800f17e201f408381930286029422e855d190106be3048cff0c7e1904154863508fa1b442ab81af03cf16ec72041af8332) (q (ReplayFast.packedGroup 6 0x1d8451240d5819e36246bf801d037229ea067c0bf1b1235fc00e8959019e25742a98962819f362400e89651b92250c57080ce819319cc35540bf9a1600742fc80a5803629dc00d81b912c100ee00d8d7f1335007601d81b9014a00ec00e85451b9231ec1ee81f708022682052c01d007606e400d8953133a10041468dc91295007600e81b90075007605282f300760efc05283dd003a1a9c2a28dc901f607dc1c982ea814b00ec0dc80690036007401d89531b922b644a580a71d7e033c4c6406980361e4a01dc06907de00ea034cd0b00d1009600d802480e3006c5504069803600ec00e83a10cba01a4564849b0ad201b655d8213156501a600d801d0cba297c4bb803b1b9228d4147821701522aec75f8ad88077342c5308d0b0075015e11280ac8077015c068803b003a1a9c2a28dc915b207dc15b80fb0c1236ac6348a370bce2af202bcd0b12f100ee00d8f050036342c4bb401d80d200746bf8956803b00740dc806d0076015c00e82f3134610041468dc9129d01b601d8cbf00ad00ee00d801d1afe00ea02bc05700d306e400e40579afe267a01dc1b9133500960e68a2e803b342c00e83070049007600d801d1afe0fbc5634025803635fc563401f80363c144bb401d9b9207dc15b8d7f12f6298c3048abf14722b6406881331b5631a200dc1bd004a00740af81b7003e035400d8071017e01b4071401b803e01c406a801b00da09d2012c15f00d224ca00ec1bb003a039c01280f70192009634e8057130202947768d3b1dbe1b9c2fc803b024a06dc00d89fd125a24bc49582750cae13dc62283cb073e085c0128d131d160b543ed40f5868a1ed43db87cf0e6e330c36240e781ce03d407bc01f1a1606dc49f40f581ce03260af80c881cf029402b8d0b02c9029602b815f126500760dd801d01ce029402b80e7803a25f46858a02814b007c566401587660e4431282a304320f5419880a503c600540d6824e81cb0d5c0fd40e381fa09d206ac1b7003a06ec4a040d3876603540be40c9836e27d200dc01b033e00ea015c583013236b411e80e3038a0394064401d8056034c07380cb003a24ca073cdc901a503561ec8623014a054c19740d380d200ec015893280e317e40dd892e80570a4c0db80d3003e067c13a8d0b0bf23ac431e80cb00e206ec2b3856d005624ba069ceb1007602fe0b2801f99f2007a052c2a31b39025e728814280df0aa4265810b01c21894250811d0f1501a60db801f00d233e400f815f04da06f44e74069803e33e4034406d8a5e19b40a24069803e364c095815f00ae01b406580bf00d101b60de89f480d306f44d54057930e007e0db815f00d2007c2fc89d6803f007c00e815b067a01b4034815f0036025c02b8174803f057c0db85f900d2275c03481b702be2824034870b012e0e8434d801f003a06dc0af89c901ea26d41e4865d0f821f1c3e482170bce1ccc396874500de341204bc15f036e007c50d406d82be006c0db8069142201a40af81b70bf2275c0af801f036e055c50d80eb143901a600e82b10419007e00e8293003e057c00d81b71422057c00f81b7143a057c00f8069189a17e40928981036e28242b285f9003a057c00d81b7012e26d405281cd09520104001806c80d3007c0af801b036e28440af801f036e28240af801f1b4a31342fc81b700d207f408889c9036e057c50e81b702be3a2c3e98729012e26d41cf81cd022901a66d280b11302072407c401f82be00742fc8238803b057c0db81bd13e6057c0db81bd01ee007403483d90c46007c4fa85f9139e044c4ee80e115060784618401f85522604020801e80d3057c0de80f7036e00742fc89bf139e0f2438589ab073e085c06989f50d3601a43e08745057e27741eb82310cce14bc0a240d3824e00760db815f037a27cc069815f036e06f44fb80d513ea0f340af81b713da159407b80c501d626ac00e89ce81ab0aa40af89811b4a02c446d80e701f1034e0af81b7037a27dc06989f5026e27ca069c15f036e17e44e789bf079a1a744f6856501ee20842b883a10e1626ac03482170bce1f043e482e90e3a1f3c3a2872d0c2236dc16182c101a606c428581550a1a29fc2aa80b308a2073c11a40d3842e034c06a8259039e14f209bc15f1302369405883b711b638c407c801701ce04dc71682f082eb39b428e416b80c604620afcdc9007503de00d80f6808b0aac022400b8986002a0a9cf6f02a501c6038802681db36d4076415b875230920abc467004d035e06b8a5882a70e3c194414586aa147201dcd0b007504ee29d81a08107020c61240a58ae214bc0524135854e0062066c1cd06aa33ba044c5df0e320682041c38501c21de2036c2a51d1d00ee0de803b011201b201dc1bd0076022409d8d7f026a03342c38141034e029c2378407050a020a066c03b037a022409d8d7f026a338c3e585e70bf216140568141034e151c05382e3095212ac4ac89790cba03343788d751aee16842dd8664819b160c31080cc827706ec4b940318062069a044c5f9015a02240a081a70a8e04ec0cd815f06d504de26e8427089104d60dd897a8267179c565412f8b0204bc350853b1c860a146ea84151c7e115c0b5412f876e04ba01dcd99007606f4036c1bb128900ee6cc85f900da06f422984bd037625641cf8d7f12f6159c07e8ad904ea197424d897d1cbe) (ReplayFast.packedGroup 6 0x30e05b83dd0186151464c84db0159030e1ee802709aa030c6c98c9909ea2ad205bc1251b12027e01483dd0dee02360158029033a0e741df8d990e16050456c80c9038e182407c8c8b014e338c0e587c906fa0b6410540558052067201ac035127a342c01a893d03d60b4c01c403580aa067c01a827d134100d604681f102a207ac01a899f06ae079a046c1eb033e06d44bc808d12de09f423f89a0811b067c0da897901de26842bc803502e61dec6d3803f09c6040c2c9813902da199c12082ff0856101404680b707ca027c1c986090ac62f3c0c28b1482db07ac01a899f033e36dc3e98d4f0f863ba44c741038a6e067a077c6e3056500d601a8055836a25e201ac19503e214c40cf80350dd205cc1c6805512de16a40b680ef020501561d5819f0dd20f3c1f8828903d6351c2f18e9d0cae369c12380a700aa25320cac195033d07ae2fc802a83d30444014811483cf15cc33685310079077e0ef81e7054e342c09241e78366077c15382a5033d078e0d9802683bf06b40e7c5f9001106b60d58d0b1c6d0656374875e82e3064474d40bd930234ec1d486e7083e13e405e8db1032a36940b8836f09ee0f3c6d18641089e02b205ec6e7032a00746d280bd04e90656373802907c61dec63783cf032a0dba00fc01f01c606b40d58edf033d06b600f80e30286073c08a8217073e06b410182930151073e00f80e3028606b46e48c5501ce073c054401f803e342c073401f828606b40cf81df07a61b8400f41df8152050c0d681cf839e0d9a00fc7750cba0d041d082bf05c2007c39a82750e46160451d83f481cb039c054814303560394071413f872a0cec1a6822081cb197407240df85922a1409f8db5075e037a096c12d02ba0d4409e81dd04da009a0eec1dd025a077c1a881e18bf204f20efc5f900150776096805702b904b61ae83570bf204ea04cc15700930264024812c83a70d2c0bb418b819e07740bb4033831600ca0e8c65d0279006e13887870331002600d80088053006c01440278036009a04dc01b0135073e00d84208393006c78040ab803602aa0e3c01b1db5071600d8346837b006c75341bb803636e20dbc01b136506be00d87f8835b006c4b641ab8036254a0d2c01b1441068e00d89c68343006c536419f803626620cec01b15f1066e00d898c8333006c29a418d803629c20bec01b153905de00d8a9682eb006c553416580362aa20b1c01b1499058600d8ac082bf006c579415d803627c20adc01b158d055e00d8aba82ab006c4494153803628a20a2c01b150d050e00d8960827b006c4ea413b803629da09bc01b151d04ce00d8a908263006c507412f8036278a093c01b1431049600d8a14823b006c50b41158036252a089c01b145d044600d8a50820b006c52340fb803628d207cc01b149d03de00d84b281d7006c25640e7803624ea071c01b1335035600d8a6681a7006c53540cf8036297a064c01b15d1031e00d8ac8818b006c57540bf80362bf2054c01b1339022600d8a6e810f006c529402b810e00ac4eb408780362a340d989630992396c00d8a8d036a29e413e8a95079a06cc4b18cf9151213240438a2b0dd22a4c06286d31515021e3858dc912c606cc4eb402b8056342c53c402b87ba006c043802b185a2a32043ca79036a275a040c77b0ddd01b60da804280af362401c4043956e006c0398ac68073002c00e82750a7e31ec00e82750016010c02b8d7f0a7e15e42ca86ef0a7e138c56c8039049a057202bc2250015010e00e82750086007413a8541028206840cd816306d500ee04f861e8017007413a8d7f001600ec02b818b032e064472184e31afa2b6414280390706170471f837109ce09ec29340578076007413a80438282390c56c853b050a010c09e819b034e02e4063403b9afe007413a85410282138c17c8e628017007413a80bf001605042718ad90a7600e40ae8131033a05840f7400b8036007413a85411b92022402b806d1afe02a4005814105f2084c5678d55007606e4210406d9afe007413a86830dee1bc42c080bf0102138c29d806c8103007413a8541010e04c40408e4315b20a1404f84ee817f007413a8141027502f620d82b881530aec05281b900362584094894a814b006c562406d807204bc0ae400b803a002c13a4059803628d40e68a7680af006c1ad835514ed003e00d800e8077006c53b8ac715762a5c564856900b100762fc801c805729e40dc8962803f0afc1a1890d082d007602b801d1a16029200ecd0b003e01a4036801b0076007c034802b068e06e400d83a1003a26344b6865d0ad20afc1dd867101921aac0bc899d0f820a246e4821d07b2188c187402b80d200ac00f806d8372006c1098982805700ac0dc801e8057006c034801f00760e844c6865d0ad2006c35587cd0e0e007400a80bd1295007e00d803b003e00ac564806d0ad203aa015c01b00761a9c00f865d12ee007405f8a3506aa0a640e680a900562aea054c3a10ad2179c054837d089502fe00e850501a500ee01d801b1afe3bfa00ecd0b003a362405f8a570372254205fcd0b017e007406780d501c606e46c48a7d0792372451280c501cd038e6c4801d12b2259c1ce810481ab02fc00e80d50372362453d8cbf14f103566c4801d1afe2592067c0cf0372035406780bf1b12007407180e7860e29d2071cd891b92))) (q (q (ReplayFast.packedGroup 6 0x560008cd503321e146ff841c800f0c9c64740038ed21e240cc400199ba02b4000844317e6000c03c80e9042233345ff843719a2163c01584cf004e15040c78275191e03c42878c4f1c0e336a001c0ad00021314000808b002100060568543015a0004668843b17e600142788bff042233340018c4f01e600fa001cead064a09a41ea8007028e00ac324864707ce1ad405086f08003023466780050832005414d8003000230a40308101032e064c666877b03b900062348000811b0234056844117e610cc70a84f5004e060463f408d8a8e02b2045c58f19b9011e02381ce8107150c05640819a161dec1568083010204ac0d981b7039a077c1d08da7014e087c395865d15c9020e2fc8d0b036604f2040c0811a76342c0d9811c8103342c0f140738242070a02bc029036a03b408e401986b6074a005c0730016015c0c881a90706069c0cb810f01620c7c00c400b81020d9403e8363001501f6040807d0322023c01840818bf2342c1b5407383221dea036c04312f501ae2b480b280d30e8422540338066035a02ac2970522069200fc01f0de101161688026807f04640084039802a1264324402f80fa3892016c70b00210006075809b0eee0004358401d803a068200fc6a70011005622480ac802317e4008801380723e02008c01f002a06ac02280a9005a04540a1801301c6197410b839f0d3a0f2401583cf075206bc1aa81cd05160dfc29e806b057a0b0c0cd85e5011612f40178005002203da009c02d022a00ac37389fd0cae02f4009402d808a005401581431a163bb407180e504ea00b43a4856901fa066a016c01503561f043e78045015200ac7768d0b01ca09d42bb83c904f10056015801f005a005408a402d80560a9c00f83cf1bb6050c01686e701c619741d086e1015204d407383a91b4e1dec01f812b00aa02bc13a87350e661f3c3e38db71a1e33ac333860f1c62066c12583e5071e2a6c05a402d805a00aa02ac3570a6219b42b980f4807b15d40a8853106ae00f2020c5d50082174c2e885cd0595010676b86fd15b900ee1d180a2806700740678041003a0b4c005803b003a033c14b82d3003a033c02a81ab077e00cc113405581d2002a022ceb1005500760158eb1003a06b400e865d19f203542b487490f8e1ccc385877b050e069200ec0cf003a01060da81a2803b0b4c0058033003a00ee38581a4806715a46cc80d4803b033c1a88089079a197414b81788027088c0a183550e1a0332004c02b00260024019801d004e34ec715401d8056002401980411b92262409c8989003a1b9c05e8094803b2624074801d076e00e46d38def1bfa04340b4803b04e90096012818c808300cc00480e9005634ec0644033801201040dc815a8013004c019811d1b1200cc022815b01c6004c08e800906d604dc6e48ad9022239440944045806601060098d0b023900ce00980330052039c4c48029003d00ce014801301ce00a4064401382e600ac0198041008a01541d581b319ee3bb44fe801f0572260417b801303b23aac0f28bf080ab01140d980e2808b00a40ba83c5029e17e409b82bf068200b41f1845903420e2c05f8055061a1cf418e8045022101562bb81a102ea053c1e2866f08621d0439f871f0faa06c412d86c880830154014806c806705cc01980411f0101560b98f80808300a4036803380561b8437380bf02ea19bc1b385f9026d00ae034802b00aa0102015c1eb00560fcc0198069024a0d04717803519f20ea40d480c3025615a46424033814a00cc034c07300d101960e3806480e702dc68580a4805700ac03440378bf2342c01c402b805600dc1e781cf1bb500de014802b014a1bdc0da812501be0232015c037014a00ac14e803500521bcc039812506c60232039c037036a029201bc02b06c20d9401b80419c5e00d201bc3cf0052002406c402b806e02941b2836107ae38bc01a800f00aa00240698cf90056370201bc037006a01040df8124808300dc1ee8363007100de01b81b5013e049201bc363006706d4092402b83761c2c07c81c90516027200cc07d0065003e0078261001e1dec1e882a51bb60cf400c8cf9004e03041d480931c52094c0158e77006e199c26480c300e629540e680410da60522039c3a10cba15a435587c10f8e1f3c38286990a5a14c46db85930af22bda015c093038200aa007c1c1001d008e0a98ce30289003e01180930052003a011c273006e0a943658073064a008a039c037054a1b2c0414037806e00a4040810b033900de039819506ca0a9407084c9022e046401b82a501ba05ac0b340818396067c13986eb07121a9c04082a503aa1b4c0208167092e04620e5c4c9033f0654353833d0126042c01580c119f219741d081c901f2071c0618dfb0ad21f24225872d1b4e0df4681410b832a042c0ea8167832a0d9404982a5153603740b3410b8646042a0cac2a507aa376a0b6c3d518e9059e1ea8166827303a401c41038d3a1a6c05f40c9931200e2061c5f90186009c08180c902a22b9c09c8d11006904e606181e28207030c013819502722bbc0818abd005605b406486e915da030c013835703ce3444573416d8186009c0b68195836600d20b6c597019104e6064810304fa2af2081c0c301df06d401340c3818606e405b80348187342c55e40b7836a02dc0138987018502de0da8c2d016d) (ReplayFast.packedGroup 6 0x1422c80030002002409d80070ad20262003c0010006004c008800508b205dc15f80170066001c0ae801f078a04b4004869b0e9232143e0812b0e461d1425b8417062203ec0b08667042e160421280ce800f004c00880050006002400084591b3217e4385817702ae071409d80fb0ad2179c32e82bf00b201a2002c00300120064003800b001e0014009801119f219bc2fc870b06ce008a007c013002233e438580428017000c3e087cf000e006400980110996343c6db860f00e2004c1968010800b000c00c8013002233e40028026800f000c00c800b1a16001a005c003003200240078013002233e43e3800a801f000c009801100f6022439f8165029e075c2fc81328017004c008870b008900160018d0b0031000e0098011008e006c328801b0026004467c8015000a006c005801d0026005c008800f00060f241e784cb008e0ea46e08e290c6200943e087c90f9e1cb40108087197a0cb40b140218026178c00b8003074612c4522401d8026005c008800f00060ea4714801c8017001400980170036004400780030792040c00a83030996011c1d48cf91c52007401287c10f921f3c396800b026605540a981450aee343c6db83a3042e0a2c2f386110cd21d141198d4105ce01cc035400b804a1f043e780130022011c00580871a1e183c0104025803a004c008804700463ba40058104803b004c0088047002e04dc00581e88037001400a8001002600442658047002e01b437880fb00361f04671815704da04ec32e8dfb0bc6192a00dc0130022132c00280170de2011c00080c70f9e343c3078648800b005400080130022011c7588005003a03b4014400580023ac42fc813b02ba0f5c0028e8302c10016009801700da0ec401e4001802600443858039002600440008005003a01ea002c01b005a00e400283bf010e03141ad803a803b004c0088047011e35f40a08031070a31e200dc039002636640084001802600442658039005e2b640a08d890026005c00d83dd0022011c728801d06d600046f58e91004900be0098011008e023c0a0802f006100160098011008e005c00480ed011e1c2c09b8ad91afa05040f48031070a05b401f8e51000900e601680410026004402480ee805b0f7400980110996011c00b86c10de21924325860f0bc600e401680910f8100e61ee8013002e1b0437880110072004c05d80108073132c023864b0c92046408d849900722b742a382ee805b0f740168013002238040da802704da0742020c1b5024d007e0a781768033007c0098011005601ec2658e7d002a010400c81bd008e012c69f8d2706d2062c03a80ee8097004c00880470156052a022c08719c60312021c11319c605f200cc02b0086004c00b86f100221c2c023807b003201dc0208d3f00fa004c00b86f10022011c08340438026005c37880110e16011c03885a91a9200ac020c013002201ec00e402d8026005c0168137017e0044021802b008a1c2c020815f00de00fc20040418026010400840458026004400b8043036a0472020c0db015900b600980170022010c02b8008802b00b4009c0131a1606cc0138013010a0052009c0e90bf2004a01fc111051a0682019c3990742056a014c0fb019e0a2c02c809700010086323802a803b0154067828b01f5006e01981a0802f00a40084015802a032c0134015802a33e40134015808a06dc09880270022003475880811a76049c08e83a31a3e1f4c3e180150346005c32e81e0802f12f435485e300b50056022800d1d62049c0138d3b023a04c40088d1f0fb21c7c3eb87310fa60f340db83a30ae612f4081845304aa085c14780d1030e1be412e8c5b09fa183c15e81db075204bc0a68da7079e02e418a855b027d0036022802a80170a2c0024007808a049a002c1cd0001000e00e80d68003001c0018bf3000233540c28004800f000c5f98001009a013c0288053189e323c65c8cd1000e33342468040800f000c5f980511972014c66885d3009e323c0008cd50d2a1a3c66c8ded19b50016001800119aa1a5c3458ccd19b60184010801519a1000e001800119aa005c006800119aa1a4427c8cd88007000466a81590006323c056800d086a334400380050002002c02080271972117c02f809a800702b4006843519a200840008cd5000603fa006c00119aa00343488cd90d16336c34b8ccd0042333c08f8c8f003631fc005806702e20754755401b82f6006a006c007015a00042224007800233540ac80ad000233540058007099a136c0068026802f060c63f4007815a002c21c800119aa001c03f802909a21374084810f004e05fc0c18c8f18fe048c3e28dcb002e0c9c750821b00c9001e0058007004e000466a800d807e1a2c66d8327001900fe0058007004e000466a8249001b05fc647400788be02b421c8cd1007e1d646ff800d000e107402e805f191e0c8c65c4007800233542838509000e336a006c0ad087233440008cd500961414284800d191d012e056843919a209d420e804b1d563b6201fc0ad087e102466740218a0a000466a868b19b61a5c66680790a6202b401f8027081e117c66784090eba1c840108c8f0a12334421c80eb00090086031832702de0624010407980023354282868b0d221a5c66d8cd9199a3bac5ff40619dba2ffa01fc00119aa1414348869719b23334775800b17fd)) (q (ReplayFast.packedGroup 1 0x401b400380120014003400180060002003c003000d00065008df1000100262bd8000800f164c0004005898e0002001c083000300ac2fc80130022) (ReplayFast.packedGroup 0 0x1000a000c00640018366000c0008034800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24163 : (runProg 6 (evenMask 217) (s24163,get4 s24163 0) p24163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h78 h79 h80 h84 h103 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u51 := (R u60 (R u52 (R u20 Z2637 20) 52) 60)
  have u50 := (R u60 (R u52 (R u20 Z2643 20) 52) 60)
  have u56 := (R u60 (R u52 (R u20 Z2646 20) 52) 60)
  have u36 := (R u60 (R u52 (R u20 Z2648 20) 52) 60)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s24163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4034 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u52 (R u20 Z999 20) 52),(R Z5019 u36 36),(R u52 (R u20 Z999 20) 52),(R u52 (R u20 Z999 20) 52)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6807,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2777⟩,⟨⟨Z176,Z4403,Z176,Z176⟩,⟨Z1197,(R Z5612 u36 36),Z1197,Z1197⟩,⟨(R Z1972 u110 110),Z7204,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z3047 u124 124)⟩,⟨⟨Z380,Z4676,Z380,Z380⟩,⟨Z1358,Z5960,Z1358,Z1358⟩,⟨(R (R u106 Z2187 106) u110 110),Z7537,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3325⟩,⟨⟨(R u16 Z576 16),(R Z4862 u36 36),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1484 93),Z6456,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2420 109),Z3719⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4077,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,Z5426,Z1091,Z1091⟩,⟨(R (R Z1789 u36 36) u51 51),Z6887,(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,(R u103 Z2821 103)⟩,⟨⟨(R u65 Z232 65),Z4468,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1230,Z5693,Z1230,Z1230⟩,⟨(R u103 Z2026 103),(R Z7319 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u1 Z426 1),(R Z4716 u56 56),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,Z6036,Z1393,Z1393⟩,⟨Z2236,Z7570,Z2236,Z2236⟩,Z3505⟩,⟨⟨(R Z617 u80 80),(R Z4900 u56 56),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1507 29),Z6528,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2508 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4108 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,(R (R Z5469 u36 36) u56 56),Z1133,Z1133⟩,⟨Z1859,Z7011,Z1859,Z1859⟩,Z2882⟩,⟨⟨(R u78 Z287 78),Z4530,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u29 Z1260 29),Z5738,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2061 103),Z7493,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3211⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4750,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1416,Z6132,Z1416,Z1416⟩,⟨Z2277,Z7662,Z2277,Z2277⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4969 u36 36),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),(R Z6600 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2556 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4336,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1172,(R Z5538 u56 56),Z1172,Z1172⟩,⟨Z1927,(R Z7094 u64 64),Z1927,Z1927⟩,(R u106 Z2989 106)⟩,⟨⟨(R u103 Z336 103),(R (R Z4576 u36 36) u56 56),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1330,(R (R Z5784 u36 36) u56 56),Z1330,Z1330⟩,⟨(R Z2107 u42 42),Z7513,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3299⟩,⟨⟨Z547,Z4833,Z547,Z547⟩,⟨Z1440,Z6368,Z1440,Z1440⟩,⟨(R u109 Z2325 109),(R Z7781 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3639⟩,⟨⟨Z979,Z4993,Z979,Z979⟩,⟨Z1637,Z6696,Z1637,Z1637⟩,Z2731,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4046,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z1005 20) 52),(R Z5025 u56 56),(R u52 (R u20 Z1005 20) 52),(R u52 (R u20 Z1005 20) 52)⟩,⟨(R (R (R Z1733 u36 36) u42 42) u50 50),Z6815,(R (R (R Z1733 u36 36) u42 42) u50 50),(R (R (R Z1733 u36 36) u42 42) u50 50)⟩,Z2784⟩,⟨⟨Z185,Z4426,Z185,Z185⟩,⟨Z1201,(R Z5621 u56 56),Z1201,Z1201⟩,⟨(R u103 Z2006 103),Z7285,(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u60 (R u52 Z3054 52) 60)⟩,⟨⟨Z386,Z4691,Z386,Z386⟩,⟨Z1370,Z5984,Z1370,Z1370⟩,⟨Z2198,Z7542,Z2198,Z2198⟩,Z3351⟩,⟨⟨Z594,(R Z4867 u36 36),Z594,Z594⟩,⟨(R u93 Z1489 93),Z6476,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2456 u64 64),Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4083 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,Z5438,Z1111,Z1111⟩,⟨Z1799,Z6947,Z1799,Z1799⟩,(R u103 Z2830 103)⟩,⟨⟨Z263,Z4492,Z263,Z263⟩,⟨Z1237,Z5701,Z1237,Z1237⟩,⟨Z2030,Z7341,Z2030,Z2030⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z455 u77 77),Z4732,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1401,Z6064,Z1401,Z1401⟩,⟨Z2240,Z7578,Z2240,Z2240⟩,Z3528⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4954,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6544,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,(R u113 Z2512 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4118,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,(R Z5477 u56 56),Z1138,Z1138⟩,⟨(R Z1867 u116 116),Z7056,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z2891 u116 116)⟩,⟨⟨(R u78 Z291 78),Z4535,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1281 93),Z5746,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2065 103),Z7499,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3237⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4807,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u20 Z1421 20),(R Z6168 u64 64),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2286,(R Z7687 u64 64),Z2286,Z2286⟩,Z3593⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4975 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6620,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u113 Z2612 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4352,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1178,(R Z5555 u56 56),Z1178,Z1178⟩,⟨Z1937,Z7113,Z1937,Z1937⟩,(R u60 Z3000 60)⟩,⟨⟨Z353,(R Z4588 u36 36),Z353,Z353⟩,⟨Z1337,(R Z5807 u56 56),Z1337,Z1337⟩,⟨(R u106 Z2164 106),Z7518,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3306⟩,⟨⟨(R Z559 u79 79),(R Z4839 u36 36),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1460 u84 84),Z6404,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2337 45),Z7809,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3647⟩,⟨⟨(R Z985 u84 84),Z5001,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1647,(R Z6730 u64 64),Z1647,Z1647⟩,(R (R Z2755 u50 50) u56 56),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4064,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 (R u20 Z1009 20) 52),(R Z5043 u56 56),(R u52 (R u20 Z1009 20) 52),(R u52 (R u20 Z1009 20) 52)⟩,⟨(R u106 Z1753 106),Z6826,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2802⟩,⟨⟨(R Z191 u84 84),Z4448,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z1206 20),Z5646,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2015 103),Z7309,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u60 (R u52 Z3066 52) 60)⟩,⟨⟨Z395,(R Z4696 u56 56),Z395,Z395⟩,⟨Z1383,Z6000,Z1383,Z1383⟩,⟨Z2210,Z7550,Z2210,Z2210⟩,Z3382⟩,⟨⟨Z605,Z4889,Z605,Z605⟩,⟨(R u93 Z1495 93),(R Z6492 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R Z2482 u110 110),Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1118,(R Z5450 u56 56),Z1118,Z1118⟩,⟨Z1815,Z6951,Z1815,Z1815⟩,Z2868⟩,⟨⟨(R u78 Z275 78),(R Z4498 u56 56),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1247,(R Z5711 u36 36),Z1247,Z1247⟩,⟨(R (R (R Z2053 u36 36) u39 39) u56 56),Z7381,(R (R (R Z2053 u36 36) u39 39) u56 56),(R (R (R Z2053 u36 36) u39 39) u56 56)⟩,Z3195⟩,⟨⟨(R u78 Z486 78),Z4739,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1407,Z6084,Z1407,Z1407⟩,⟨(R u60 Z2252 60),Z7607,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3540⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4960,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1533 93),Z6564,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2516 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4318,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1145,Z5501,Z1145,Z1145⟩,⟨(R u45 Z1880 45),Z7084,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u15 Z308 15),Z4547,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1304,(R (R Z5757 u36 36) u56 56),Z1304,Z1304⟩,⟨Z2069,Z7503,Z2069,Z2069⟩,Z3259⟩,⟨⟨(R u15 Z519 15),Z4813,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u60 Z1426 60),Z6216,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2299 45),(R Z7726 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3615⟩,⟨⟨(R Z930 u84 84),(R Z4981 u36 36),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1581 93),Z6640,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2616 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4366,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1182,Z5593,Z1182,Z1182⟩,⟨Z1948,Z7126,Z1948,Z1948⟩,(R u60 Z3009 60)⟩,⟨⟨(R u16 Z358 16),Z4604,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1346,(R Z5853 u56 56),Z1346,Z1346⟩,⟨(R u106 Z2171 106),Z7522,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z563 u79 79),(R Z4849 u36 36),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6420,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z7817 u64 64),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3675⟩,⟨⟨(R u20 Z991 20),Z5007,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1656 u80 80),Z6793,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2764,(R Z4012 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4071,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),Z5050,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,(R Z6838 u64 64),Z1765,Z1765⟩,Z2817⟩,⟨⟨(R u1 Z206 1),Z4452,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u20 Z1213 20),(R Z5659 u56 56),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2022 103),Z7313,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z404 u80 80),Z4706,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1389,Z6020,Z1389,Z1389⟩,⟨Z2223,(R Z7563 u64 64),Z2223,Z2223⟩,Z3422⟩,⟨⟨(R Z612 u80 80),(R Z4894 u56 56),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1501 29),Z6508,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2487 u80 80) u110 110),Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4103,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1122,Z5462,Z1122,Z1122⟩,⟨Z1851,Z6963,Z1851,Z1851⟩,Z2875⟩,⟨⟨(R u78 Z282 78),(R Z4516 u36 36),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1252 u84 84),(R Z5716 u36 36),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u103 Z2057 103),Z7489,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3206⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4745,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1411,Z6116,Z1411,Z1411⟩,⟨(R u106 Z2270 106),Z7630,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3566⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4965,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨Z1553,Z6584,Z1553,Z1553⟩,(R u113 Z2521 113),Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4326,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1158,Z5516,Z1158,Z1158⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7088,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u60 Z2947 60)⟩,⟨⟨Z329,(R Z4556 u36 36),Z329,Z329⟩,⟨Z1315,(R Z5777 u36 36),Z1315,Z1315⟩,⟨Z2073,Z7509,Z2073,Z2073⟩,Z3292⟩,⟨⟨Z536,Z4827,Z536,Z536⟩,⟨(R u20 Z1430 20),(R Z6292 u64 64),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2319 109),Z7743,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3632⟩,⟨⟨Z934,Z4989,Z934,Z934⟩,⟨(R u93 Z1594 93),Z6680,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2708 113),Z3885⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4378,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1192,(R Z5604 u56 56),Z1192,Z1192⟩,⟨Z1962,Z7165,Z1962,Z1962⟩,Z3042⟩,⟨⟨(R u16 Z368 16),Z4616,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1353,(R Z5864 u56 56),Z1353,Z1353⟩,⟨(R u106 Z2182 106),Z7529,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3317⟩,⟨⟨Z568,(R Z4855 u56 56),Z568,Z568⟩,⟨(R u29 Z1473 29),Z6440,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),Z7846,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3691⟩,⟨⟨(R u20 Z995 20),(R Z5012 u36 36),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6801,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2773,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4036 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1001 20),(R Z5020 u36 36),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6808,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2781⟩,⟨⟨Z178,Z4414,Z178,Z178⟩,⟨Z1198,(R (R Z5613 u36 36) u56 56),Z1198,Z1198⟩,⟨(R Z1974 u110 110),Z7205,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R Z3048 u124 124)⟩,⟨⟨Z382,(R Z4679 u56 56),Z382,Z382⟩,⟨Z1360,Z5964,Z1360,Z1360⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z7538 u64 64),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3327⟩,⟨⟨(R u16 Z578 16),(R Z4863 u36 36),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1485 93),Z6460,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3724⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4078,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z5427 u56 56),Z1095,Z1095⟩,⟨(R u103 Z1796 103),Z6903,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2822⟩,⟨⟨(R u65 Z233 65),Z4470,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1231,(R Z5694 u56 56),Z1231,Z1231⟩,⟨(R u103 Z2027 103),Z7320,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z434 65),(R Z4718 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z6052,Z1394,Z1394⟩,⟨Z2237,Z7575,Z2237,Z2237⟩,Z3506⟩,⟨⟨(R u78 Z714 78),Z4903,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1509 29),(R Z6532 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2509 113),Z3771⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1134,(R Z5471 u36 36),Z1134,Z1134⟩,⟨Z1862,Z7029,Z1862,Z1862⟩,Z2886⟩,⟨⟨(R u78 Z288 78),Z4531,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u29 Z1261 29),(R Z5739 u56 56),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2062 103),Z7494,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u106 Z500 106),Z4800,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u60 Z1417 60),Z6140,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2279 106),(R Z7666 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3579⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4970,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),Z6604,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2557 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4346,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1174,Z5540,Z1174,Z1174⟩,⟨Z1928,Z7095,Z1928,Z1928⟩,(R u106 Z2991 106)⟩,⟨⟨(R u103 Z342 103),(R Z4583 u36 36),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1333,(R (R Z5785 u36 36) u56 56),Z1333,Z1333⟩,⟨(R u109 (R u106 Z2110 106) 109),Z7514,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3300⟩,⟨⟨Z548,(R Z4834 u56 56),Z548,Z548⟩,⟨Z1442,Z6372,Z1442,Z1442⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z7789,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3642⟩,⟨⟨Z980,Z4997,Z980,Z980⟩,⟨Z1639,Z6704,Z1639,Z1639⟩,Z2734,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4048,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1006 20),Z5027,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z6817 u64 64),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,Z2785⟩,⟨⟨(R Z188 u84 84),Z4427,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1202 20),(R Z5639 u56 56),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2009 103),(R Z7286 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u60 (R u52 Z3060 52) 60)⟩,⟨⟨Z389,Z4692,Z389,Z389⟩,⟨Z1380,Z5988,Z1380,Z1380⟩,⟨Z2199,Z7543,Z2199,Z2199⟩,Z3352⟩,⟨⟨Z599,Z4870,Z599,Z599⟩,⟨(R u93 Z1490 93),Z6480,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2466,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4084 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R Z5439 u56 56),Z1114,Z1114⟩,⟨Z1800,Z6948,Z1800,Z1800⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z268 u14 14),Z4494,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1241,(R Z5703 u56 56),Z1241,Z1241⟩,⟨Z2045,(R Z7342 u64 64),Z2045,Z2045⟩,(R Z3181 u64 64)⟩,⟨⟨Z459,Z4736,Z459,Z459⟩,⟨Z1403,Z6068,Z1403,Z1403⟩,⟨Z2241,Z7583,Z2241,Z2241⟩,Z3530⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4955,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1530 93),Z6552,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2513 113),Z3816⟩⟩,⟨⟨⟨Z88,Z4119,Z88,Z88⟩,⟨Z1140,Z5479,Z1140,Z1140⟩,⟨(R Z1868 u116 116),Z7066,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R Z2892 u116 116)⟩,⟨⟨(R u78 Z293 78),Z4536,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1286 93),(R Z5748 u56 56),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2066 103),(R Z7500 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z3242⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4808,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6184,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R Z2293 u124 124),Z7707,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4977,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),Z6624,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2613 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4354 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1179,(R Z5577 u56 56),Z1179,Z1179⟩,⟨Z1940,Z7116,Z1940,Z1940⟩,(R u60 Z3002 60)⟩,⟨⟨Z354,Z4598,Z354,Z354⟩,⟨Z1343,Z5810,Z1343,Z1343⟩,⟨(R u106 Z2165 106),Z7519,(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3310⟩,⟨⟨(R Z560 u79 79),Z4843,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6408,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2382,Z7810,Z2382,Z2382⟩,Z3649⟩,⟨⟨(R Z986 u84 84),(R Z5002 u36 36),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1650,Z6734,Z1650,Z1650⟩,(R (R Z2757 u50 50) u56 56),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4066,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1010 20),Z5045,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u106 Z1755 106),(R Z6828 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R (R Z2810 u39 39) u51 51) u56 56)⟩,⟨⟨(R Z192 u84 84),Z4449,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z1207 20),(R Z5648 u56 56),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2016 103),Z7310,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u60 (R u52 Z3067 52) 60)⟩,⟨⟨Z398,Z4702,Z398,Z398⟩,⟨Z1384,Z6004,Z1384,Z1384⟩,⟨Z2211,(R Z7551 u64 64),Z2211,Z2211⟩,Z3385⟩,⟨⟨Z606,(R Z4890 u56 56),Z606,Z606⟩,⟨(R u93 Z1497 93),Z6496,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R Z2483 u80 80) u110 110),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4099,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1119,(R Z5454 u36 36),Z1119,Z1119⟩,⟨Z1846,Z6952,Z1846,Z1846⟩,Z2869⟩,⟨⟨Z276,Z4506,Z276,Z276⟩,⟨(R Z1248 u84 84),(R Z5712 u36 36),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R (R Z2054 u39 39) u56 56),Z7390,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,Z3197⟩,⟨⟨Z488,Z4740,Z488,Z488⟩,⟨Z1408,Z6088,Z1408,Z1408⟩,⟨(R u60 Z2261 60),(R Z7611 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3559⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4961,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z6568 u64 64),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u113 Z2517 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4319,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1146,Z5502,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7085,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u15 Z314 15),Z4548,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1307,(R Z5759 u36 36),Z1307,Z1307⟩,⟨Z2070,Z7504,Z2070,Z2070⟩,Z3260⟩,⟨⟨(R u15 Z524 15),Z4821,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u20 Z1427 20),(R Z6232 u64 64),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2303 45),(R Z7731 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3617⟩,⟨⟨(R Z931 u84 84),Z4982,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1583 93),Z6644,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2617 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4368,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1183,(R Z5598 u36 36),Z1183,Z1183⟩,⟨Z1949,(R Z7127 u64 64),Z1949,Z1949⟩,Z3018⟩,⟨⟨Z360,(R Z4606 u56 56),Z360,Z360⟩,⟨Z1347,Z5855,Z1347,Z1347⟩,⟨(R u106 Z2176 106),Z7523,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3314⟩,⟨⟨Z565,Z4850,Z565,Z565⟩,⟨(R (R Z1465 u84 84) u124 124),Z6424,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2394 45),Z7825,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3677⟩,⟨⟨(R u20 Z992 20),(R Z5008 u56 56),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1657 u80 80),Z6794,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2768,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4072,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R Z5052 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R Z1786 u36 36) u39 39) u51 51),(R Z6862 u64 64),(R (R (R Z1786 u36 36) u39 39) u51 51),(R (R (R Z1786 u36 36) u39 39) u51 51)⟩,Z2818⟩,⟨⟨(R u65 Z221 65),(R Z4454 u56 56),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1215,(R Z5667 u36 36),Z1215,Z1215⟩,⟨(R u103 Z2023 103),Z7315,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z405 u80 80),Z4707,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1390,Z6024,Z1390,Z1390⟩,⟨Z2224,Z7564,Z2224,Z2224⟩,Z3427⟩,⟨⟨(R Z613 u80 80),Z4896,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1502 29),Z6516,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R (R u49 Z2505 49) u50 50) u51 51),Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1124,(R Z5464 u36 36),Z1124,Z1124⟩,⟨Z1853,(R Z6970 u64 64),Z1853,Z1853⟩,Z2876⟩,⟨⟨(R u78 Z284 78),Z4518,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1253 u84 84),Z5720,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u103 Z2058 103),Z7490,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u106 Z495 106),Z4746,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1412,Z6120,Z1412,Z1412⟩,⟨(R u106 Z2272 106),Z7633,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3572⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4966,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 Z1554 29),Z6588,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2553 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4327,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,Z5527,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7090,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2953⟩,⟨⟨(R u103 Z330 103),(R Z4570 u36 36),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1322,(R (R Z5779 u36 36) u56 56),Z1322,Z1322⟩,⟨Z2074,Z7510,Z2074,Z2074⟩,Z3293⟩,⟨⟨Z541,(R Z4828 u36 36),Z541,Z541⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6352,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2320 109),Z7761,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3633⟩,⟨⟨Z936,Z4990,Z936,Z936⟩,⟨(R Z1604 u79 79),Z6684,(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u113 Z2714 113),Z3886⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4384 u36 36),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1193,Z5606,Z1193,Z1193⟩,⟨Z1963,Z7174,Z1963,Z1963⟩,Z3043⟩,⟨⟨Z369,Z4618,Z369,Z369⟩,⟨Z1354,(R Z5865 u56 56),Z1354,Z1354⟩,⟨(R (R u106 Z2183 106) u110 110),Z7531,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3318⟩,⟨⟨Z569,Z4857,Z569,Z569⟩,⟨(R u29 Z1474 29),Z6444,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3703⟩,⟨⟨(R u52 (R u20 Z996 20) 52),(R Z5015 u36 36),(R u52 (R u20 Z996 20) 52),(R u52 (R u20 Z996 20) 52)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6803,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2774,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4042,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 (R u20 Z1002 20) 52),Z5023,(R u52 (R u20 Z1002 20) 52),(R u52 (R u20 Z1002 20) 52)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6810,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2782⟩,⟨⟨Z180,Z4418,Z180,Z180⟩,⟨Z1199,(R Z5616 u36 36),Z1199,Z1199⟩,⟨(R Z1975 u110 110),Z7207,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z3049 u124 124)⟩,⟨⟨Z383,Z4686,Z383,Z383⟩,⟨Z1368,Z5968,Z1368,Z1368⟩,⟨Z2189,Z7539,Z2189,Z2189⟩,Z3333⟩,⟨⟨(R u16 Z583 16),(R (R Z4864 u36 36) u56 56),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1486 93),Z6464,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2435,Z3725⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4079,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,Z5432,Z1096,Z1096⟩,⟨(R u103 Z1797 103),Z6918,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u103 Z2823 103)⟩,⟨⟨(R Z244 u77 77),(R Z4476 u36 36),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1235,(R Z5698 u56 56),Z1235,Z1235⟩,⟨(R u103 Z2028 103),Z7330,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z440 65),Z4730,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,Z6056,Z1395,Z1395⟩,⟨Z2238,Z7576,Z2238,Z2238⟩,Z3510⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4952,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1527 93),Z6536,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2510 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1135,(R Z5472 u36 36),Z1135,Z1135⟩,⟨(R Z1865 u116 116),Z7039,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R Z2887 u116 116)⟩,⟨⟨Z289,Z4533,Z289,Z289⟩,⟨(R u29 Z1267 29),(R Z5743 u56 56),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2063 103),Z7496,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u106 Z501 106),Z4802,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u20 Z1418 20),Z6152,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u106 Z2281 106),Z7671,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4973,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6612,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R u113 Z2558 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4350,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1175,(R Z5546 u36 36),Z1175,Z1175⟩,⟨Z1934,(R Z7106 u64 64),Z1934,Z1934⟩,(R Z2994 u124 124)⟩,⟨⟨(R u103 Z345 103),(R Z4584 u36 36),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1335,(R Z5788 u36 36),Z1335,Z1335⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7515,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3304⟩,⟨⟨Z554,Z4836,Z554,Z554⟩,⟨Z1445,Z6384,Z1445,Z1445⟩,⟨(R u45 Z2331 45),(R Z7796 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3644⟩,⟨⟨(R Z983 u84 84),(R Z4998 u56 56),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1641,(R Z6708 u64 64),Z1641,Z1641⟩,Z2743,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4062,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z1007 20) 52),Z5028,(R u52 (R u20 Z1007 20) 52),(R u52 (R u20 Z1007 20) 52)⟩,⟨(R (R (R Z1736 u36 36) u42 42) u50 50),Z6819,(R (R (R Z1736 u36 36) u42 42) u50 50),(R (R (R Z1736 u36 36) u42 42) u50 50)⟩,Z2786⟩,⟨⟨Z189,(R Z4432 u36 36),Z189,Z189⟩,⟨Z1203,(R Z5643 u56 56),Z1203,Z1203⟩,⟨(R u103 Z2010 103),Z7307,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u60 (R u52 Z3061 52) 60)⟩,⟨⟨Z391,(R Z4694 u56 56),Z391,Z391⟩,⟨Z1381,Z5992,Z1381,Z1381⟩,⟨Z2205,Z7544,Z2205,Z2205⟩,Z3373⟩,⟨⟨Z600,Z4871,Z600,Z600⟩,⟨(R u93 Z1492 93),Z6484,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2467,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4086,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1116,Z5441,Z1116,Z1116⟩,⟨(R u103 Z1808 103),Z6949,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u103 Z2833 103)⟩,⟨⟨(R Z269 u14 14),Z4495,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1242,(R Z5704 u56 56),Z1242,Z1242⟩,⟨(R (R (R Z2051 u36 36) u39 39) u56 56),Z7372,(R (R (R Z2051 u36 36) u39 39) u56 56),(R (R (R Z2051 u36 36) u39 39) u56 56)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4737,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1404,Z6072,Z1404,Z1404⟩,⟨Z2242,Z7586,Z2242,Z2242⟩,Z3531⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z4956 u36 36),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 Z1531 93),Z6556,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2514 113),Z3820⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4120,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1142,Z5494,Z1142,Z1142⟩,⟨(R Z1869 u116 116),Z7082,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u49 Z2895 49)⟩,⟨⟨Z296,(R Z4538 u56 56),Z296,Z296⟩,⟨(R u93 Z1292 93),Z5752,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z7501,Z2067,Z2067⟩,Z3243⟩,⟨⟨Z512,(R Z4809 u56 56),Z512,Z512⟩,⟨(R u60 Z1423 60),Z6192,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2297 45),(R Z7711 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3613⟩,⟨⟨(R u20 Z894 20),Z4978,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z6628 u64 64),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R u113 Z2614 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4356 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1180,Z5579,Z1180,Z1180⟩,⟨Z1943,Z7121,Z1943,Z1943⟩,(R u60 Z3005 60)⟩,⟨⟨(R u16 Z355 16),Z4602,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1344,(R Z5812 u56 56),Z1344,Z1344⟩,⟨(R u106 Z2166 106),Z7520,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z3311 u124 124)⟩,⟨⟨(R Z561 u79 79),Z4844,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R Z1462 u124 124),Z6412,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2383 45),(R Z7811 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3651⟩,⟨⟨Z988,Z5003,Z988,Z988⟩,⟨(R Z1653 u80 80),Z6737,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2762,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R Z5047 u56 56),Z1042,Z1042⟩,⟨(R u106 Z1756 106),Z6829,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2815⟩,⟨⟨(R Z193 u84 84),Z4450,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1209,(R Z5649 u56 56),Z1209,Z1209⟩,⟨(R u103 Z2019 103),Z7311,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z401 u80 80),Z4703,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1385,Z6012,Z1385,Z1385⟩,⟨Z2212,Z7559,Z2212,Z2212⟩,Z3386⟩,⟨⟨Z607,Z4892,Z607,Z607⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6500,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R (R Z2484 u80 80) u110 110),Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4101,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1120,Z5459,Z1120,Z1120⟩,⟨Z1848,Z6957,Z1848,Z1848⟩,Z2870⟩,⟨⟨Z277,Z4510,Z277,Z277⟩,⟨(R Z1249 u84 84),(R (R Z5713 u36 36) u56 56),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R (R (R Z2055 u36 36) u39 39) u56 56),(R Z7391 u64 64),(R (R (R Z2055 u36 36) u39 39) u56 56),(R (R (R Z2055 u36 36) u39 39) u56 56)⟩,Z3199⟩,⟨⟨(R u106 Z489 106),(R Z4741 u36 36),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1409,Z6092,Z1409,Z1409⟩,⟨(R (R Z2264 u36 36) u42 42),Z7625,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3563⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z4962 u56 56),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1535 93),Z6572,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2518 113),Z3858⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4320,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,(R Z5504 u56 56),Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z7086,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u15 Z317 15),Z4550,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1309,(R Z5774 u36 36),Z1309,Z1309⟩,⟨Z2071,Z7505,Z2071,Z2071⟩,Z3261⟩,⟨⟨(R u15 Z530 15),(R Z4822 u56 56),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6244,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7732 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3619⟩,⟨⟨(R Z932 u84 84),Z4986,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1590 93),Z6648,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2681,Z3883⟩⟩,⟨⟨⟨Z141,Z4370,Z141,Z141⟩,⟨Z1186,Z5599,Z1186,Z1186⟩,⟨Z1950,Z7155,Z1950,Z1950⟩,Z3037⟩,⟨⟨(R u16 Z362 16),(R Z4608 u56 56),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1348,Z5856,Z1348,Z1348⟩,⟨(R u106 Z2177 106),Z7524,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u16 Z566 16),Z4853,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1469 29),Z6432,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z7826 u64 64),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3689⟩,⟨⟨(R u52 (R u20 Z993 20) 52),Z5010,(R u52 (R u20 Z993 20) 52),(R u52 (R u20 Z993 20) 52)⟩,⟨(R Z1658 u80 80),Z6795,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2771,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4074,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R Z5053 u56 56),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6876,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,(R u103 Z2819 103)⟩,⟨⟨(R u65 Z226 65),Z4462,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1218 20),Z5675,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2024 103),Z7316,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z406,Z4708,Z406,Z406⟩,⟨Z1391,(R Z6028 u64 64),Z1391,Z1391⟩,⟨Z2225,Z7567,Z2225,Z2225⟩,Z3460⟩,⟨⟨(R Z614 u80 80),Z4897,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1504 29),Z6520,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2506 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4106 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1125,(R Z5467 u36 36),Z1125,Z1125⟩,⟨Z1855,Z6974,Z1855,Z1855⟩,Z2880⟩,⟨⟨Z285,Z4519,Z285,Z285⟩,⟨Z1254,(R Z5721 u56 56),Z1254,Z1254⟩,⟨(R u103 Z2059 103),Z7491,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u78 Z496 78),(R Z4747 u56 56),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1413,Z6124,Z1413,Z1413⟩,⟨Z2273,Z7641,Z2273,Z2273⟩,Z3574⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4967,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1555 29),Z6592,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2554 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4332 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1169,(R Z5532 u36 36),Z1169,Z1169⟩,⟨(R u109 Z1917 109),Z7092,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u60 Z2959 60)⟩,⟨⟨Z332,(R Z4571 u36 36),Z332,Z332⟩,⟨Z1328,(R Z5781 u36 36),Z1328,Z1328⟩,⟨Z2075,(R Z7511 u64 64),Z2075,Z2075⟩,Z3294⟩,⟨⟨Z542,Z4829,Z542,Z542⟩,⟨(R u60 Z1432 60),Z6356,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2322 109),Z7771,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3635⟩,⟨⟨(R u20 Z941 20),Z4991,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1606,(R Z6688 u64 64),Z1606,Z1606⟩,(R u113 Z2719 113),Z3974⟩⟩,⟨⟨⟨Z172,Z4388,Z172,Z172⟩,⟨Z1195,Z5607,Z1195,Z1195⟩,⟨Z1969,Z7202,Z1969,Z1969⟩,Z3044⟩,⟨⟨Z372,Z4620,Z372,Z372⟩,⟨Z1355,Z5868,Z1355,Z1355⟩,⟨(R (R u106 Z2184 106) u110 110),Z7532,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3319⟩,⟨⟨(R u16 Z570 16),Z4858,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1477 29),(R Z6448 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2411 109),Z3716⟩,⟨⟨(R u20 Z997 20),(R Z5016 u36 36),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6805 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2775,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4044,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 (R u20 Z1004 20) 52),Z5024,(R u52 (R u20 Z1004 20) 52),(R u52 (R u20 Z1004 20) 52)⟩,⟨Z1712,Z6813,Z1712,Z1712⟩,Z2783⟩,⟨⟨Z182,Z4422,Z182,Z182⟩,⟨Z1200,Z5620,Z1200,Z1200⟩,⟨(R Z1976 u110 110),Z7208,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z3050 u124 124)⟩,⟨⟨Z385,Z4687,Z385,Z385⟩,⟨Z1369,Z5980,Z1369,Z1369⟩,⟨Z2197,Z7541,Z2197,Z2197⟩,Z3339⟩,⟨⟨Z593,(R Z4866 u36 36),Z593,Z593⟩,⟨(R u93 Z1488 93),Z6468,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u16 Z2453 16),Z3726⟩⟩,⟨⟨⟨Z35,Z4080,Z35,Z35⟩,⟨Z1108,(R Z5433 u36 36),Z1108,Z1108⟩,⟨(R u103 Z1798 103),Z6946,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u103 Z2827 103)⟩,⟨⟨Z247,Z4480,Z247,Z247⟩,⟨Z1236,Z5700,Z1236,Z1236⟩,⟨(R u103 Z2029 103),Z7332,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3158⟩,⟨⟨(R u65 Z446 65),Z4731,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,Z6060,Z1396,Z1396⟩,⟨Z2239,(R Z7577 u64 64),Z2239,Z2239⟩,Z3527⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4953,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1528 93),Z6540,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2511 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1137,Z5476,Z1137,Z1137⟩,⟨Z1866,Z7054,Z1866,Z1866⟩,(R Z2889 u116 116)⟩,⟨⟨(R u78 Z290 78),Z4534,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1278,Z5745,Z1278,Z1278⟩,⟨(R u103 Z2064 103),Z7498,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z502 78),(R Z4803 u36 36),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u60 Z1420 60),Z6156,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2283 106),Z7680,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4974,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z6616,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2574 u116 116),Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4351,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1177,Z5554,Z1177,Z1177⟩,⟨Z1936,Z7107,Z1936,Z1936⟩,Z2999⟩,⟨⟨(R Z347 u79 79),(R Z4587 u36 36),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1336,(R Z5803 u56 56),Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z7517,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3305⟩,⟨⟨Z558,Z4837,Z558,Z558⟩,⟨Z1451,(R Z6400 u64 64),Z1451,Z1451⟩,⟨(R u45 Z2332 45),(R Z7802 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3645⟩,⟨⟨(R Z984 u84 84),Z5000,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1645,(R Z6712 u64 64),Z1645,Z1645⟩,Z2754,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4063,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u20 Z1008 20) 52),Z5042,(R u52 (R u20 Z1008 20) 52),(R u52 (R u20 Z1008 20) 52)⟩,⟨(R u106 Z1749 106),Z6821,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2787⟩,⟨⟨(R Z190 u84 84),Z4434,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1204,Z5645,Z1204,Z1204⟩,⟨(R u103 Z2011 103),Z7308,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u60 Z3062 60)⟩,⟨⟨Z392,(R Z4695 u56 56),Z392,Z392⟩,⟨Z1382,Z5996,Z1382,Z1382⟩,⟨Z2209,(R Z7545 u64 64),Z2209,Z2209⟩,Z3375⟩,⟨⟨Z601,(R Z4872 u56 56),Z601,Z601⟩,⟨(R u93 Z1493 93),Z6488,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2478,Z3737⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4087,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1117,Z5449,Z1117,Z1117⟩,⟨(R u103 Z1809 103),Z6950,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2835⟩,⟨⟨Z270,Z4496,Z270,Z270⟩,⟨Z1243,(R Z5708 u36 36),Z1243,Z1243⟩,⟨(R (R Z2052 u36 36) u39 39),(R Z7376 u64 64),(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,Z3183⟩,⟨⟨(R Z483 u42 42),Z4738,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1406,Z6076,Z1406,Z1406⟩,⟨(R u60 Z2248 60),(R Z7587 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3536⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4957,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6560,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u113 Z2515 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4314,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1143,(R Z5499 u56 56),Z1143,Z1143⟩,⟨(R Z1870 u116 116),Z7083,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u113 Z2921 113)⟩,⟨⟨Z300,Z4546,Z300,Z300⟩,⟨(R u93 Z1293 93),(R Z5756 u36 36),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2068,Z7502,Z2068,Z2068⟩,Z3258⟩,⟨⟨(R u15 Z518 15),Z4811,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u20 Z1424 20),Z6208,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2298 45),Z7725,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3614⟩,⟨⟨Z900,Z4980,Z900,Z900⟩,⟨(R u93 Z1580 93),Z6636,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2615 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4362,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,Z5580,Z1181,Z1181⟩,⟨Z1947,Z7125,Z1947,Z1947⟩,(R u60 Z3006 60)⟩,⟨⟨Z357,Z4603,Z357,Z357⟩,⟨Z1345,(R Z5813 u56 56),Z1345,Z1345⟩,⟨(R u106 Z2170 106),(R Z7521 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R Z3312 u124 124)⟩,⟨⟨Z562,(R Z4845 u56 56),Z562,Z562⟩,⟨(R (R Z1463 u84 84) u124 124),Z6416,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2385 45),(R Z7816 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3671⟩,⟨⟨(R u20 Z990 20),Z5006,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1655 u80 80),Z6770,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2763,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z5049,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,Z6834,Z1761,Z1761⟩,(R u103 Z2816 103)⟩,⟨⟨(R u1 Z195 1),Z4451,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1212 20),Z5658,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2021 103),Z7312,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u60 (R u52 Z3072 52) 60)⟩,⟨⟨(R Z403 u80 80),Z4704,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1388,Z6016,Z1388,Z1388⟩,⟨Z2221,(R Z7560 u64 64),Z2221,Z2221⟩,Z3417⟩,⟨⟨Z611,Z4893,Z611,Z611⟩,⟨Z1500,Z6504,Z1500,Z1500⟩,(R (R Z2485 u80 80) u110 110),Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4102,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1121,(R Z5460 u56 56),Z1121,Z1121⟩,⟨Z1849,(R Z6958 u64 64),Z1849,Z1849⟩,Z2874⟩,⟨⟨(R u78 Z281 78),Z4512,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1251,(R Z5715 u36 36),Z1251,Z1251⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z7397 u64 64),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,Z3202⟩,⟨⟨(R u78 Z491 78),Z4742,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1410,Z6096,Z1410,Z1410⟩,⟨(R u106 Z2269 106),(R Z7626 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3564⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4964,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6576,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,(R u113 Z2519 113),Z3859⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4322,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,Z5510,Z1155,Z1155⟩,⟨(R u109 Z1906 109),Z7087,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2946⟩,⟨⟨(R Z323 u39 39),(R Z4553 u36 36),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1311,(R (R Z5775 u36 36) u56 56),Z1311,Z1311⟩,⟨Z2072,Z7507,Z2072,Z2072⟩,Z3263⟩,⟨⟨(R u15 Z531 15),Z4824,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u60 Z1429 60),Z6252,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2318 109),(R Z7740 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3620⟩,⟨⟨(R Z933 u84 84),(R Z4987 u56 56),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1592 93),(R Z6652 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2682 49),Z3884⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4374,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1187,Z5603,Z1187,Z1187⟩,⟨Z1957,Z7156,Z1957,Z1957⟩,Z3038⟩,⟨⟨Z366,Z4615,Z366,Z366⟩,⟨Z1349,(R Z5859 u56 56),Z1349,Z1349⟩,⟨(R u106 Z2178 106),Z7528,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3316 u124 124)⟩,⟨⟨Z567,Z4854,Z567,Z567⟩,⟨(R u29 Z1470 29),Z6436,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z7831 u64 64),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3690⟩,⟨⟨(R u20 Z994 20),Z5011,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6798,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2772,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4075,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z5056,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z1788 u36 36) u39 39) u51 51),(R Z6877 u64 64),(R (R (R Z1788 u36 36) u39 39) u51 51),(R (R (R Z1788 u36 36) u39 39) u51 51)⟩,Z2820⟩,⟨⟨(R u65 Z227 65),Z4466,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1229,(R Z5676 u56 56),Z1229,Z1229⟩,⟨(R u103 Z2025 103),Z7318,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u1 Z408 1),(R Z4714 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1392,Z6032,Z1392,Z1392⟩,⟨Z2235,Z7568,Z2235,Z2235⟩,Z3465⟩,⟨⟨(R Z616 u80 80),(R Z4899 u56 56),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1505 29),Z6524,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2507 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4107 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1132,(R Z5468 u36 36),Z1132,Z1132⟩,⟨Z1857,Z6984,Z1857,Z1857⟩,Z2881⟩,⟨⟨Z286,Z4520,Z286,Z286⟩,⟨(R u29 Z1255 29),Z5723,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2060 103),Z7492,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u78 Z497 78),Z4749,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u20 Z1415 20),Z6128,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2275,(R Z7642 u64 64),Z2275,Z2275⟩,Z3575⟩,⟨⟨(R u16 Z794 16),Z4968,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6596,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u113 Z2555 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4334,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1170,Z5537,Z1170,Z1170⟩,⟨Z1924,Z7093,Z1924,Z1924⟩,(R u106 Z2978 106)⟩,⟨⟨(R u103 Z333 103),(R Z4572 u36 36),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1329,(R Z5782 u36 36),Z1329,Z1329⟩,⟨Z2076,Z7512,Z2076,Z2076⟩,Z3298⟩,⟨⟨Z546,Z4832,Z546,Z546⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6360,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2323 109),(R Z7775 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3637⟩,⟨⟨(R Z962 u51 51),(R Z4992 u36 36),(R Z962 u51 51),(R Z962 u51 51)⟩,⟨(R Z1628 u64 64),Z6692,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2720 113),Z3975⟩⟩,⟨⟨⟨Z174,Z4402,Z174,Z174⟩,⟨Z1196,(R Z5611 u36 36),Z1196,Z1196⟩,⟨(R Z1971 u110 110),Z7203,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u16 Z373 16),Z4675,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1356,Z5956,Z1356,Z1356⟩,⟨(R (R u106 Z2185 106) u110 110),Z7536,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3320⟩,⟨⟨(R u16 Z572 16),(R Z4859 u36 36),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6452,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3718⟩,⟨⟨(R u52 (R u20 Z998 20) 52),(R (R Z5017 u36 36) u56 56),(R u52 (R u20 Z998 20) 52),(R u52 (R u20 Z998 20) 52)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6806,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2776,Z4032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24163 ok24163)
