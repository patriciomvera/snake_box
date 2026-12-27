import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s33252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 972878684850651272) (lf 819749701120606252) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107957927) (lf 7379562407478526738462) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443449493) (lf 792723703900438542) (lf 16443449493) (lf 16443449493))) (node (node (lf 22541129293831) (lf 3506491) (lf 22541129293831) (lf 22541129293831)) (node (lf 88858040197222780681601030) (lf 8264825971336519286800) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564861) (lf 7379562416274619760686) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 129753513033766) (lf 1843297) (lf 1843297))) (node (node (lf 9961448974183116652550) (lf 3252619) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 24741897609229) (lf 6198817661073102192664) (lf 24741897609229) (lf 24741897609229)) (node (lf 614467) (lf 1044920335768289302) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 17181884534) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537312389) (lf 94568940011564) (lf 10537312389) (lf 10537312389)) (node (lf 106114751766673) (lf 1008898685977493544) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912455598217) (lf 6789149491433807593480) (lf 114912455598217) (lf 114912455598217)) (node (lf 958579) (lf 1071965574777389126) (lf 958579) (lf 958579)))) (node (node (node (lf 1335443) (lf 3195157) (lf 1335443) (lf 1335443)) (node (lf 10551960982613777399830) (lf 1008901980485607470) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9076653869361651826838) (lf 783718701655769128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 129752305074196) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 84122371432581) (lf 3162439) (lf 84122371432581) (lf 84122371432581)) (node (lf 22542605918217) (lf 7379409277394614468624) (lf 22542605918217) (lf 22542605918217)) (node (lf 499765) (lf 864790092018352180) (lf 499765) (lf 499765)) (node (lf 106994141370981130044981282) (lf 108863999754296) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304007577765) (lf 6641602569237720039448) (lf 130304007577765) (lf 130304007577765)) (node (lf 1613957) (lf 16375513115) (lf 1613957) (lf 1613957)) (node (lf 1049465172316979368) (lf 1071953479344177188) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87421443301523) (lf 109964250284104) (lf 87421443301523) (lf 87421443301523)) (node (lf 16308953267) (lf 95667981516846) (lf 16308953267) (lf 16308953267)) (node (lf 15906513037) (lf 7305793433487435923464) (lf 15906513037) (lf 15906513037)) (node (lf 16577781975) (lf 9003074058645175894072) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 1008906383028650038) (lf 1351717) (lf 1351717)) (node (lf 31339638497305) (lf 7379481350381815316524) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348761) (lf 135249997512726) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 9597722763) (lf 3359067) (lf 9597722763) (lf 9597722763)) (node (lf 128104984289447) (lf 7895990169053459496976) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953575607) (lf 7896107289032050409536) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 17181474884) (lf 1876069) (lf 1876069))) (node (node (lf 114910844559501) (lf 864780748316999696) (lf 114910844559501) (lf 114910844559501)) (node (lf 11142112669538808283150) (lf 810731503327019032) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933166964805) (lf 1098979474550980664) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726061) (lf 8560181053094384680996) (lf 15906726061) (lf 15906726061))) (node (node (lf 7896026202252887867526) (lf 810737553727979550) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973740197) (lf 1008916278163537992) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 11812306956) (lf 1712209) (lf 1712209)) (lf 1693418338862694456))) (node (node (node (lf 2617434119) (lf 3359023) (lf 2617434119) (lf 2617434119)) (node (lf 99517145063557) (lf 109958679560259) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115288604825) (lf 7896107278036934131756) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564270233) (lf 107763145932836) (lf 14564270233) (lf 14564270233))) (node (node (lf 95117487743109) (lf 3309929) (lf 95117487743109) (lf 95117487743109)) (node (lf 8560081976655523119240) (lf 8265042144118633463824) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 175926223011896) (lf 936833943771676680) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443547813) (lf 130856380121176) (lf 16443547813) (lf 16443547813))) (node (node (lf 10182836929063844724740) (lf 810731500307120152) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 131403384971407) (lf 774706007795662878) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933703852041) (lf 91268592222216) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856946257) (lf 8707908129171172032550) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573028832560988168) (lf 89620801781790) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9002857885867424759956) (lf 774706004842872862) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206673) (lf 891809492638416908) (lf 15101206673) (lf 15101206673)) (lf 16510730430)))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 1106053) (lf 1106053)) (node (lf 1286299) (lf 900814488306475052) (lf 1286299) (lf 1286299)) (node (lf 135802505339063) (lf 7896107270340352737310) (lf 135802505339063) (lf 135802505339063)) (node (lf 134154915823764) (lf 8560027918612425900046) (lf 134154915823764) (lf 134154915823764))) (node (node (lf 40133852274697) (lf 3408193) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 774704907478728720) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564851) (lf 7896107279136445759534) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348688) (lf 12349472824) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 87420906365063) (lf 3449251) (lf 87420906365063) (lf 87420906365063)) (node (lf 11068316684945203691532) (lf 7084261376612771282968) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728707) (lf 1441947) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 7305658340891777351716) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 95667981148206) (lf 1237015) (lf 1237015)) (node (lf 797232803100295312) (lf 819749700650844204) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 128107668971721) (lf 882802293115224072) (lf 128107668971721) (lf 128107668971721)) (node (lf 958517) (lf 140751448440912) (lf 958517) (lf 958517)))) (node (node (node (lf 872488965) (lf 3277079) (lf 872488965) (lf 872488965)) (node (lf 87421510402190) (lf 864790095440904244) (lf 87421510402190) (lf 87421510402190)) (node (lf 31339772813353) (lf 8264961092519480180776) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415255) (lf 792723704303091732) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 92919001391241) (lf 3293511) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241161) (lf 6641584550441164013584) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953559197) (lf 8265105214304626065460) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 129754720993336) (lf 1876163) (lf 1876163))) (node (node (lf 44531361898505) (lf 684626312694005776) (lf 44531361898505) (lf 44531361898505)) (node (lf 130304812884109) (lf 8264916047727113371672) (lf 130304812884109) (lf 130304812884109)) (node (lf 12027736542807803314182) (lf 2097179) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449976939) (lf 7305739405685070168100) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171548823) (lf 123155772080163) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638579237) (lf 963869286773473332) (lf 31339638579237) (lf 31339638579237)) (node (lf 15839395980) (lf 7674737322161552801800) (lf 15839395980) (lf 15839395980)) (node (lf 7986913385) (lf 8560181070686570725444) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 13221601413) (lf 13221601413)) (node (lf 29139809902597) (lf 900825483422752832) (lf 29139809902597) (lf 29139809902597)) (node (lf 4362543145) (lf 7084360466799689891884) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 6789140491931134230550) (lf 6510288969) (lf 6510288969))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 101716705222821) (lf 7084360451406527102992) (lf 101716705222821) (lf 101716705222821)) (node (lf 12819292335) (lf 963875880890449984) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 129755660517446) (lf 7315693637) (lf 7315693637))) (node (node (lf 936845489248256136) (lf 1008885487811190800) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11142328850567594819598) (lf 819738702581776408) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 57729796874311) (lf 1044949473161969744) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856929839) (lf 8560262117887677497380) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 13745439023113) (lf 864780749256523806) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702322573477) (lf 123155772211296) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192721) (lf 114358605185036) (lf 62128917192721) (lf 62128917192721)) (lf 208914994790460))) (node (node (node (lf 10134560903) (lf 3506479) (lf 10134560903) (lf 10134560903)) (node (lf 125906229502117) (lf 117655261069379) (lf 125906229502117) (lf 125906229502117)) (node (lf 864792845495894168) (lf 1008900882047959084) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761939) (lf 127554355527716) (lf 761939) (lf 761939))) (node (node (lf 11611021453) (lf 3309933) (lf 11611021453) (lf 11611021453)) (node (lf 1400875) (lf 1008885488885170192) (lf 1400875) (lf 1400875)) (node (lf 106115557171377) (lf 828747552983023628) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047274535) (lf 129757942218856) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516071190675) (lf 900803493190197272) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781442908838841073806) (lf 864778000343236638) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 99135754527527676485861384) (lf 108860778528776) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1657386792662171728) (lf 1044936280431722552) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 119307280507029) (lf 810740302842593320) (lf 119307280507029) (lf 119307280507029)) (node (lf 1499191) (lf 7895990176750040891422) (lf 1499191) (lf 1499191)) (node (lf 1761491) (lf 91268994875406) (lf 1761491) (lf 1761491)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 103914386137229) (lf 94568939651116) (lf 103914386137229) (lf 103914386137229)) (node (lf 135801968418983) (lf 963857189192777758) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 891809492772634638) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 79791760605864921497911300) (lf 3522881) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059360903) (lf 864776900026302480) (lf 100617059360903) (lf 100617059360903)) (node (lf 1466523) (lf 963865985285799982) (lf 1466523) (lf 1466523)) (node (lf 140752589619408) (lf 14496956504) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 10671497359) (lf 3187075) (lf 10671497359) (lf 10671497359)) (node (lf 11068532865973856010252) (lf 711652311524687896) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 11953940559313576148996) (lf 13154607172) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584161833) (lf 9002758795676143108132) (lf 7584161833) (lf 7584161833))) (node (node (lf 30238650343447) (lf 100066498150454) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 1008900885000749100) (lf 1466419) (lf 1466419)) (node (lf 8560262142083443769540) (lf 1044931879700856840) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 134706416615604) (lf 1098997068146311256) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 1409392645) (lf 3522841) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 963869287243235380) (lf 303139) (lf 303139)) (node (lf 35737953558553) (lf 7896107275837910876200) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108004270019068102) (lf 140749300727828) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 6198790635083801870468) (lf 3178833) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728185999369) (lf 8264898028930557345808) (lf 57728185999369) (lf 57728185999369)) (node (lf 864795044384964764) (lf 8265006136212335362102) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1892547) (lf 17181376568) (lf 1892547) (lf 1892547))) (node (node (lf 1225023080250851336) (lf 734173610343907344) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8707709976289488486540) (lf 7379481339386699038744) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15503794375) (lf 1044925283906158628) (lf 15503794375) (lf 15503794375)) (node (lf 16040943787) (lf 9002839860469435924516) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615985488019) (lf 10940022896) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638464533) (lf 963870386285101110) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027382927) (lf 8560262102494514708488) (lf 14027382927) (lf 14027382927)) (node (lf 7986815033) (lf 8560262135479863541828) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1105927) (lf 3260711) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 1008911876090257472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 101717107974313) (lf 810742498443296812) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691792317210438467608) (lf 8560027923010472411158) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 9887652990688889487364) (lf 3490145) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 128105521160357) (lf 810727105280507920) (lf 128105521160357) (lf 128105521160357)) (node (lf 1564847) (lf 1008916275210747976) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 127557308317776) (lf 6778560549) (lf 6778560549))) (node (node (lf 3422740499) (lf 85772108062744) (lf 3422740499) (lf 3422740499)) (node (lf 105015240155303) (lf 864774698855563288) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259986953) (lf 1108013062084804712) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648379043718676526) (lf 9076843009546522525732) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 48929945346057) (lf 900809546275553310) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716973625493) (lf 756691606333358110) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712329) (lf 134149814779916) (lf 1712329) (lf 1712329)) (lf 17249001711))) (node (node (node (lf 11208351879) (lf 3359031) (lf 11208351879) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 5829855753602429288464) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 499755) (lf 7896017207143898185774) (lf 499755) (lf 499755)) (node (lf 679963) (lf 135250937036836) (lf 679963) (lf 679963))) (node (node (lf 11611119757) (lf 3285391) (lf 11611119757) (lf 11611119757)) (node (lf 7181033515) (lf 783712107270357016) (lf 7181033515) (lf 7181033515)) (node (lf 869299194305118384) (lf 738675560569667598) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7986798631) (lf 134156257230956) (lf 7986798631) (lf 7986798631))) (node (node (lf 12147925139) (lf 89620399128600) (lf 12147925139) (lf 12147925139)) (node (lf 97318524526761) (lf 86871888494622) (lf 97318524526761) (lf 97318524526761)) (node (lf 110514274869385) (lf 129751499767816) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986896947) (lf 891820490170613828) (lf 7986896947) (lf 7986896947))) (node (node (lf 101715094446217) (lf 1008898686447255592) (lf 101715094446217) (lf 101715094446217)) (node (lf 30239992635415) (lf 7084360459103108497438) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564352197) (lf 114358739402766) (lf 14564352197) (lf 14564352197)) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 1597575) (lf 1597575)) (node (lf 846763051944411276) (lf 900815593925050414) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7010591510958326464662) (lf 8264916056523206393896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 11812372500) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 84122371432583) (lf 3227973) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322021408760414342) (lf 85771571560464) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362575925) (lf 8264961099116549947444) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 16376004724) (lf 843877) (lf 843877))) (node (node (lf 11745222795) (lf 3416479) (lf 11745222795) (lf 11745222795)) (node (lf 95119232770189) (lf 7379454317788934766616) (lf 95119232770189) (lf 95119232770189)) (node (lf 15369576645) (lf 14496784472) (lf 15369576645) (lf 15369576645)) (node (lf 128108608430249) (lf 882802294994272292) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 47832447049751) (lf 105563585798208) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282405043) (lf 864786796436258862) (lf 12282405043) (lf 12282405043)) (node (lf 8560262142083443769480) (lf 1107982274484158472) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986798679) (lf 8707836081472738623544) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 98966986162228) (lf 1351843) (lf 1351843)) (node (lf 3825655833) (lf 1008898683024703528) (lf 3825655833) (lf 3825655833)) (node (lf 1108003719927611542) (lf 101165136543766) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 7379454317793767399558) (lf 3408215) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 7895981161854204739600) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362592287) (lf 900819988549009462) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 127556503011396) (lf 1925283) (lf 1925283))) (node (node (lf 97316511015049) (lf 783715955024183312) (lf 97316511015049) (lf 97316511015049)) (node (lf 25841409253391) (lf 7084360455804573614104) (lf 25841409253391) (lf 25841409253391)) (node (lf 15503777927) (lf 882806692436803640) (lf 15503777927) (lf 15503777927)) (node (lf 7315742765) (lf 7969876235535350530084) (lf 7315742765) (lf 7315742765))) (node (node (lf 118209782210711) (lf 756691603313459230) (lf 118209782210711) (lf 118209782210711)) (node (lf 93089501971846011145191444) (lf 963875883843240000) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 13960265870) (lf 6051198665889813790732) (lf 13960265870) (lf 13960265870)) (node (lf 7852466233) (lf 1153055660864077932) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 107215269527616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 101717107875993) (lf 819749697698054188) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709622509721) (lf 972874286602321942) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9731940491) (lf 3309923) (lf 9731940491) (lf 9731940491)) (node (lf 128104984289417) (lf 7896071233846752313360) (lf 128104984289417) (lf 128104984289417)) (node (lf 1441187619047702584) (lf 10402988040) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 135253889826896) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013723795) (lf 878288798956634136) (lf 12013723795) (lf 12013723795)) (node (lf 131404458762415) (lf 8265105198911463276568) (lf 131404458762415) (lf 131404458762415)) (node (lf 57730333745221) (lf 792711608869699592) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911023) (lf 972874287676063782) (lf 16040911023) (lf 16040911023))) (node (node (lf 48932092846101) (lf 963857187447791646) (lf 48932092846101) (lf 48932092846101)) (node (lf 134702859460757) (lf 7084324430306089467934) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027399313) (lf 7231862344203410636812) (lf 14027399313) (lf 14027399313)) (lf 17181884654))) (node (node (node (lf 13356032135) (lf 3359035) (lf 13356032135) (lf 13356032135)) (node (lf 30239321546759) (lf 6641512492847125954576) (lf 30239321546759) (lf 30239321546759)) (node (lf 516123) (lf 7379517380278345973806) (lf 516123) (lf 516123)) (node (lf 794717) (lf 108862791794726) (lf 794717) (lf 794717))) (node (node (lf 25840603766799) (lf 3457393) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745452171) (lf 900805697582202904) (lf 11745452171) (lf 11745452171)) (node (lf 1153027620231119024) (lf 9932333076) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257863) (lf 135255903092846) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190661) (lf 107212988186654) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318524493969) (lf 819747501627588648) (lf 97318524493969) (lf 97318524493969)) (node (lf 128107668906183) (lf 6125057697579801018376) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443662515) (lf 140750643134532) (lf 16443662515) (lf 16443662515))) (node (node (lf 972861642219094152) (lf 783720904101576748) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93696104730989123407855654) (lf 810734801861902366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14161584277) (lf 134149948997646) (lf 14161584277) (lf 14161584277)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 90117) (lf 90117)) (node (lf 253979) (lf 864785697394393132) (lf 253979) (lf 253979)) (node (lf 101717107957911) (lf 7896071241543333707806) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443285653) (lf 6789140487533087719438) (lf 16443285653) (lf 16443285653))) (node (node (lf 40133315338247) (lf 3522875) (lf 40133315338247) (lf 40133315338247)) (node (lf 88859811120685952419553314) (lf 684626315713904656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1548467) (lf 7896071250339426730030) (lf 1548467) (lf 1548467)) (node (lf 53332555800657) (lf 134151559610406) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 87420906365067) (lf 3375481) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926403964965) (lf 6346391613663047041048) (lf 59926403964965) (lf 59926403964965)) (node (lf 680003) (lf 11007123492) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 792724804888477732) (lf 16577781959) (lf 16577781959))) (node (node (lf 12147990677) (lf 94568469520428) (lf 12147990677) (lf 12147990677)) (node (lf 106114751733905) (lf 92369446633512) (lf 106114751733905) (lf 106114751733905)) (node (lf 128107668906181) (lf 8560036922513145774088) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852679221) (lf 1107994371796418630) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777399822) (lf 1008913530592428078) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9076653868811560468630) (lf 8264952085320225423400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 134150351650836) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 92918464454789) (lf 3211591) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241189) (lf 7895918111459421437968) (lf 57727112241189) (lf 57727112241189)) (node (lf 499757) (lf 7896107282434980642868) (lf 499757) (lf 499757)) (node (lf 1892581) (lf 114361557975096) (lf 1892581) (lf 1892581))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 103915728511117) (lf 7084324427007554584600) (lf 103915728511117) (lf 103915728511117)) (node (lf 15369543813) (lf 16375832692) (lf 15369543813) (lf 15369543813)) (node (lf 1049465172316979368) (lf 1098975077108449316) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615582834835) (lf 117658684194902) (lf 100615582834835) (lf 100615582834835)) (node (lf 16308920467) (lf 819754098697355316) (lf 16308920467) (lf 16308920467)) (node (lf 15906414733) (lf 7674728314962298044424) (lf 15906414733) (lf 15906414733)) (node (lf 16577781943) (lf 1153051259327840312) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 13221568645) (lf 13221568645)) (node (lf 29140078370853) (lf 1008906378532118582) (lf 29140078370853) (lf 29140078370853)) (node (lf 3825639465) (lf 7895990184446622285868) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 17181098006) (lf 5973401673) (lf 5973401673))) (node (node (lf 11476770955) (lf 3391835) (lf 11476770955) (lf 11476770955)) (node (lf 101716168335497) (lf 8264925050528321617936) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953575599) (lf 8265042170506912530496) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 114362497499206) (lf 7315726437) (lf 7315726437))) (node (node (lf 114910844559497) (lf 864770297789153296) (lf 114910844559497) (lf 114910844559497)) (node (lf 11142328850567594852390) (lf 7084369463003828371480) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729259987013) (lf 972885282054144068) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 8781541981979301953572) (lf 15906676909) (lf 15906676909))) (node (node (lf 7896026205551489900678) (lf 810734798842003486) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973740181) (lf 109961632677960) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192777) (lf 101164465455116) (lf 62128917192777) (lf 62128917192777)) (lf 1693418338057388088))) (node (node (node (lf 4764917767) (lf 3408175) (lf 4764917767) (lf 4764917767)) (node (lf 125906229469349) (lf 109964249923656) (lf 125906229469349) (lf 125906229469349)) (node (lf 864792845495992488) (lf 8265042159511796252716) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123709622395033) (lf 108862657576996) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 9731940485) (lf 3342697) (lf 9731940485) (lf 9731940485)) (node (lf 8560118005452542083208) (lf 900799097828081680) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691389105) (lf 1044920334828765192) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369543845) (lf 134154915053656) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182836929063844724740) (lf 864780748853870616) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 131403384938639) (lf 783713207050420254) (lf 131403384938639) (lf 131403384938639)) (node (lf 57729796874249) (lf 11812274184) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856913489) (lf 1153049059096592422) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573028832560971784) (lf 86868935335966) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9002839869819446395028) (lf 6641611579735509680158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085524113) (lf 82472901722126) (lf 123709085524113) (lf 123709085524113)) (lf 17248821441)))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 1138821) (lf 1138821)) (node (lf 1302683) (lf 963864889196724268) (lf 1302683) (lf 1302683)) (node (lf 101717107859607) (lf 8265042151815214858270) (lf 101717107859607) (lf 101717107859607)) (node (lf 134154513055892) (lf 9002749776382260445198) (lf 134154513055892) (lf 134154513055892))) (node (node (lf 40134926016521) (lf 3440961) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617059377319) (lf 783712106733486096) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564843) (lf 8265042160611307880494) (lf 1564843) (lf 1564843)) (node (lf 1585320401457315920) (lf 13154779204) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 96216999387271) (lf 3473785) (lf 96216999387271) (lf 96216999387271)) (node (lf 11068532865973856059428) (lf 7379409281792660979736) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1613893) (lf 12348489755) (lf 1613893) (lf 1613893)) (node (lf 7584161895) (lf 7969741127546529169444) (lf 7584161895) (lf 7584161895))) (node (node (lf 17044108140563) (lf 107214061928494) (lf 17044108140563) (lf 17044108140563)) (node (lf 864788446912544912) (lf 864785696924631084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311039013001) (lf 891809492369981448) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564533) (lf 1044953872617767000) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 1409359877) (lf 1409359877)) (node (lf 104464276209814) (lf 864790088998453300) (lf 104464276209814) (lf 104464276209814)) (node (lf 31339772813337) (lf 819747498674798632) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 7231862348601457147924) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 110511187435657) (lf 3342663) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833158153) (lf 6715371526736136437776) (lf 31338833158153) (lf 31338833158153)) (node (lf 12685058221) (lf 963869283820683316) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 130854232637496) (lf 1876131) (lf 1876131))) (node (node (lf 44531361882121) (lf 89620667826192) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936768500368374268044) (lf 774702706307989528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98531217821732469624815622) (lf 2097307) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355938164705535279146) (lf 7969822192339821985828) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 100615582834823) (lf 123156242333792) (lf 100615582834823) (lf 100615582834823)) (node (lf 64325255864371) (lf 1008905283047260212) (lf 64325255864371) (lf 64325255864371)) (node (lf 15839297676) (lf 8560181037701221892104) (lf 15839297676) (lf 15839297676)) (node (lf 7986913369) (lf 7969930296323065118788) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 11074183301) (lf 11074183301)) (node (lf 55528894308389) (lf 900827140743299136) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362543129) (lf 7379508371979579588652) (lf 4362543129) (lf 4362543129)) (node (lf 53332287234073) (lf 7231862349700968775702) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 24740152582155) (lf 3408225) (lf 24740152582155) (lf 24740152582155)) (node (lf 97318121808009) (lf 7379508356586416799760) (lf 97318121808009) (lf 97318121808009)) (node (lf 12819292319) (lf 1008911877164236864) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 135253218738246) (lf 7315693605) (lf 7315693605))) (node (node (lf 936845489248239752) (lf 89619862257680) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318524510375) (lf 7379562404179991855128) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535120453641) (lf 1044953871208480856) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856897071) (lf 8781623046772594769956) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 31337759301653) (lf 864777994370547742) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702322573461) (lf 6346436652957855711262) (lf 134702322573461) (lf 134702322573461)) (node (lf 1513262256791027728) (lf 118756651761676) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 208914994659388))) (node (node (node (lf 11208302727) (lf 3375413) (lf 11208302727) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 123156241973344) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 864792845361676440) (lf 6715425586424339398702) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761931) (lf 129753378816036) (lf 761931) (lf 761931))) (node (node (lf 95118293049477) (lf 3162479) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154485291) (lf 711654513232298008) (lf 3154485291) (lf 3154485291)) (node (lf 141300197728441) (lf 936833944040112140) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927751) (lf 134155988795496) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268876947) (lf 963853888912908312) (lf 10268876947) (lf 10268876947)) (node (lf 8781505959783715651726) (lf 900806797362266142) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455614661) (lf 114358336749576) (lf 114912455614661) (lf 114912455614661)) (node (lf 1657386792662138960) (lf 1062950678941237304) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 101715094462601) (lf 819747502097350696) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772698647) (lf 8264925058224903012382) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990867) (lf 11812323342) (lf 1990867) (lf 1990867)) (lf 3195139)))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 1138823) (lf 1138823)) (node (lf 86321998758028) (lf 810743601377476654) (lf 86321998758028) (lf 86321998758028)) (node (lf 135801968418967) (lf 1008893185466564638) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 972874286065451022) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 79791760605869319544422404) (lf 3547567) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6715398561535624495238) (lf 900805697045331984) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1400987) (lf 1008901981559586862) (lf 1400987) (lf 1400987)) (node (lf 15101264080) (lf 15570698344) (lf 15101264080) (lf 15101264080))) (node (node (lf 11745239183) (lf 3219847) (lf 11745239183) (lf 11745239183)) (node (lf 97318390292645) (lf 6346436649659320827928) (lf 97318390292645) (lf 97318390292645)) (node (lf 11953940559313576148996) (lf 13288824902) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129453998121) (lf 9076545771971115532324) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 47830836387863) (lf 100066027659318) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 94568469889068) (lf 3691421747) (lf 3691421747)) (node (lf 7969930299079227113608) (lf 1062946278210371592) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2023543) (lf 1099008063262589036) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 963869282075697204) (lf 319523) (lf 319523)) (node (lf 4362543159) (lf 8265042157312772997160) (lf 4362543159) (lf 4362543159)) (node (lf 972895731106496662) (lf 90170020102166) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 7379382255801213173892) (lf 3211601) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920940896786378424328) (lf 756683909751963664) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1564735) (lf 864791191529979958) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 108864805060676) (lf 1892515) (lf 1892515))) (node (node (lf 1225023080250834952) (lf 711647910458277904) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8707709974640019669132) (lf 7895990173451506008088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512007) (lf 828753601303609382) (lf 13490512007) (lf 13490512007)) (node (lf 130857723322538) (lf 9076626836764408348708) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 118208171532435) (lf 10469900355) (lf 118208171532435) (lf 118208171532435)) (node (lf 64325255864357) (lf 1008906382558887990) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040730767) (lf 8707908112678497615880) (lf 16040730767) (lf 16040730767)) (node (lf 7986683961) (lf 8560226107782356140102) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1006706695) (lf 3309863) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 1008913531800387648) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 101717107974297) (lf 7379517379178834346028) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272279) (lf 8781388851895389683734) (lf 15101272279) (lf 15101272279))) (node (node (lf 1206988890464952324) (lf 3514795) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 128104447385737) (lf 8264961079325340647440) (lf 128104447385737) (lf 128104447385737)) (node (lf 1564831) (lf 1008923971792142422) (lf 1564831) (lf 1564831)) (node (lf 15906709733) (lf 129756331606096) (lf 15906709733) (lf 15906709733))) (node (node (lf 10134659219) (lf 107212853936152) (lf 10134659219) (lf 10134659219)) (node (lf 97318524477583) (lf 7896107267041817853976) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933703852101) (lf 76974940848136) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958123) (lf 1153049058962374692) (lf 1958123) (lf 1958123))) (node (node (lf 48932092846103) (lf 900806791725080606) (lf 48932092846103) (lf 48932092846103)) (node (lf 134702591025317) (lf 6420241643651337650206) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843409) (lf 135249326424076) (lf 1843409) (lf 1843409)) (lf 17249001663))) (node (node (node (lf 13355835527) (lf 3408183) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 6198790635077291409424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 499739) (lf 8264952088618760306734) (lf 499739) (lf 499739)) (node (lf 12765570287955020955674) (lf 17181212708) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 6346382602072256233604) (lf 3342703) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745468587) (lf 810733705034629144) (lf 11745468587) (lf 11745468587)) (node (lf 9445602264933595545776) (lf 828747553117241358) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6912794663) (lf 135255768875116) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657349) (lf 83570400452632) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783085) (lf 774711505353801768) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311039013063) (lf 134149546344456) (lf 119311039013063) (lf 119311039013063)) (node (lf 13651122103080490516530) (lf 936856486444400708) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 119307280490633) (lf 1008898681950724136) (lf 119307280490633) (lf 119307280490633)) (node (lf 65424633258023) (lf 7379508364282998194206) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443449555) (lf 118756785979406) (lf 16443449555) (lf 16443449555)) (lf 3326211)))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 1204363) (lf 1204363)) (node (lf 1302559) (lf 900827139535339566) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925158) (lf 6641611585233067819048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 101165002326036) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 92918464454791) (lf 3260741) (lf 92918464454791) (lf 92918464454791)) (node (lf 8486322024707295297670) (lf 6346391609265000529936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362575917) (lf 819754095744565300) (lf 4362575917) (lf 4362575917)) (node (lf 876645) (lf 16510222454) (lf 876645) (lf 876645))) (node (node (lf 10671480967) (lf 3441021) (lf 10671480967) (lf 10671480967)) (node (lf 130303739125901) (lf 8264898033328603856920) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490495621) (lf 15570526312) (lf 13490495621) (lf 13490495621)) (node (lf 128108474212521) (lf 891809494249029668) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 84022336846697872777953286) (lf 107215269888064) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 900815593455288366) (lf 12148170899) (lf 12148170899)) (node (lf 8560262142083443753096) (lf 140749300629512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986667575) (lf 8707908139066776682552) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 98963563241524) (lf 1368227) (lf 1368227)) (node (lf 35737953542185) (lf 6641611587432091074604) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 108861718052886) (lf 1777753) (lf 1777753))) (node (node (lf 7379454317793767399556) (lf 3424599) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 8264916043329066860560) (lf 128104447402149) (lf 128104447402149)) (node (lf 4228309039) (lf 8265105215404137693238) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 129755526299716) (lf 1990851) (lf 1990851))) (node (node (lf 114910844559503) (lf 810737552788455440) (lf 114910844559503) (lf 114910844559503)) (node (lf 61026049810471) (lf 7379508360984463310872) (lf 61026049810471) (lf 61026049810471)) (node (lf 8486466154191170060422) (lf 972878684984377400) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 9002893903664964468772) (lf 7584194661) (lf 7584194661))) (node (node (lf 6715326495144419672198) (lf 774708756708950046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93091568025198314593337380) (lf 1008911880117026880) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15973613710) (lf 7231790286609372577804) (lf 15973613710) (lf 15973613710)) (lf 7047159865))) (node (node (node (lf 1543626759) (lf 3375405) (lf 1543626759) (lf 1543626759)) (node (lf 99517413531813) (lf 963880277192015939) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115288703145) (lf 7379562415175108132908) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441666201) (lf 91270471270436) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 10537246859) (lf 3342691) (lf 10537246859) (lf 10537246859)) (node (lf 128105521160329) (lf 8265006115321614434320) (lf 128105521160329) (lf 128105521160329)) (node (lf 1441187619047702584) (lf 738675560167014408) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 17181573200) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161207443) (lf 756694357796782104) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221903) (lf 963853890657894424) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933166948361) (lf 81372987424776) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 1044931881714122790) (lf 16040911023) (lf 16040911023))) (node (node (lf 48932092846089) (lf 963877533244899358) (lf 48932092846089) (lf 48932092846089)) (node (lf 134702322458773) (lf 7379472335485979164702) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206673) (lf 7305649320498383061004) (lf 15101206673) (lf 15101206673)) (lf 140753999085758))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 56628540153895) (lf 6715299469142098378768) (lf 56628540153895) (lf 56628540153895)) (node (lf 417835) (lf 7896026214343152943150) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 114360350015526) (lf 6510338135) (lf 6510338135))) (node (node (lf 25840603750411) (lf 3482023) (lf 25840603750411) (lf 25840603750411)) (node (lf 15772016811) (lf 963856092365504536) (lf 15772016811) (lf 15772016811)) (node (lf 1153027620096901296) (lf 828747553519894548) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638257831) (lf 17181818990) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268876933) (lf 92369916756008) (lf 10268876933) (lf 10268876933)) (node (lf 106114751783057) (lf 864783497901375528) (lf 106114751783057) (lf 106114751783057)) (node (lf 119310502125705) (lf 6789140484234552836104) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577880275) (lf 936857585956028486) (lf 16577880275) (lf 16577880275))) (node (node (lf 972878684850667668) (lf 783720897659125804) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 93696104730989123407855638) (lf 7379517371482252951582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443400341) (lf 135249460641806) (lf 16443400341) (lf 16443400341)) (lf 3482023))))) (node (node (node (node (node (lf 155659) (lf 3211529) (lf 155659) (lf 155659)) (node (lf 221203) (lf 864785690951942188) (lf 221203) (lf 221203)) (node (lf 135802102669491) (lf 8265006123018195828766) (lf 135802102669491) (lf 135802102669491)) (node (lf 134154915823812) (lf 7305649321597894688782) (lf 134154915823812) (lf 134154915823812))) (node (node (lf 13745036271621) (lf 3350935) (lf 13745036271621) (lf 13745036271621)) (node (lf 88859811084653856798556166) (lf 711654512695427088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548459) (lf 8265006131814288850990) (lf 1548459) (lf 1548459)) (node (lf 12986944728738600517712) (lf 135251071254566) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96216999387275) (lf 3408249) (lf 96216999387275) (lf 96216999387275)) (node (lf 59927477723173) (lf 6420178589958019465240) (lf 59927477723173) (lf 59927477723173)) (node (lf 1614019) (lf 11141341222) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 6789149506826970382372) (lf 16577781927) (lf 16577781927))) (node (node (lf 12147925125) (lf 107213927710764) (lf 12147925125) (lf 12147925125)) (node (lf 7084346957107568115856) (lf 783720903631814700) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 119310502109321) (lf 8707610875103090622472) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852679221) (lf 140750777352262) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 95668451278894) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1515577) (lf 810740299420041256) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 135249863294996) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 92919001325701) (lf 3227975) (lf 92919001325701) (lf 92919001325701)) (node (lf 31338833174537) (lf 8264852992934283558928) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953559221) (lf 8265042163909842763828) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 118759604551736) (lf 1925349) (lf 1925349))) (node (node (lf 9346855575561) (lf 10940022851) (lf 9346855575561) (lf 9346855575561)) (node (lf 130304812916909) (lf 7379472332187444281368) (lf 130304812916909) (lf 130304812916909)) (node (lf 1630279) (lf 16509747227) (lf 1630279) (lf 1630279)) (node (lf 128108541313192) (lf 1107982276363206692) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 87421443301511) (lf 117658213859395) (lf 87421443301511) (lf 87421443301511)) (node (lf 8929043885775664726162) (lf 864790094971142196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15839396036) (lf 7969876220142187741192) (lf 15839396036) (lf 15839396036)) (node (lf 16577650871) (lf 1153055657374416952) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 10000375941) (lf 10000375941)) (node (lf 24741763391493) (lf 1008913531129298998) (lf 24741763391493) (lf 24741763391493)) (node (lf 3825639449) (lf 8264925065921484406828) (lf 3825639449) (lf 3825639449)) (node (lf 48934106505241) (lf 6125057705276382412822) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 11476787339) (lf 3539291) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160359) (lf 783705507516235792) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953575583) (lf 900825486107148352) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 118760544075846) (lf 7047258181) (lf 7047258181))) (node (node (lf 936828446616682632) (lf 878307490117713936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11142328842320922066958) (lf 7379517368183718068248) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 40136939708425) (lf 1044942876092203076) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307833233580) (lf 9076689887159191650340) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7896026205551422750854) (lf 819744752982736926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702591025331) (lf 1008923974744932438) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750363153) (lf 107761535320076) (lf 53331750363153) (lf 53331750363153)) (lf 1693417238545760312))) (node (node (node (lf 4765048839) (lf 3440943) (lf 4765048839) (lf 4765048839)) (node (lf 125905424130181) (lf 1008923975214694486) (lf 125905424130181) (lf 125905424130181)) (node (lf 864792845495992472) (lf 8265105209906579554348) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1008925627905540248) (lf 114360215797796) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 95118293082253) (lf 3457387) (lf 95118293082253) (lf 95118293082253)) (node (lf 8560118009301034123400) (lf 8265105194513416765456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197744825) (lf 698136016963354636) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449944167) (lf 135254426697816) (lf 7449944167) (lf 7449944167))) (node (node (lf 1243022085866012676) (lf 864774695835664408) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 7010555477762724118670) (lf 810734804814692382) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57730333745161) (lf 101164197019656) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722695761) (lf 936849889374634040) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84122774184073) (lf 774711505823563816) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857884217955877012) (lf 7084333437505344225310) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 6051207674188580175886) (lf 1728595) (lf 1728595)) (lf 17248813248)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 1269907) (lf 1008900885470511148) (lf 1269907) (lf 1269907)) (node (lf 135802102669479) (lf 900806794409476126) (lf 135802102669479) (lf 135802102669479)) (node (lf 134154915709076) (lf 9076536752677232869390) (lf 134154915709076) (lf 134154915709076))) (node (node (lf 79790579942186610048679940) (lf 3473729) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 810733704497758224) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564827) (lf 900815590502498350) (lf 1564827) (lf 1564827)) (node (lf 1585320401323098192) (lf 13288996934) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9731956871) (lf 3506553) (lf 9731956871) (lf 9731956871)) (node (lf 11068532857727317475340) (lf 7895918115857467949080) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1459221259681833026) (lf 12349300792) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7047274537) (lf 8560036937906308562980) (lf 7047274537) (lf 7047274537))) (node (node (lf 47830433718291) (lf 98966986522676) (lf 47830433718291) (lf 47830433718291)) (node (lf 864788446912512144) (lf 900814493943660588) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 128107132035209) (lf 936845488643768328) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443662517) (lf 1062968271127281752) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 2483101701) (lf 2483101701)) (node (lf 104464276209806) (lf 900818892459933748) (lf 104464276209806) (lf 104464276209806)) (node (lf 3825655861) (lf 7379562412976084877352) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 7969732111551181389844) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 110512261177481) (lf 3408201) (lf 110512261177481) (lf 110512261177481)) (node (lf 57728185999397) (lf 7379454313390888255504) (lf 57728185999397) (lf 57728185999397)) (node (lf 12685058205) (lf 1008905280094470196) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 134152767569976) (lf 1925351) (lf 1925351))) (node (node (lf 1224988445433233416) (lf 85771571191824) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8707709976289488486564) (lf 6641611576436974796824) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12027736550504384708614) (lf 747687708499165220) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 8560118002699601379364) (lf 16040960235) (lf 16040960235))) (node (node (lf 118207768879239) (lf 123155772080195) (lf 118207768879239) (lf 118207768879239)) (node (lf 29140480991253) (lf 98966516400180) (lf 29140480991253) (lf 29140480991253)) (node (lf 129756332327052) (lf 7969930263337716285448) (lf 129756332327052) (lf 129756332327052)) (node (lf 7986913337) (lf 8560226106682844512324) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338053) (lf 963875879145463872) (lf 29140078338053) (lf 29140078338053)) (node (lf 3825541145) (lf 7896017206044386557996) (lf 3825541145) (lf 3825541145)) (node (lf 6510288921) (lf 7305649325995941199894) (lf 6510288921) (lf 6510288921))) (node (node (lf 24740152582149) (lf 3440993) (lf 24740152582149) (lf 24740152582149)) (node (lf 128104984289445) (lf 7896017190651223769104) (lf 128104984289445) (lf 128104984289445)) (node (lf 1564855) (lf 8265105225299742343240) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 17181491270) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 79172353941520) (lf 1204243) (lf 1204243)) (node (lf 97318524510351) (lf 7896071238244798824472) (lf 97318524510351) (lf 97318524510351)) (node (lf 57730333745223) (lf 1071984265065775208) (lf 57730333745223) (lf 57730333745223)) (node (lf 1648379043718709350) (lf 9076770951952484466724) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 48929945346069) (lf 878307491057238046) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916265447589) (lf 7379454321087469649950) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513271052884049936) (lf 127552744914956) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 208914457788476))) (node (node (node (lf 13355786375) (lf 3391797) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 123152819290179) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516157) (lf 7084360467899201519662) (lf 516157) (lf 516157)) (node (lf 761883) (lf 130852890460196) (lf 761883) (lf 761883))) (node (node (lf 10537246853) (lf 3211631) (lf 10537246853) (lf 10537246853)) (node (lf 3020251147) (lf 756690509506084888) (lf 3020251147) (lf 3020251147)) (node (lf 141300197728433) (lf 1044920335097200652) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449927719) (lf 135255500439656) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339626131) (lf 963877532842246168) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715618958) (lf 963857192145567774) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119310502125765) (lf 118756383326216) (lf 119310502125765) (lf 119310502125765)) (node (lf 1657386792527921232) (lf 1098979475960266808) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 119307280507017) (lf 864783498371137576) (lf 119307280507017) (lf 119307280507017)) (node (lf 65424767508519) (lf 783713204097630238) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728659) (lf 101164599672846) (lf 1728659) (lf 1728659)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 103364630364308) (lf 819750800632234030) (lf 103364630364308) (lf 103364630364308)) (node (lf 135802505322663) (lf 6641602578033813061672) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 82473304375316) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 79791760605869320014209030) (lf 3178821) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486322024707362447522) (lf 963856091828633616) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 855787295240175770) (lf 7084369478396991160372) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 17181712600) (lf 15839133804) (lf 17181712600) (lf 17181712600))) (node (node (lf 96217938911371) (lf 3375485) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318390292621) (lf 6420223625954293252120) (lf 97318390292621) (lf 97318390292621)) (node (lf 1459221259480481796) (lf 13959913552) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047028777) (lf 1153012775078117412) (lf 7047028777) (lf 7047028777))) (node (node (lf 47832447000599) (lf 107214598799414) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 810743600907714606) (lf 3557187603) (lf 3557187603)) (node (lf 8560226109437932765320) (lf 1071953477465128968) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986896983) (lf 140753327489132) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 1008905283517022260) (lf 352291) (lf 352291)) (node (lf 31339772715033) (lf 900812291967615016) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108004270019068054) (lf 91269531746326) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 7379454313395251101828) (lf 3244369) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 6420241635954756255760) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362592311) (lf 7896107283534492270646) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 114362363281476) (lf 1990891) (lf 1990891))) (node (node (lf 79724190736521) (lf 756694357259911184) (lf 79724190736521) (lf 79724190736521)) (node (lf 8707709976289488437388) (lf 8264925054926368129048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15503909063) (lf 1044926383417786406) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 1153022670682914852) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488007) (lf 13087506544) (lf 100615985488007) (lf 100615985488007)) (node (lf 64325255864341) (lf 100066028027958) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040648847) (lf 78074720927756) (lf 16040648847) (lf 16040648847)) (node (lf 7852597337) (lf 8560262142076933308496) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1543577607) (lf 3326247) (lf 1543577607) (lf 1543577607)) (node (lf 88255274378863047984037892) (lf 105564055928896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115288719529) (lf 7896026213243641315372) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564384969) (lf 9076536757075279380502) (lf 14564384969) (lf 14564384969))) (node (node (lf 86321394720907) (lf 3539297) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716705222793) (lf 819734304535265296) (lf 101716705222793) (lf 101716705222793)) (node (lf 1581121) (lf 698134917183275016) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 130855843250256) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013707411) (lf 734173610880778264) (lf 12013707411) (lf 12013707411)) (node (lf 131403519221927) (lf 8265042148516679974936) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874309) (lf 792710509358055432) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943791) (lf 828759099599945766) (lf 16040943791) (lf 16040943791))) (node (node (lf 31337759285257) (lf 900827138461597726) (lf 31337759285257) (lf 31337759285257)) (node (lf 134702591025301) (lf 6641602572536254922782) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712273) (lf 17181016076) (lf 1712273) (lf 1712273)) (lf 17248936127))) (node (node (node (lf 11208417415) (lf 3424567) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 6346364587667236257808) (lf 1368103) (lf 1368103)) (node (lf 516147) (lf 810743597954924590) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 11812519974) (lf 1728667) (lf 1728667))) (node (node (lf 1171471) (lf 3375473) (lf 1171471) (lf 1171471)) (node (lf 11611234443) (lf 819740904289386520) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620231151800) (lf 936833944174329870) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 17181802604) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339658901) (lf 89620802142238) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526737) (lf 783718704608559144) (lf 97318524526737) (lf 97318524526737)) (node (lf 128107132035271) (lf 135249057988616) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577896691) (lf 972885283463430212) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007049) (lf 1008913530189774888) (lf 119309428007049) (lf 119309428007049)) (node (lf 65424633159703) (lf 7896017198347805163550) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564352149) (lf 127552879132686) (lf 14564352149) (lf 14564352149)) (lf 3350935)))) (node (node (node (node (lf 1335435) (lf 3490065) (lf 1335435) (lf 1335435)) (node (lf 10551816850382935736334) (lf 963865988708352046) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9076653869361651925142) (lf 7379481348182792060968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 114359142055956) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 92919001325703) (lf 3293509) (lf 92919001325703) (lf 92919001325703)) (node (lf 1384489) (lf 6420178585559972954128) (lf 1384489) (lf 1384489)) (node (lf 532541) (lf 7896071253637961613364) (lf 532541) (lf 532541)) (node (lf 827427) (lf 2097328) (lf 827427) (lf 827427))) (node (node (lf 11745222791) (lf 3473789) (lf 11745222791) (lf 11745222791)) (node (lf 103915728511141) (lf 756688307798474776) (lf 103915728511141) (lf 103915728511141)) (node (lf 15369576645) (lf 15838961772) (lf 15369576645) (lf 15369576645)) (node (lf 128108541542600) (lf 972874287541846052) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 84023517438318590189256710) (lf 109962102800456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16308936883) (lf 963865988238589998) (lf 16308936883) (lf 16308936883)) (node (lf 15906513093) (lf 8560117987306438590472) (lf 15906513093) (lf 15906513093)) (node (lf 16577880279) (lf 9003056044246666379320) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 864791188510081078) (lf 1400995) (lf 1400995)) (node (lf 35737953542169) (lf 6715398563727063498796) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348809) (lf 114359276273686) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1138699) (lf 3539287) (lf 1138699) (lf 1138699)) (node (lf 101716705222823) (lf 6641611572038928285712) (lf 101716705222823) (lf 101716705222823)) (node (lf 4228309023) (lf 963870383332311094) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 134153572876356) (lf 1990819) (lf 1990819))) (node (node (lf 97316510998665) (lf 810727102260609040) (lf 97316510998665) (lf 97316510998665)) (node (lf 61027123585063) (lf 7896017195049270280216) (lf 61027123585063) (lf 61027123585063)) (node (lf 1646665) (lf 1044936279022436408) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 9076680879959936892964) (lf 7584194605) (lf 7584194605))) (node (node (lf 7895918115861830975622) (lf 774706001822973982) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593337364) (lf 105563586166848) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130855843971214) (lf 90169349013516) (lf 130855843971214) (lf 130855843971214)) (lf 1693418338862825560))) (node (node (node (lf 2617368583) (lf 3391789) (lf 2617368583) (lf 2617368583)) (node (lf 95119098552453) (lf 963880284506996808) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115288703129) (lf 7896071249239915102252) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272265) (lf 11812503588) (lf 15101272265) (lf 15101272265))) (node (node (lf 11610988683) (lf 3178857) (lf 11610988683) (lf 11610988683)) (node (lf 6789194545579406164104) (lf 864770300809052176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 175926223028284) (lf 747682759421771784) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 127557845188696) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 774708756306296856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96218744414351) (lf 1008889886931681304) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729259970569) (lf 82472499068936) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958063) (lf 8560118003799113007142) (lf 1958063) (lf 1958063))) (node (node (lf 10330428896601853558792) (lf 1008895937332641822) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 6936804533563976614036) (lf 7895981169550786134046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 7969732107153134878732) (lf 15101206729) (lf 15101206729)) (lf 17181884606))) (node (node (node (lf 1122313) (lf 3440955) (lf 1122313) (lf 1122313)) (node (lf 30239724199943) (lf 7379382255796850196496) (lf 30239724199943) (lf 30239724199943)) (node (lf 417819) (lf 8264961095818015064110) (lf 417819) (lf 417819)) (node (lf 6510338079) (lf 118758396592166) (lf 6510338079) (lf 6510338079))) (node (node (lf 25840603750407) (lf 3539313) (lf 25840603750407) (lf 25840603750407)) (node (lf 8633859947400709554314) (lf 1008892088639291416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 565315) (lf 10403102742) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 135256305746036) (lf 16577847527) (lf 16577847527))) (node (node (lf 12147957909) (lf 92369446264872) (lf 12147957909) (lf 12147957909)) (node (lf 106114751766697) (lf 900812294920405032) (lf 106114751766697) (lf 106114751766697)) (node (lf 128106595147913) (lf 8560027915313891016712) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880243) (lf 972886382975057990) (lf 16577880243) (lf 16577880243))) (node (node (lf 7969822186296669536392) (lf 810742501865848876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 93696104703966975552176150) (lf 8264961087021922041886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443449541) (lf 17181032462) (lf 16443449541) (lf 16443449541)) (lf 3514795))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 221195) (lf 900814494413422636) (lf 221195) (lf 221195)) (node (lf 105015777091751) (lf 864777997390446622) (lf 105015777091751) (lf 105015777091751)) (node (lf 118761350267028) (lf 7969732108252646506510) (lf 118761350267028) (lf 118761350267028))) (node (node (lf 22541666230281) (lf 3375425) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 756690508969213968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548443) (lf 864786793483468846) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348696) (lf 17181229094) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9731956875) (lf 3424633) (lf 9731956875) (lf 9731956875)) (node (lf 59926403915789) (lf 6641539518842936737816) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630403) (lf 1441819) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 7231871364596804927524) (lf 15503777959) (lf 15503777959))) (node (node (lf 6641530511650192507012) (lf 95668451639342) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 864788446912544936) (lf 810742501396086828) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 128106595131529) (lf 828759097586679816) (lf 128106595131529) (lf 128106595131529)) (node (lf 958565) (lf 972891880533196880) (lf 958565) (lf 958565)))) (node (node (node (lf 1089541) (lf 3211543) (lf 1089541) (lf 1089541)) (node (lf 855771350710796430) (lf 819754099167117364) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35737953558581) (lf 7379517376979811090472) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 17181081620) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 110511187370117) (lf 3260743) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999399) (lf 711647913478176784) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953559213) (lf 900818889037381684) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 127555697705016) (lf 1990885) (lf 1990885))) (node (node (lf 44531361898509) (lf 734170311808974864) (lf 44531361898509) (lf 44531361898509)) (node (lf 130304007577741) (lf 7895981166252251250712) (lf 130304007577741) (lf 130304007577741)) (node (lf 12027664485213765386246) (lf 16510050422) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108407095464) (lf 140749300858916) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 100615985504407) (lf 117660831678550) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 900818891990171700) (lf 1482805) (lf 1482805)) (node (lf 13960249484) (lf 8560172030501967134728) (lf 13960249484) (lf 13960249484)) (node (lf 1112522164304265398) (lf 7674737355146901635140) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 11074117765) (lf 11074117765)) (node (lf 55528357437477) (lf 100066497790006) (lf 55528357437477) (lf 55528357437477)) (node (lf 35737953443865) (lf 6715425585324827770924) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973401625) (lf 792723704437309462) (lf 5973401625) (lf 5973401625))) (node (node (lf 765696608578928779) (lf 3318163) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 128104447402121) (lf 6715425569931664982032) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581247) (lf 8265105220901695832128) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 127556637229126) (lf 7047258149) (lf 7047258149))) (node (node (lf 936845489248256140) (lf 963849490866135056) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11142328850567594852366) (lf 8264961083723387158552) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933703852103) (lf 1044943975603830854) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 1153030367264423972) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 819741998096760862) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 117658214072406) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843385361) (lf 108861046964236) (lf 62127843385361) (lf 62127843385361)) (lf 208914994790492))) (node (node (node (lf 9597689991) (lf 3457327) (lf 9597689991) (lf 9597689991)) (node (lf 99517413499013) (lf 1008923970718318659) (lf 99517413499013) (lf 99517413499013)) (node (lf 833265998702641304) (lf 963864885774172204) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 778333) (lf 118758262374436) (lf 778333) (lf 778333))) (node (node (lf 10537279629) (lf 3244397) (lf 10537279629) (lf 10537279629)) (node (lf 8560118009301034107016) (lf 963849492611383312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 141300197744817) (lf 10403020812) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274567) (lf 17181638744) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321931657363) (lf 878307490654584856) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 819742004069449758) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 99135754527527676485877828) (lf 107761266884616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1657386792662171752) (lf 972878686393663544) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 101715094462613) (lf 783718705078321192) (lf 101715094462613) (lf 101715094462613)) (node (lf 9002857885867424645268) (lf 7379481342685233922078) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151123) (lf 90169483231246) (lf 5839151123) (lf 5839151123)) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 1269899) (lf 1008900880973979692) (lf 1269899) (lf 1269899)) (node (lf 135802102669463) (lf 8265105202209998159902) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 882802293517877262) (lf 1761367) (lf 1761367))) (node (node (lf 79791760533807327459983364) (lf 3506497) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707719) (lf 819740903752515600) (lf 100616656707719) (lf 100616656707719)) (node (lf 1466539) (lf 8265105211006091182126) (lf 1466539) (lf 1466539)) (node (lf 141302345441489) (lf 13960085584) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 96217938927759) (lf 3539321) (lf 96217938927759) (lf 96217938927759)) (node (lf 11068532865973856059404) (lf 8264852997332330070040) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1459205866317692932) (lf 13153894427) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7584161865) (lf 8781397866791225835556) (lf 7584161865) (lf 7584161865))) (node (node (lf 17044108140551) (lf 98966516031540) (lf 17044108140551) (lf 17044108140551)) (node (lf 864788446778294416) (lf 963864888726962220) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 128107668906121) (lf 972874285662797832) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547829) (lf 1071975470382039128) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 900818886352986164) (lf 1335331) (lf 1335331)) (node (lf 35737953558569) (lf 8265006128515753967656) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 8560027921910960783380) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110512261243017) (lf 3457353) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112224777) (lf 7895963147455695224848) (lf 57727112224777) (lf 57727112224777)) (node (lf 12684992669) (lf 7379562420672666271798) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 135252279214136) (lf 1990887) (lf 1990887))) (node (node (lf 1225023080250851340) (lf 107212853870608) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8707655931444491223180) (lf 7084333434206809341976) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430052551) (lf 828752501791981604) (lf 14430052551) (lf 14430052551)) (node (lf 15906726059) (lf 8781478931584518651940) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782161559) (lf 123158389817440) (lf 118209782161559) (lf 118209782161559)) (node (lf 64324987412517) (lf 900819991501799478) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040730823) (lf 8560226073697495678984) (lf 16040730823) (lf 16040730823)) (node (lf 7986815065) (lf 9002947964452679057476) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 7231862348606289805445) (lf 3227943) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894341157) (lf 1008911880586788928) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288719541) (lf 8264952087519248678956) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973286937) (lf 7969732112650693017622) (lf 5973286937) (lf 5973286937))) (node (node (lf 1206973497100812292) (lf 3473761) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101716168319113) (lf 8264952072126085890064) (lf 101716168319113) (lf 101716168319113)) (node (lf 12819226783) (lf 963880278936961096) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 118761215164496) (lf 7852564517) (lf 7852564517))) (node (node (lf 1543675923) (lf 89620667891736) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221931) (lf 8265006119719660945432) (lf 131403519221931) (lf 131403519221931)) (node (lf 48933166964745) (lf 1099005862830047336) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503521126143666995246) (lf 1153040262869221412) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 31337759301641) (lf 900806791724818462) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702859493557) (lf 8264898036627138740254) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396716473473078722576) (lf 129751768203276) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1711431637323710524))) (node (node (node (lf 10134610055) (lf 3424565) (lf 10134610055) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 702645114417381392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 499763) (lf 7379508373079091216430) (lf 499763) (lf 499763)) (node (lf 778267) (lf 134151425392676) (lf 778267) (lf 778267))) (node (node (lf 11610988677) (lf 3244399) (lf 11610988677) (lf 11610988677)) (node (lf 7181017131) (lf 774704908015599640) (lf 7181017131) (lf 7181017131)) (node (lf 141300197695665) (lf 10403037198) (lf 141300197695665) (lf 141300197695665)) (node (lf 7986798663) (lf 17181769832) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537312403) (lf 1008889885857701912) (lf 10537312403) (lf 10537312403)) (node (lf 8781505959233624260750) (lf 1008893188419354654) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595147973) (lf 127552476479496) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852679219) (lf 140749837828152) (lf 7852679219) (lf 7852679219))) (node (node (lf 119309428007063) (lf 900812295390167080) (lf 119309428007063) (lf 119309428007063)) (node (lf 65424767508503) (lf 6715425577628246376478) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 108861181181966) (lf 14430134419) (lf 14430134419)) (lf 3227907)))) (node (node (node (node (lf 1335431) (lf 3375377) (lf 1335431) (lf 1335431)) (node (lf 103364630364300) (lf 864786796906020910) (lf 103364630364300) (lf 103364630364300)) (node (lf 135801968320663) (lf 7895981175048344272936) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 90169885884436) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 79791760605869320014209028) (lf 3195205) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8486285992611741450374) (lf 1008892088102420496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1548349) (lf 7379517383576880857140) (lf 1548349) (lf 1548349)) (node (lf 17181712592) (lf 15973351534) (lf 17181712592) (lf 17181712592))) (node (node (lf 10671480971) (lf 3391869) (lf 10671480971) (lf 10671480971)) (node (lf 130304007577771) (lf 6641584554839210524696) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646789) (lf 14496235547) (lf 1646789) (lf 1646789)) (node (lf 108807456308923179341512744) (lf 828759099465728036) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 30238650327059) (lf 105564056289344) (lf 30238650327059) (lf 30238650327059)) (node (lf 7717969971) (lf 819750800162471982) (lf 7717969971) (lf 7717969971)) (node (lf 8560262138234951729288) (lf 1098975075229401096) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986896951) (lf 140753864360052) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 1008905279020490804) (lf 417827) (lf 417827)) (node (lf 3825655849) (lf 8265105207707556298792) (lf 3825655849) (lf 3825655849)) (node (lf 1108004270018969750) (lf 11812388886) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 7379454317793297612932) (lf 3359063) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335525) (lf 6641602564839673528336) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362592303) (lf 8265042165009354391606) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 118760409858116) (lf 1925315) (lf 1925315))) (node (node (lf 97316511015053) (lf 774708755769425936) (lf 97316511015053) (lf 97316511015053)) (node (lf 1433647) (lf 783709905562746904) (lf 1433647) (lf 1433647)) (node (lf 14430036103) (lf 107763951951940) (lf 14430036103) (lf 14430036103)) (node (lf 7584194667) (lf 7305793448880598712356) (lf 7584194667) (lf 7584194667))) (node (node (lf 118208171532423) (lf 756694358199435294) (lf 118208171532423) (lf 118208171532423)) (node (lf 64324987297813) (lf 900825489059938368) (lf 64324987297813) (lf 64324987297813)) (node (lf 15973613766) (lf 81373255860236) (lf 15973613766) (lf 15973613766)) (node (lf 7852597305) (lf 9003074076237361938520) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2617319431) (lf 3424553) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 105560633008192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115288719513) (lf 8264961094718503436332) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564384921) (lf 1153011674626949142) (lf 14564384921) (lf 14564384921))) (node (node (lf 95117487743115) (lf 3162467) (lf 95117487743115) (lf 95117487743115)) (node (lf 128105521225897) (lf 7379562399781945344016) (lf 128105521225897) (lf 128105521225897)) (node (lf 1441187619047702584) (lf 698136016694919176) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 134154378182736) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161191059) (lf 711652308504789016) (lf 14161191059) (lf 14161191059)) (node (lf 105015240155279) (lf 900803495874592792) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535120437257) (lf 78074452492296) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958119) (lf 891809494383247398) (lf 1958119) (lf 1958119))) (node (node (lf 48929945329673) (lf 963859941058854942) (lf 48929945329673) (lf 48929945329673)) (node (lf 134702859460773) (lf 6715389548831227346974) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206729) (lf 6125057699778824273932) (lf 15101206729) (lf 15101206729)) (lf 16577847487))) (node (node (node (lf 13355901063) (lf 3522871) (lf 13355901063) (lf 13355901063)) (node (lf 30239724216359) (lf 6420151563962208682000) (lf 30239724216359) (lf 30239724216359)) (node (lf 516139) (lf 7084369475098456277038) (lf 516139) (lf 516139)) (node (lf 1720474) (lf 101166210285606) (lf 1720474) (lf 1720474))) (node (node (lf 17043571204107) (lf 3408241) (lf 17043571204107) (lf 17043571204107)) (node (lf 15772000427) (lf 864776900563173400) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620231151792) (lf 1044920335231418382) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577798375) (lf 134156391448686) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537345173) (lf 86871888125982) (lf 10537345173) (lf 10537345173)) (node (lf 106114751783081) (lf 810740302372831272) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912455614601) (lf 17180983304) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443662547) (lf 1062957276011003972) (lf 16443662547) (lf 16443662547))) (node (node (lf 828746454143238280) (lf 92369916395560) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93694038668630720082395158) (lf 8264952079822667284510) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443400389) (lf 129751902421006) (lf 16443400389) (lf 16443400389)) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 3522833) (lf 1597579) (lf 1597579)) (node (lf 10551960965571011592206) (lf 1008901984982138926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9076626847213796245654) (lf 8264925063722461151272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215052822) (lf 118757188632596) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 110512261111943) (lf 3342661) (lf 110512261111943) (lf 110512261111943)) (node (lf 31338833174565) (lf 6641539514444890226704) (lf 31338833174565) (lf 31338833174565)) (node (lf 4094074925) (lf 8265006135112823734324) (lf 4094074925) (lf 4094074925)) (node (lf 843843) (lf 107764488110136) (lf 843843) (lf 843843))) (node (node (lf 11745353871) (lf 3506557) (lf 11745353871) (lf 11745353871)) (node (lf 97318390243469) (lf 6420241640352802766872) (lf 97318390243469) (lf 97318390243469)) (node (lf 1876165) (lf 15973179502) (lf 1876165) (lf 1876165)) (node (lf 128108541542568) (lf 1044931881579905060) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 84023517546404981246148614) (lf 109961632350275) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 1008901984512376878) (lf 12282388627) (lf 12282388627)) (node (lf 14027366541) (lf 8707691939896383438856) (lf 14027366541) (lf 14027366541)) (node (lf 16577880247) (lf 1153049060304551992) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 878307492667850806) (lf 1466531) (lf 1466531)) (node (lf 4362543157) (lf 7084333445201925619756) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 118757322850326) (lf 6510288983) (lf 6510288983))) (node (node (lf 1006739467) (lf 3277145) (lf 1006739467) (lf 1006739467)) (node (lf 97318121824393) (lf 6715398548333900709904) (lf 97318121824393) (lf 97318121824393)) (node (lf 4228243487) (lf 1008906379606097974) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 135253084520516) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697043081) (lf 819744752043212816) (lf 114908697043081) (lf 114908697043081)) (node (lf 61026049777679) (lf 8264952076524132401176) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120453701) (lf 1071957876786708536) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429734148749317144620) (lf 7969885242734605287460) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7896026205551489900690) (lf 783715955963707422) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93091568025198314593222676) (lf 963880281889751112) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15973531790) (lf 91268860657676) (lf 15973531790) (lf 15973531790)) (lf 1693418338862825528))) (node (node (node (lf 4764852231) (lf 3457325) (lf 4764852231) (lf 4764852231)) (node (lf 125905692598437) (lf 109962102440008) (lf 125905692598437) (lf 125905692598437)) (node (lf 101716973658265) (lf 8265006130714777223212) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101272217) (lf 101166076067876) (lf 15101272217) (lf 15101272217))) (node (node (lf 86321394720901) (lf 3211625) (lf 86321394720901) (lf 86321394720901)) (node (lf 8560118009301034123428) (lf 7896107262643771342864) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 175926223028280) (lf 828747552714588168) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676901) (lf 129756868477016) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 810737553325326360) (lf 1220629) (lf 1220629)) (node (lf 131403384971431) (lf 756691609286148126) (lf 131403384971431) (lf 131403384971431)) (node (lf 57730333810761) (lf 90169080578056) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856946281) (lf 8707691956389057855526) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560988180) (lf 1008893184392585246) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9002857885867424759972) (lf 8264916051025648255006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027399313) (lf 8560027917512914272268) (lf 14027399313) (lf 14027399313)) (lf 17181819070))) (node (node (node (lf 13745036271623) (lf 3473723) (lf 13745036271623) (lf 13745036271623)) (node (lf 56628540203047) (lf 7895891089861657165840) (lf 56628540203047) (lf 56628540203047)) (node (lf 11584834534455200006170) (lf 819750797209681966) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6376054815) (lf 127554489745446) (lf 6376054815) (lf 6376054815))) (node (node (lf 9961376916589078724614) (lf 3424627) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1417261) (lf 85772108431384) (lf 1417261) (lf 1417261)) (node (lf 581699) (lf 738675561106538518) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 17181868148) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626117) (lf 107213659275304) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318390276241) (lf 963862689703706664) (lf 97318390276241) (lf 97318390276241)) (node (lf 128107132035269) (lf 792724803009429512) (lf 128107132035269) (lf 128107132035269)) (node (lf 2007157) (lf 1062958375522631750) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667656) (lf 810742495423397932) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 93696104730989123407757334) (lf 819742001116659742) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564237461) (lf 6125057700878335901710) (lf 14564237461) (lf 14564237461)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p33252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x221447150fb8dba40b287cc7e911b909561188033060e095287bc18307c143d60608120a007082c8018676a1e705bc27050f184760a6e382829aa0fb130c83e488388fe224c4414875921221d2116c4cf0459085e1048216a1df08f417a8024a19b016486650ed9f8e11840c350eb87da0a1a874c4c309e1228640187e98fd2228429450e7802e1afa872c6f30a5313fc29450e383e211aa870c4ff00ca14aa86fc3990929437611d87010d7d436e7ee8802a1b317b433b50d780ce427a420c84121ab244c40250d39fba2372868c5f10ced433e85a88b0a19b13fc2948091219722844888802a1931d7409085b8a1871afc3bd867686531b6c1948745218617f434950c58b061c72861c5a30db61f9426384a70fa2421c24985fd218a13c419590c30472013413882d10789431627790c4a18f1bd438f50c59a4e34643d98d0ca187129c1e984ef0655430623f8887124621e2194c3290b4d42fe32e87e4922f12dc26c47f7922e1fdc4658686a17b246c483c7c10ff31fe448350bb893a1f2285cc6790f8d144627e85109b7700cc01d8dbaa16f20fc85ac911114142ce72e8e93054639d2858c23104a942be03480b286530ca436d8745064e3424856c5f30ced42ae03685b8a15312843e4477780f216e2194c6db0e8a3f0c3e887d50652083424386750d26169c3f2832701de13c43bb87910d5e181c0c384610e3e0f123bbc48709e219d41ea8606878b349c68c87af1a350ca63ea86db0e8a169c193831b06521a4c33b84950fca1ddc27883c50f21429e27e86c50aaa1442069c0d3101a210a852c3170929428e3bb8676a1430ec4363803704ad427e17980c50241427626987de9fc7132c7f15091a1221a1a84dc5170b4d42663d287dca12f080c25e8191044141e625b9078a12b127433c867b21271a24848c4dd211f2344469888ea11b082c115507d85e60dcc1b550758fc641ce26387de8fdb19fc1018193043e13ee30e84f9917620da167c23900821b841e982cf04e102ee27d848109f102e605d800901711fae00387ed0fd539e61b9901a905f2424417484989a21f82041c23b08160b1414c407f80aa015c02c805300a201fc6f78e3b1d1a39e41a9823b210a3b1c04187051d961ec475082bd08160a4a041d0851d8e08ec83e829b1d42105c3d88eca81031b1c12a407f82560154029807f1c7a16c46f1407f8256015c029805100fe3a3c6f88e7b06a61c1c842904920fa3b4420b8ea30f623b6203fc12b010201fc041805700b2014c028904d20e61c1c424907d20ea16c4842908d1be941d6383907d10920d4c83a908d9be61eec6f6507d84764232424c507109141d611d870706a637d42ba82c120ea41f2846c2bd08160a6283ad0750531422e2f48634a113189429d50878bee19da842c23b0df60b0414b5083818a0d7409050818daa1c7a83fc7030eea103c3d3507d8a0e15d437c853aa0f70e6420d5079893a137283bc153038141d60d78b18a0e716c46f450718bd219da410c913104123ae48888ea913b231c44e506f92262102836c7750f4d212631385730a751fd63fa8848818f083c063434b86a20d2c24a48bf91e222fa835c5d30b4d416e2d885af06d51ffe41e86890ffe2352419d05b106541a614d87010e0a1f82833c7050531419611d829aa0c705640dd506185e60dc41b5505f8eba047c1b5505d895e085282dc923119141660c0816f0049415e0b5817b0049415635a879096270dcc1bb8b12a0a716cc2da8ec2a0a340f4344504f894e0df4278504d9d1e37ac2d88e8c845b082c08f822ca0971d743ef504984761c1c14d5047895213da406c901101941160bb860ca077082481d482391e2208a473c90111cd410e4898896a0831c1c14c503f91ce240444c48b7924622da42ec91910b940f67e788ca91771fe445d503b8952085a81cc37709e540de44e88c7108d40d62539010a067225c48988dea0631e2425087caa05f1c441218f1ea05b1cb43a2502b86ee4062814c86f1212246a813c2f306cd409637b871ca0470bcc3a1825f06591c9e39387b50f6e3a92393cea70f723b72392c7250d461c9a810cead1dc61eec775501f888640761218e5e91ef245c39e87f711ee1db247cc0871ac51fee3fd88f8a037129c278501988c213c280bc45d1f8940560768216a02708f411f8494a0230bcc198500f8e221daa806c7ab0f523b72805c2a31ce12006400887107f5402625a8fe6a00f1fec40d812e903b3fcc26c47fd8ffa2072802c25b09560caa801c15b045521b648c886ca003142433b4fd19fa21db27ffc73d1d513ff639e830e9ff70e647fcc2f3095612527fbc43f0f1213647fac7c91fe73f3c4444ff1889610fc59d4fef895a05d42704fed896e12d463c4feb868e11ec1fd4fe984ee39d27f3c39307f53f960be82009fc7082c0d3822a9fc30b5c1c64fdf907e3f76488884a9fb703240974fd981f237aa448c7ff1121235e3f488d70d41219e47d886690c3248c4304fd782a600927eac20b04593f4e2f486089fa323dc7e7c919122d3f3610184b909ba088c7e5c8871f93248c419483b91a620ea7e3c45b1f8b12942784fc3841203c47e0c4af042d0856104817704293efe35a86ad041608ac0d48fbd834e1e9a270c2090429137e270846d09bd3eee101867d09720882346c0af04011a2e34686670d15) (ReplayFast.packedGroup 6 0x95a286c4fd0a19143e27e850e8a2b13f428a48c5884e4022112c203044908861018220843f080c10f428984660a22140c233050114ae27f852a850b08cc142428384660a0a461c371204514b627f852c912715648e84877912621da41ec893107920c64498830903f224c40f488591a623423f9c8850fe5202644288088fe3231c3f848a9918e22a2407c8c7101d1cae47d872a915f23ec457485991f6216240dc8fb10351dce484877290df242443748579212215a43fc91910fd1fbe48c87ee9103248c4404871924621c245ac90111691f9e48887e68ee723fc3b9472b91ca1caa350c8db0d41230646c86a08ce723143394881918219ca43fc8c30ce511fe440847e90fb21f423f487b90fe11fa3f7c87b08fd001e3f780068fcf1f9c00347f18fe2001a3f9c7f3000d47be35a8744a2e3017c8b851ed8ca61a4a891c1f52245455603291548843141c21044158a9e1052884c239221109563658254a1cb01948724dbb806e36ea850c2ad214139e62618e78a10701c48414fc184123f020aec20d02b90bf611e82fc852f08ec14b429584760a52109c20904250866104821884e708e41394271847209c2136c23904d909be11c826e852708ec149453b8a0e14ea1d2c23f074909ae11c826a8453082c11442278416089a833c07520cd469638191a4810701d4041434d847a0d32842c071210942662669098a09301e482451eb891e122c20d51e9804a1ac414b51e78bd218c28f2c1a10049478e15f81390169478616a91df827a02c28eec1030049476e1619040866b01ac11d82bf06a60a5a197c32f090a0cd28ecc2d5027202c28ebc139024147562ac8512a3a704e48a451d18072144a7fdc4c91ff5473e03582c322c121564428854a39b0b548e5c4ef08d545f6153917ca39302fc07f51c788021252869d0d30e2d43e637390f8a38b13b424a50678476105c833513fa27e1c5a8e1c3370201470611d840d0e0a0a5214cc23b05320a5c200834aa2c308ec8b051bf857a41028d7c4ff235d46f6193838ea37708cc19f8284850f08cc143517d84661ba48be434d8e5e0d328dcc2bd081611a28dbc3550535454e1199171067e454a450c6e711410a6e03a823b082e0a6a8dac6e70a511a6e34d8716a08308ec82051b38056075c04951b1823200928d7c6130a55144e27e86c50a25410620590409097244442588f0a2c31c148b048e39012238c38b51ad8eba21228d5d0d5012546a60a781cd033d466e0f8919aa25701dc89551a78bea19da8d2c50700ee18bc29d485180c221428d1c2d90e41468616c8724800b0014080519f843606f2408c911102123be48088eea33b07cc8cdc03f016d23ce42a888511e5466605e810090f3248c43c847ea2c71be48b15197862a05128cac23307d210242278289066e0e128c9d16522e146468c6808ea31f1a64294518d90122214455852789fe149a8c5c3eb22a946260f9803f0165461e3d383e9229f01948a79154a30b08ec820518383ca02da8a1c0652285453e8a78854a3031b5486351658202205445249138dee1c7a44bc897122601948b251698b0e45a28bfc039029e144c0cf8895104b2444412469d8d3a1a648bec3eb050d45ee19b874ea28745348a18094a2a301648a88092812b08cc04a51798e521cfa204c40508120c528bbc77d092945d636b8592a2e71b5c38f422b845643d2895c6f90a0e15e4895508586a6421230bc4ff07ea185c8aa9143a28622a28b1c6d722c5422628386f70af242228b8c6eb0a510d361a68317018a0bf28b7c1e708cd105602c914c8823104420a8494a2db15bc390516b84760a628b4c6d70e45459e86a808ea2cb228c87250eba2a2023a04bc23300ae025637890ea800302540008096a2c715bc38e5161881a0a6283bc1e720ed456e27e915aa2bf0bec24a50d5a1aa225a8aec02f2275456e0178512a2b31bec8abc2c10e3d455611986f3050d020e37d8082a2a722a48a18284a2a320248a7c885115643928a6c4ff0dde1844295514b86aa42128a4c1f505aa02e28a3c4d3211918e62f48638862b0c8c18a8494a28b410c4515143918e214a3f4c7e91129450642a87290ebe2214479874ea27f42d446e513d86460844883513b89fa1b3428951398cae422a89bc3f511e1067627f852b033a20a445346178dde185c29551358126201e4638806a26707b403480b688431c0c036853a883f107c2448420a2631b5439150a184624282478c23311e144be2639016a25b213c40ac901102944ae313853aa253003400481baa24f00240de512584660a9414290db012523c63748061050d2146119814f03960fac143819f10a220a64788828a2470b6c2c780b887cf176c34943e387ce120c1f151218a5e18c2820c0792081447e0bb86088bbb1774887504b89a2412a88ec57f0dae1c7288dc4cd0fb9070e0e18e1b03ae3a920e1c1d503b6387a0dfc1c3002a06fa88cd119223639a41558ea6a2370abc1588e5ea23335bc6b282ad1abd445e77f8e73076e389a88ac239008e09aa889c4b90cfa42420e9c1d31c3e3a940e58e3e83a7444c70d81d31c29444e0ec81cd1c7144460a98186a21f1974349510d923a217e47d885ea2170bac1a351098dc609ca2fcc5f90ced441e06080f2a20b1dd43c85103822e0092880c409080a125287fc4c9083143f60a981bc91c7)) (q (ReplayFast.packedGroup 6 0x3cbc3e88f3491e31ba414e857b1e563d443da87031e623cd43ba87a70fa20fa479788f1067e1d8c4798750909f1ba402d829d0a7a45f41f588531fba22a446e90e50f76296c2bd8f3723fe1ec43b1884e94b7296c79c4e0980b60b5414e853d0ae216147048f291e56185c488914f1e663cbc1f486fd0f6a41b47984e0980b645f442988a921ca1eec79f469b85aa0254057829d0a7a1a6c6f28dff1c12380c45f8e051ca6453a726c8dd1c9342d487248bf8af648b234dc2d5053a025429e8e65117e39447228e490dd2393c726914f0d3639543e88e569c9f394416a8e490af61eec7274e5387d23ff40df484f9e8a213c7a148bf917e16e2613c7bb1e15296e3d88f4d0dd20a1c7ee8f4f11ba47fc3e887631e95274e79f8f0b1bba017405f812721ca453c45283e9102a06fc10d80fe917f025404f80af0af615c4892815302b6181a04ac09500d622fc4e980b9016e00f481191d093a748d404a49cf82e205724b4c035214d213e3e88f46812b39748d080949027204c60481911969204e0ca819317f50636819850c812b379c72d8095117e478c0c6884f0172048c4b488131cc6478c73290e5114a22d473487110b9925a604a8e32909f39740c691e3012a0b5414e8e331cc6396c8fd8e5e831b478c45f80951cca01b48fe884f017202dc0918027008600f401f818c9027309c9148e52831b08a4719805b102625a460489d3031a273c05f8dbc92d3016c7348e5b0316064c6de8e610466296c05f92069027016c4b48e5b1b7a39b491080bf067e204c0804e53963230c40c98bcc984f2c646188195184d213e42782d51cb9213e21091f08d3739447228e5300ba0cfc3b18285109e3f7447788dd0d361d3a8f9d2270201478e8f9872523c547e64758750a3e747cc8f1516987320f7a899c6f70e4522fe90f91f922d244cc04a88bf23e61c9245fc03d241e22fc03580b5246b0afc72e520f83ea483a919c4a909c148c62628226a45f00e489d521f812a45a48fc921f226622fe09e8e5c8ca3229c45f8650a43f3994349921f243a33342e48ccea45b1eec70352298996089a8fdc3eb229d47e60368421204247e40fa91f1a3e2397a8fcc06d204247e28b4ce6522d247ec9148e64a4570b1c03580b4a3b3476478b5133a266169a903d207214d273e07f89cf244d48a6731853f1cc147ee036902123f5489e40a8006a44b451429547e9806a429c37387e8a4470afc035918aa43322d444c51339bce45a489986d7242e488c0f981f50bfa399483485bd11b6051c90c5223a2661b5c8b48e6520d2485c04a85bd11b6051c90f5133a26607d42fe8e691cbe1edc737521987c62b2c72f8e17076a39ba899d133243207c4732906922d2025490f80a90132051c2de92232316396a911ce6309fe4394451922180ba08cc70b8dbd1c66053c01880bf0fd548667329069226645a490c806b244202a48e8d1d1028d488604a921f95be48767318e670c2638ca90cd13322d20254907ce5b1cbe4864907914f1cc51b7636e85a8a43739a43dd8e5ea4330fac719520d9e563d241538f0aa26701b49064f519ea244ca8fcc42123f1485e0369020a42b1bd42de5169a42a01b404e91e30b7a1bd48b45215a3c6408436b85bd24271bd438e521191b616f28f1ce65242201b48f152119cca48348f1520f854e39a2906d1fd0b7539561f583ed1ca9482e3f88852a413410c287518fa31e14428fac6d30e41025603491f50129481e3f38894a3ef00348924095812a16e2834cde7024e36f204ac095001a01a489291a503d607b483491f6a40b410c288520387d241da5a9c63f0c9a2d4a900cfc9044147fe3628716a3fb1bfc29d51fb9cd2155473040959cba025403491fb016e07ac72f51fb85aa397a8fcce691cce1ebc73851f79e5644ce79987af1e5902560348095226641a48fad0210b71025604a91f385b2397204ac09500d241a40f680b323e6397403482bf027a379c8928e631cb636f402f814d02a613fc11990e5017e385c45180310fd547ce8d291f19cd21ec47384f518f661eec7a850699cce1eec734409580d202540f69069227b054c892506980d241a404a81ed204216f437a912502b644f2834ce65012a01a40f680b320d2109416f902323c739a42a48e62a0d307b4212806905b20afc1bc8de71cd2396c89285490aaa054c7318e611c2e14ec2fe86ff07c639bc73683b50ec60cfc63a4095884a01a4732809520d2408473385471cc541a616f902320d1025614e82d9057e41a48d280950abe39a206ac0d500494786080912d050941a68348f3f0a923d228eccf1f054e3c0a8e8c5bd23170d548bfc701052d455e82191d11e31454e01c8510a27b1c7446386d50c153ff62698fd4812b381c7a48f0b1e9a01747fe8094a24b06f40e090c589963f527fec6e900ba214c4548ffd1e7e152429450698abe151c7a050238e0e14ea810c6f90a75402607d87ea9ffb46943d88f4c924707348bf4299857a0a620cec0630339246602b912492231bac8a943298e5a0ca2484c23b20d124062518ffc8e4f1c9c81048ff80e2478a47dc03d23c1239603391d891b71bd48d1469d80c21a7246cc6d322ad234e09b913c8c2f019430b48d180ca462a040c2310101231e36b90c4843b080c10e42238406088a129c23104a50966118825884a308c412842578462) (ReplayFast.packedGroup 6 0x45fa452c025036204820cdc14f0396066a40ac063235d0c6e22b84f08007000c6f340c386361cbc06147e9898213ca2e6c0350b991d46343887f119517362e688b31162410c85a918e8e330e641ee46ef8e0a0a5a17dc60307bd025617d86be8007000c04a87190ea2473c73886ef0b1e399c3d58e6f0daa456472e46ef80be14f48e78e710dde14a445190431cd220543d48e671cde161473086c50c02144401c8e168ea31c6402f8e650a4a000c04a8e5f0ea2163c73387b30fd11d4672f806b0a7a39a490d86e70f62399c2948e711ce6161445290b50e0a1f4473088ef11ba39b436287630e2e1d4414e8337052d215e36a9158909f45148b843cf879e13ac23547eb8e62030e06182fc8e3302543f58718902b205473447eb812a000c3f58f1b0afa3c7c3dd87af1e2e473c79247eb800601ac3f5918b109e16f404a857d1cd1213e0018709102b486c3d791cf1ce11fae16382c3057e3c7c3dd8f168c2f131c27b419d898a13da0a6c64d0c7e2d6a07bc4c51fa9027e37a8e0a800739746f38e5b012a000c2c78e67012a14f40a690e51146410c0018587013e04f47308dbd006a143a04fc19d012a14f40a690e51146410c00185870afa163c04f884f0c2e1fac7308e33243a03dc70b88151ce21bdc38f86c10a1920563d58e6f1ce60f548e540f78de613fc02e8233029e073407b47eb812a1c2429e807d10ad067604a80030b1e399c04a80ab038e14f40a690e511461bcc27f805d0466000c2c3857d0b1e1c2404f807d102a07ac0f88e6110ae385c719921d029e03de01c87eb01ee067242bc425117e18fc6ff8856917f172c7324815812a000c2be809f0c2f185c3f4ce051ce5185e3d987ab1e6246042de414d812a000c2be8e628007027c04a88f10006053430b8e5b1cce39a404a85850a7a399487288ab10aa228c379805f0fd2048c0938e611c6620548be89111cbd1fa604a85850a7a399487288a3208639844b487e9027a36f23f4c0950a7a399487288a32086017c45588550b0a39844b486f30fd2397c45f89118c02340c6de8e6f0f5239c473984ef1b7122fe7328815a086385c01c90a68fd30a9c8a7843914e5185e72d805f0a7a439445588551cce07d430b8e688e331c64733414d812a053438cc57b1cc505364788e6681ff48642e6400391e2027c04a853d1cca01a4488884b20d21c6402f88bf00063c343f48dd680070254285805f1cca13fc034884b20d214f411986f321ca228c45288ab2086205442a8ddf029a1b1407f80030a2122fe45f8f0b0b0a3c1a45fc05f0a4a13fc034884b0a7a08cc37990e511462294455881510aa377c45f85851bb205348e448bf93a62abc90647198e323c242bd8f0a8e3322fc48880690466017438c857b1bb63d0238cc05d04663d2438c8ddc917f309c2bd88be984f3cfc2b88f38922314f40f681eb1e923c2c9068f2b0dd201743d88f4f1e9a1f447a58911067e1d8c79f82850ae23f746138f3891e3027c71588f11c5a396c734805d1cca025431d850b0b2201b442590690f76397c7008dbc9c5b396c7348e650dd21ebc90d8e711ce607c43e88e171cda224c19f876323f22252715c5251cd239cc3d78e059c0a16f2478ce61012a15c47a087af11e23d122e5d0e5219e172a706c3370711382e369871e909f01a44274db988d246542354289899a12520a6d04300ba08cc10d81bd037e43f40a683e9051203ec3f58e0b1bb200e46dc4e0b92d200c47154e0789de0e326edc7191bb52abe03481eb11f6377405f80ff043606f487e814d1c0e38b242bcaaf15b20acc42b8e099116137a6efc0691096377c05f80ff043606f487e814d1c5e381e01887f29c0b1f44738440388060702701c06122f9380605f8969006a225444c8811101a0404068833705fe0e1c6ffc4ef1ce5296e1ea86048e3313f405f8969006a1c6444a484fa3ee02c2425c03d23bd1c6640887e701fe05348cf469b81ee066a30bce5f22fa38ca04fc0950a7a0a7404f858f0afa0b6438c82db0c2e3c1478587b31e26213c78a46178c2e380c7038e050f721ecc7058e0d0eea461a30bcf1d1e363c5c8a18a5a813f39a434d8e011cca025434d809f10963c0c04a829d0c2d22fe2c28f368c2f016c29e8f1b0c2e244445f48f19e8e213e3e885bc909714f42bd85711e063c7414e87af0f6a23c43748f191e4a3c8c8ff870320da23741f4884a813f1a6c7008e65012a1a6c16f884f1c8e027c7814de58c9a18fc53f4c2791ba47fa04fc53d184e027c14e8de507d241dc78d8f1d1c5243942c291571145379629e914f1e35309e14e87af14b73c9402e8f1b1e4e24443e88f20909f027c14e853d0af615c452d884f1bca381c3d787b51c1a41fc7054a5b9c8a3c2c3d787b51e2641fc788484f9e3a1ba402e87af0f6a213c36288f10e2e237c46e90431fba224c1438e292406391a478c763117f3c8479287d11e4d213e7258f3d20fe3cea34dc095053a14f416a869b109e3c3479691fb1e8215ec7a48f511ea61f442dd484f8d360b5414e80950a7a213c6ff8e0307d6453c45f8e04909f1a6c16a80951cca213c78288f10dce3c242bd8c2691e30b5478288f11e0e1b1402d829d0a7a1eec3d88f0b1e263c542bd8f090fa23c3c479c5290ec644fa478c585184d213e02d82d5053a14f4704884f11e23ca430b89111e66))) (q (q (ReplayFast.packedGroup 6 0x415682a8744a61b0b1438f530b8ba21c721edc04b07b514ae02c852aa1bb1cb486e4a5b8c0e0834104867514b6061a983c05905564c1a984c2a5260f076c049530581224824402400180020952981c043007e181a980cfdf04a94bfe33a86068003211c4038000a5fb1bd488e52fb8cfa4b7297cc6fb052d4bde312841ca5eb141c2df52f38972136a978c193043d4bbe1e9826ca5db136c43a888aa5d706cc0db8024a5d317a432a860687b70f6c96752e785f20daa972c4cb03724232971c4cb034e089a970c1a921194b7e26581b5044d207e345812f103e235296ec223062320cc343430d862211c418652c58cae4b1296dcfad1b5e15147d952d9851e107a96bc09b06f20522960c49b09724b0296ac49b25054b4e07392c8a5a317542d352cf8dc209ca966c5370b7d0db63ae836986da122c1b452cb81924b260bb8212a54b12b495252c78516107a954c7a525514b160bb8606a5231e24251873d0f92246c48e886f10be4a42961c0e704254b0639e8ff6a57f21c443552bd8e0a0a5295dc67920614ae626384f082bb17bc0ae502f8486110c388902f09de3cb2815c4c320554ade29b85b8a56b174c34952b386ee13c2958c4a904294abe0388292a55b4694811841aa557176c8f652a9835e1072953c4c306f613c2952c17504314a8e36f826ea50b130c94252a185d6450a94fc77d02a94a7625284f4a5371f8c91f52998fc61a5a94bc87910b60c2a94ac6df04d921a641d8868a52709dc1a0529184860c2c23d83baa51f1214240848305160d9c3e8841aa51b1e4c3f0528b895213d2944c861068d4a1e073903aa50b0dec80b528385d60c3a26cc4d908ea0ef2940d239111149fe5f98789077949f614890fe8fe31fc4460431b89820c6a93dc9030f8549e61be927788aa13c293ac885121949be070926ea4e70bcc1ba81130eba13441b5527184b60f72937c0d7004949b608380c6a4d70e641f0526989b2499e7f987cca4cb0e4c92a526384ea0fe292ac4a124a9498625e867f03321e6c11283fb24bf21d441b525d852a41243ab85bca4b71c0414a525980e20daa903c4af240d495e7e787caa4ab0ef4437891b0f953f467e887c6a4a71cd43e6525182ea0f82927c25b07bd48a62538373245149362f48632a49709dc1fc52498cbe1a4a923c6590d2549160be83e0a487197c1f3524180e200927cec7110f12110c7ce523f8bb61a5a91ec91f110a1a1243dc39304ee21ec4338342a47718fc345480183122002814d029077948e67e79030a46f13c4245832ca46b131c3f184f6a45b060c2705229898613da913c4c306d548860ca83faa43f0e4c43c521d8cbe1a5290dc461070602ea90cc6fb0529485e370826ca41f1e24906c91b0ff21f12903c0e5042d3f16260844f1f89480e025826aa3f70a2c1b251f98db209b28fbc26d04d61a8c0048296a3e3206c41c51e380ae153c3798093219614aa8efc1e521f94776020826ea3ab47442be81af016d47462be9216a2db1b5c8b64fd780de3f5a8e7c6f3050905560aa83a4a3971cc424a51c98d8e00b4402880320de3f7404082571222127c17591ae8003024c03f8000a35f1ba402b8911050e0e4c25d91ab868e219c43d51a1805e076c8cfd1ab2275465636c871ea31f00ac8d990d523a9461e09190cca2ff00bc79c48b180e222c28a1c87910b60c3a804c02b22851a7e023826e8337200c4128fdd100a08cc78783eb029e1a7c1409009033545f61d88250a2b3225c2884841811a210412b5069809641a28abc6d113a5450e2ad85108ef312543bc83a4a27f012c37083db04e1436e45c8618a19f130480b47318e620bf2857c02f01253d261a98f48a0ff0b241e98270a0ef00a4372812b11c71d8c47180908c47188c33b4e339c66095a836c4ef057a0e3a479c6e511e538b602682bb857638b2834c2d10db20f441385033876640ca81bc6d50e393cee3768029024a3cea819c6cf04ad3d4636885109e9b1bac7a64f4f8afe1c827a6c029025643327a5c39908393d2609d83889e8f14f43924f4582a642327a1c6ed05093d0672488028e471b5c2c187229e7f01e414c4f3d8dda015c0948f3b867e024486d82849e733cc40494f3782820e3a79ac5890e493cce37c85790e45040605f833f02013cc690288049e5f3cac14c86a304e209bc1e083130696125420382929e570c741e6826a9e531c1c14b4f2786261252792c35709c63f82791c029024a3c8602991712196023a78ec06b016d3c560f690ae9e27144481987169e2300e41d882569e1f01841f582869e171b841384f098732132420e4f078d4609ba736c6d90afa398637c87229caf068c8774e5580d207ac05b42d385a601040358e2c9ca71b641374e51913e1fd412b4e4f80761b449024e4d9c9220fa725ce4d0e2d39162f6815c9c67211441181629c5f42c481b85109c5b1bec36c916b052e09c47fd826e8dc71b8c1384007901a001a715c6e304dd381603481eb0161380690288a29bbf01041354ddd8fe622ac2964ddba0de10b412b4dd980d60afc0584dd7a0de095a6dcc06d0afa02d2613c0430b0e02d2557c4ad09c1274e01d851092231ba4154828491e32014401906f1fba095c8588285050e127c1d682eb09761fbc43983fa91df015c15491b2917f1f9427287e08a1f00e428748b382a6477487e48b186c6) (ReplayFast.packedGroup 6 0x4052715c04d1c55408e03c9022a21301348845347a13a44d47f186fd0f4d4d0e26292e0a68313443ac828d204d4cfe27082170182416299ec18104314ce614590fea667174c2dd531d8936135a988c4cf023e089a982c7030c5614ea36ec6dd0b4d4bfe07292a4a4b31f9482552418fca4272912c44b09bd13ee27d8220a40b19fc0c98220a3f70e0427b51c381ea088a8b3c1111fa944ee26491faa26b134c3ee5133834e132c20c50e7891e120c12d832ca1a70d9c1b580c1248142de2e985a89e7301c48784621898e3ce466184d11902134c6008ad701f2174c31085a71e521f5434b4f299e5216ea310c48d0cee179426384cd195e134c60084b320e217c466086910cfe06643ea82230b6e20dc3cd85251176188279cc4c715ae3ce42638bb709a6131c60084b309a2320456b80f90cfa088c41c881b025e0324820c481042d3d263ff82229e7317246624f29a1ea01cc2db4f1180d60afc05a4e2f80820b2c95143ff805e1b1479c86e7005e1b1432392250a210ff61ff847507f935461db81629223015c4884d4d8aee4c826a5d07123a1352683890209a8f1bec16387209a8b41bc12a4d3f8c9e19343238ccc9a7b339c0928cee9a77168c68e4d39876e095a69ac06511e534c601d92049a5b434c1424d018ba216e267fc2d7122533ee6888d190a82344a67bc6d119ed33ce368803b19e533de01d8e2e99e744ec1db8e5099e300ec36890b099db00bc9824ceb8032439a674cce303aa44d44234ce38da23c42294d0b70a51337e82887cc800b001468448d9892612348e0925922c1001668e80050da60a742468913013e1f82002cd1d000a1b7c14e832119be4bbc3bb92a3009a012c3064005800a4d0a20ac071226500160018d3319c60014004807119e21054091812511b233b220ac29d0eee337c0018d3319d233fc6718d4b000a01e46a386130a9e34c401681d100aa4642002c29d0eee337c0018d3319d233fc6718d31005a352c0e880550cea45846a8863519d60014401808f0a7a153c8118d46800b18540e88055053a42d44088825082a351c6729185066e0d4c1f48cf1000a067a675c0031a66338c091913319e204940948ced0b423522674c20d0cea082c03a90670816410431881c499c70abc6814cdf800633a466f92ff2679337e66f932f19c533a60018cdd0eee0a7495183210096011c0048027009a462c6808f4919b2000c66e829d19e633dc0298ce91a9634f46768d450ab6076c05f8125011e3c844018d471022470c6724ce980a633ac1588cfb19d234e469d81d7112604948b34d0199ba0a74004918b1a6933769998ce319ba0a9c66f4cf79a7e0ac46a64cf399ee0ac46794cdb9a5a336c66e829f19bd1dde6808003053a3ca43bb86d326213ca614e92a3008e01342d34777853a34cc794931d0eee34ca46cc209041e2362988cf33262134d679485ba9a6734d499c8ce29a5f1e942114d01a68217646979343053a340436f83211e6a0a7468d82a905623414686916125de349c3d48d229a034d0c99f9343053a3402697d343053a00249518d329a034c8c6974cf199ee0abc6784cff9a020abc67f5343800633629a0c00319b20a749a08321071e4d0c9a2c4ef1a554d0e14e8f35267734341588d1aa6674ccc99d5341853a34ce99f93230b1234be8fa8d2d9a5e0aac1528d2c9a5f34cc1508d2ea67f340c1578d1aa67b34f41578d2ea5ff0ac497f4d35a67a34d41508d30a67b0aa41578d2ca67734f41548d32a67333741518cdaa6670ac41528d34a65f0ab41588cdaa5ff338c1558d30a3eb1bec8fa5133841e082c1a9812094b7079405848d9864e03ca1e2c6fb11b1000e52d80031a0a1bec46c8d088007000c686829d053e0f12730ce61055a0a9c6964e619a5e0a8c6994a5b80060a746868d1b055a0f166818e611a11000e14e800303ea296c8999161078a1b4c9875133800607ac0fa829d0cea4cbc97f86d30afa44cc8e8532fa5fe0a749978724a66304e4684532f853a16349884a5b853a019c035806d14b64bfe14e8d092662398468140038006342252dc09f0b7d000e14e8e61000608341058cfd00d206f40dd840f0816340c52d93309cc301049514a5b8e4a19d42be858f0c61212e3698e608007212c14e80b9000600f401f80430b4e162c97f484b800600f468480430286169a001c189053a296c9978d0911ca4ccc05b884b0006169a99bd3311a05000e33a85870b0a4c4c2b8863304764cc40015335841a083c35b86b900494cce0368d0911ca296c2dc53319a0a0a8c68d532f853a4a8c6844a5b94b6050c6844a5b8b3a0a7433a80b90b16296a951c32125454cb686a91b2a0ff1b8483f532b912a0cdc9954e338d9e0edc719532b9fba0a12994c6d9059a1c82993cfdf21614c962a28528a6470b5c79a5321827e4c7e01e80b4a63b462c2dd531b82420d6c2db4f2986a601c48c58f28a6330a84048531780ea102c14951e1867e1bb48f051d7841e082c03391d71a1141de36182a90e2d3ca667285b69a8704ac6734cf59f96136a675c55d0aca350a672c0791e5133862b186c7055e41da66bc85f1119335666b8cd5024a049c6704cd599aa04a46754cd799ae33940958cf49e9b152c7a6531583a2184c8f15313841a083c282804300494c4604f85b6a61f1bec38f5133a26618d2986c6fb2619)) (q (ReplayFast.packedGroup 6 0x12dc24a82e920f2221c430909d1faa1d1c07a8346a89312743e554478f4a1f82a22cfc927a5510e24d8b90a68f12ac9a383dca8830684881543f8e1e1f12a1ec7a10fc150ee3a98732a87342742698fd50b663b6a96accd725a950de2978592a86b03e41f854338cfe3f32a18d1ad0ef61c141b3542f84c20f8aa16c70526f150ae3c991aca8531c447494909a4b624249bc52198e223fa490c8e9285e30bc43a48346a84f05e41ee54258f264de2928c12324a2117c3f2935ea847412c1c6541d991603e46055419983e03e45e741ef83de4232a0ac7e51d39494692c9250a82705f41cd9418a7d708fc9de50618eba41829a0cd091ff5479617b849487e3080c7e4886107e221e23fec7fd026106960d291e4a4a34d049f583992552133424e8fe327ba137444388891f9221747e79407041212b40ba9251092a0f743bf82e904821f2c33382190192504c184822301f23112a09cc1312022f7aa03d41d173d4fae916934127d62eca9fec73d05d60c2a9fcd1031fa94fae091838b0fca10cc7b75341a7d64d041cc92a927ba12ac24e84dd110e3f24a0993d3a82a2e7a9a0c4cd073212ac1059133034e501c809849504ea1c04114874705ea4f4c07a811b04b60f749a0816902f2288c01253eba7f24ff49f553d5a7aa324aa10cb6f01f22e7a9fec7e527fa3ac29f5c4ab28264e7c24e84dd11123f3c9fc88871f9250443e5877f0fca3ac49f5825b27b54fe6920875709a612ac3f2913525c24fe29a0c4b706924d0483c541f895612541ee826721dd4fe69fc87a6a83b221c7e49414a80f12ac1cc93790f46501c9e95007a00e20e2a0dc5c11e5150660d08e44a207046c881541789ae3f2c110541596de50045e2511f8cae17a488f541382ea4d52a08c66704462dbaa07c47b06760fe2a06c4bf0445502e7e787cca8131f9469551b1823a46c2a03c25b27f550163f29134a807099c0bc83e2a80303e425f936aa7a744cc0d393d3052d4976957925ca7ff37b49578e76a7fb10cc63e80f917f94fee0be83dca7d711249f553f9873a1dd492253f78a5e16da9fac77f0f954fce28b92e8a7e301d414b417f82da05fc01253ef841218ac2db53ed889610cc5a353eb886630a29f4c48f06cd4f9e7e4822301ea16ea9f2cfcb09b94f8e25c844b19ea48129f0c3e31c56183287bc4ad21ed4f7e224844b16354f7625b84b917d54f6e0be83e2a7b34bac84653d788962cd29eac0f91825242614d890927a701c411453d1921201c47ea53cf899a1f829e6c19503bd4f2e2478485092602529e4cb5903322c3a9e3c48f090a0f7a9e2c6ab0d52123c24282f907c20f7c025816900494f0e846900303814f065a38cbb03262ff29dfc3df07c2012c137506189a24de4179811f26224184833836ea77b0e6c01253b389563fe4809839d0d7d41169be904487e30d041f8821ca187400486153b1893a4ec426d888711123f247e787cd0cce4ecc5d953bb82fa4dea9b6c7a326d94ee624a82e9061d1ff63fe888e8ef70d9c9d4836a8c57212433b87030ef618ac3d353b79da239941518e7aa76b37a46f382a31be90256809809509294ece57e909716dd4ec625c84b517f94ebe0238e52a75b011c883539f896e4e7a9d5c27507f945860389160a75301c48b553a79bd630bc6428cb1255e3fa29d2ce7f1d0a1ea474153a39b823a3c0938deaa743427c87a9004a73f12d463e539d825637029cdc0c120094e661ce8494a72f14cc2db53958d4e1a8c3d3484391ce210a9c9c49520260bdc35f539199ea425a3a6c8eb0e993c9e25583c11e4d4e3e8728ecca71b019c114538b9ac639d49c2c06b05254df63f2937d20964e129afd04b26bd4e262568216a70f11ec1a1538587163a729c1c5d126b54e061c78e9ca6ff031417e537da0964d7c14e825b05fe14f428b8ec119ee39ca9bdc5170cc218329bcc4d30fc14dde39e8e94a6e3060c10c53618eb21afa822d3610e6a327c24e87e526e2112c59f8bab208a24844489079209631ca822c7c90efe198428b9044a6db1e7c35f5361995a1f949b69360a6eb0bdc399481d896a20729b9c89109b54dc664f849d0fca137c444885d0a2e2eac2e8904b0b4e31cc06480f12506313a9b7c40f21194db67e18baa9fbf095c7ef8286a6d719fc11153698972088a9b3c5d121354d962e885a8a6c712bc0788330a6c34d2c627535f871a3a729aec4cb09294d6e28b85a4a45b12b49165359833219fc11053578956060c9aac0f104314d4e3888eeea6a3098c173534f8a2e18329a6c44709bd4d2e39e8ef4a68f123c199534190c2221a0cdc061033545662e39158a1f314fc87c45cd8a7e1732797c2b71e5d4c969a1934687ff150c1ff4d51806e35426a3c58d1a8d34d62a48d34a3c301748f050778dd241da984c05726114c1e2a79306800300cc000518f8ab2463a79fc7071e7d464e02f919291e715244794f3b80ba3cea69cc6cf1a714b5e02c9324a553133495452c58bd24b12085c10b25ad4bc633f92f0a523110c9485251895a4942927c4ab249d23be2b288eea2fb00dc8be4f4f8dae3d3a7a8c0331ea1100e0ac840296a719245a952ef86e24d026a6c06d1a9947d616091f4a39f01948e751df8dc24bba8b6c6f922d945762ad915c9e5701a48ef42c985923caa469c04511a53fde24e8ff6a693207485450158412) (q (ReplayFast.packedGroup 6 0x3e46024e579d1209441cc8075052e1bec74982ad056239746b182671cae4ec2128c275052a4e2c37d82b11d25027625584f1190a293c529825104b60b7416f809d19620e6420d8419249e0f7437b825300d21dd436a803f004a1afc10791e4813b12ac278809d169e10e47444857807a02ca04ec4ab09e23214128825b05ba048c052809d0a521f6e60293a11fb114a65278a532881094625584f114a6048c6178fe91d12342473a8cb1054a0e6420c8d6300d24ec40d1941e809f013c12882bd28ee0af48e0844f09de496c3ed4251809e0944228844f28ed09462948251009e048c42b838c9a3f03e46f44cbb80ce048400588e490af13bc69584ef1d0e3c9c73982a305423bbc6bb87250b1a161c2be8edb1d823b34368803b22b2324c13b8cbe8a53013c0b1837d05ae105e66587e502463bbc387937d19850946027816305fe0e9c617845d09de2c6c7438d2b1e4e39cc20b8d7701120214128883f216a215ca0c8dfd21ca14a43ef48579faa42742da938e8a5316d47664417824602e429e84171c0a239484694191bf9105e0218cf71d81013ea389479009e14a4a3f8399047612ac27a8417083a1c143e88297003201ac65d83df10ae446265dc26906260c84399936c882f01d420b918b0fc1288e45882288a5351c40278279a4b64af43f0404fa8f251c42558123009e09e465d84f50732106420d87d10f4614a40d581a31a3e287c5118c93283e1c441078d1b004a1c7c36a94028a530e6420d87a50f4610649d8852928ce336a68fc399083206ac0d18d1f2002507a68fc20f1a0a347c090833f19dd32ee13c839928e212ac5c08209289509e60279471290609e40918cbb18fa2ff45a380f9010e11346f68d6500ce50f40584cbb824610dca428e7704ee2cd404381911aca38e403490632761194638f90c70dee1f6a13cd483009e51c413c8eab031232fc3888bfd18fa03e4091817d03ee518c03e8cbb0ca25002a31c1fb28c6196c3928df4a8c707ec0fb865b28b7019c05a943d80160482755cbfd18fa03e40918eab1a0a37a471a806f0242006c83881c49d572ff463e84bf01f2087465f87110956048c32882a5054237b47538e391cbe01bca31826907361c7c863943d0389194641c881b026204b42e085c70192426c65b4279838e516c64984370e2239dc75382790e4a14f4755860f0a5e196c7508ea50ca2149a755cc8f0f363aac757528d8e8e4a32a42d45b17d5520ea38947ea903195c0fd547f9f862e02a3ec5c71dc31c3c3b54435886a064471c8d65148b44a403480b093eb27d415582a51cb527d66b0829f1abd27c64f882a7054a35ba4f8ce7f05623582027d47928e2048c105804f0732106489981b9276214a6255839923ca106c27a87a30fa2404c24a8313062e0f741ef86010a52420488c4529963627d461c8c3726da191c36a827b9dbe3b843af8edc809f51e4a38827b0a5251f45228a41197e1c444f88ea70e4a5104053804e93e332fc3888a41148a5104133804f13e2029c14f87251cd151f69a1945b1926323c21b87110f363abc7538eab8dee1e9c353871e93e3099c0538e5b0e4a0ab473f452984f651e4a388529268630dc4f889f5211a3f540d081ed1d56029c8814eab98721c94619870f0c863b72294d47104f627c44fa908d1faa0684881804f84ce05e40778521009d09eea3882ff074e048c7558b35183e31f404384351aca39dc05c908d04f609e429e93b100d20e6c058946d004e099c0218e5f1d3e14bc36882590a523a82755d47d1d56516c5a38087089a3592755d479095613d4a3e9471163630a421c8d65011230cc7ea908d187251fc2e88eab1d4604ac3b08dc3064e3aa2a3fc11713e227d43e885b31d5e3a8c3cd812b186e370c07792eaa8fb082ca388123211a4ec4034947b873641c40e05479a8e251de091838ca8b709dca2d53b1895601a49d880b0a8834234a208fd4a8eb0ab472d53b184ce4ec2a39c07100ea378aa38c37d28df058c7e18bbaa8db01a40e0546b88722d3aa34c75d204d519e66e82690e3d519626384f4a83f12ac24a941f02f243baa31cd0d1bda1254037909ea8c3496c95e87daa8bf01ac377545d80d645aaa2dc4371ced51661be8fc6a8af0b9c16f90f180d643c2a2ac44b1d11058e26a8162a8a744a4702545183220feaa27c18921194016802848f07b95136044864f03c5512e18a9370a80f03c42d44163a45a058a9ebc087011230ca9e8c1911c6d4ec601f83dca73f021c0458b5482c749640b14feb810e359219dc4d327a1094e1cd815307b9058e091925105fe0e9c3f28d2b1d3a0e3414e825b1ce63fac9ee939f084a0af416b845105aa137c7438eef1aee221c36386e9005a015c430887104a620fc4228fdd216a208c142828702c60cec3eb8f01226e390c0df860f0a5a3b342da85af1bfa04a476d433b89be221c9ee8efb067612749d894350ebe304a0b1ce9d09561f7c3ee87470f26058c24a831505d23754092834682c710941d3839107860fec713814f0392058a9cfceb127da4f5c83c9099280d3fae3f2812324a23a741c6825b1ce60a7417f83a72896109415e82d708a20b5426f8e871dde4e7c6bb88870d8e1ba402b886110e2094c41f8fdd050a0a1c269909d226a42347ea87470f26062407a8feaa8971f9469584ab1d624fb49eb83990996) (ReplayFast.packedGroup 6 0x10d28f8d46923e151ee334861ca8f316ec2df85d1234951de29785b8a8e306540c88c0e8d6b1ad435687a6a8df145c30354698db61d12a33c7c128c721dc48747058e0a1e9a1afc7d106bd4f5e17c80c6a73f08f411d836684ff46c413f537189461cf44809361a21a1f22831d129185210e458d5045895a4dc40c1869ea00b0f749cd826e86bf0d7c20d47558eaa4d826f9c5e90caa145c30247318da61c7c148c6ad0e8906d60da81b1004909fe1b492e7052200920b6c04f04fe048c0b6844f08a20e1422983a70e62358c82280b882db013c091816d07870e2ca0a416d898e048c027827f08b60e240b6845d20c6048c1c49367024602e46b19005078535866b78d610546357a0b6c12302da013c1c5816d28291cc60919045273e0f0e9eb8b1a82db013c13f812308b60e24263827f08b61174252804f1a12404c398901501b613840b683c3092a0bf435b86ad004a0a549fc8df28e6309fc22d845d009e048ca2594551ac503160628730a8ab2bf40438b80a89714a401e801301e55116594808718314b5696a941ea887294c05952218f364882a17c5ef0ced4fe680093f8a83f126c26e53df9f92218410e8341031209d420c53bf8ba2408a0efc837105e077a34fd39b0d3e0f729cdc3dd0dc20f829aec4cb08354a2603b81c0a4a30e649ae427fa45a09fa8f8c3df0dbe4efa15ad1f1025909fe0278123056a2eec928827f15f91cbe13a841a856b013c9448123094a131c15a820b27360e641ef83e1092a012c2fc8ffd018a441c17e872f0b554e6e0278b9127be0ad410584c715fa2f2439e84a5176610e42788ffd1d564234754834d28f6125215ac04f173e131c9ef8bc9094a2e442519289024613c41c4939b07320f7c12082b527fa106c42d87a528894e6e5b78afd1766064421c8e391a1a41c40df48f58e7a216c47a939aa7bf013c25289af13564a2409184c7283e12945cf928916de4f7c1cc9244a7bf12fc5e4804f1722128c1758bb3286a216c9ef93fca83f13c41c49441283305e4a17427f8716515213ec27f04fa1fc20ddc06f03754ffe03380b0a7bf09049ed53d385d62ecc25d8878a5134a245dd8b9f096e013ca218b910efe2f2439e8ff509b94f467f984dca76343d40049106a513013c9448b9f17222f2439e82eb0946082c252877f0f92247442f890127fa0324120878f0f1a41c433b85fb0bee0f742d583990e8a40b435687a726f104ce2e38132a74f1c3c3b653a1889a07829cdc901024e1da2944c77f173e131c5b780f9097e4e9c1758bc909464e6c9d0873d0f4a1f243f089150e8e4a229cdc77f27354e9e0278b90a743128c5e493d30e7a20d47e787c8a7370bac25f8bb3094650d45e489150e7a1f226c1cd0920e136061568f5a9af336046bc82ad1b0527c64f88d651cee0aa475342518dea0942483c907111513ee33f84faa71f0bcc1b8832ca71b0a846df538b8a5e18ca9bec2a31ced49f60d5927ca5d74f7c617844d169d40166b19005010e2cd28e1c4c509e944a621b844d168d43c63ef87dd0ea64db284fc0f902c709dc21b93fe809f013c263946e809f058c92c804e9b531d741b749099d0e0fb475844178cfe470a0b1c04f06e6058c227845b082e0bcc47cc75d235a1c143bd47db8a8636a220bc04f06e651a402741639cf2013a04ec3990831013e0b1804f013a1f6c831890911f20b1420b4909813a1f6c4848451067524268e089090816288c9bc506384ea117422d844f270a0a4c957807512124df49c58deb283203e40438b0e990b022432781e091f332146178c0501f212ac09193a71a1237ac1cc8453092a2d3c86b88f88fb7013c3ed8e9c94a701a49c647db8fca0274227845b08ba013c3ed8a531be737cc9c792eb00ce37aca0c80f91fd22ff26f9c06900de43c2529c4ab089e116c22e81232252294c831832b065e427c6f9938f98fa2cd49e88bea9be737cc6f5809f21665062831c12321ea14a4831937d983e31f459a8beb010e06446ae4a5388ba116c22791290246099c0588a5325d7401458d8c2927a22f3a894c123225206ec058801b024243c65299063a00a50646f547db9d561f6a802cfe911f22d1a755d08d00de3f523edd22d0fb5395e0588529007e08623edd08d0fb6013c04e845b089e117472b8e751ac639741508b809caf0bfc1d38123017202c429e800d004e010c0e0852f1cea39747458e8d21ca1b44451906f04b11f6e027809d0246116c22e826701621f6c5294df39cea37ac19f8e9694a7307c47c8b348fb7048c04e845b08ba099c058804f089e358c5c08fe9010e2d1a294c03d01610a5e881822684a7431c38f82518dee1f8204ec163009e09442558253013a0a3c2788c8502461f6c12d84ab07320f74927816309e24b946638fe3169e18043238e9084a7094412d809d095613c4642825305ce1bec832807100ea089c7554253895613c4658825104b602746428a4f14a6048c0358297169e14a460293a101f206446f18253037514a68468df304b612ac129946d0a523f526f9c25b095600fc01e90048a534bac877939a852f027403590f104a20b1c82484ab09e232c46428123014a02bc6618529180a4e8407c8def1bf637d46f683ef0a9a378c0f68df284a3027425584f1190a294c0918c2f1d1234241288399092a395c20e8705052e01c496f8eab9bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x65c0278bab173e2eec25b8417284241e444388891f923f3c1024417832e133c3f28416a4c316cc2d44417a26a1e4c5dd8b9f096e013c5d584970902105c5d9944f24c14efe07c9432a5db171c931c7fb1dc1498621392ec9fb7007400b8120918b133485187530fc117de3308251206d133e0cb804f099e2eac5dd8b6f28424f7424e84dd1f9a22243339238899f065c0278bab173e2eec24e84b709ba221c43088710bee133c5d945f78fca105e5dd849d17922e7c25b84dd11161fe4446881b009e2eac269820b226a1e4c20b81a708b21e2421f8ff704523e943df80f50bee1d947ed44cf8fca12ec269820b213a44d43a38793118a062411480f5068e0ba4a494417a286105c7584197832e49842678b8106e6131c253804f277e2eac5d98b6f0f120e4c21684bd24c612844358915077650d4854526390e246b43ae879324c6409a9dfc4c706e64efa267c19724c20bcc1b984cea4f310ac1fd52619702065c027837d24f22eac5d98393085a519c5b7942124c2360c5e25467832e49e4a33837d0416013c5d587890bee3a62a33c04f094e0df480c8afd17562ecc5cf84c701de0374216839309761e24a4a8bc50c8e1e6ca339220a92b26ac4d793d8a43f12ec90f5493892a0d8433b53cd8c8e4f32a23d013092a0cb4a23877d04be1afa93cc4c7032e129c93c50a38d7e4db43ab87e08bef19dc85185f70f221b6c2d5549181de0caaa47c42728890fe6a4783f9193d523e21f842d196152361d0841aa8d70e4c1dd43a387461252a23c6bb00460e92a1ac73504824e3a3e7c1890f9d50461be9277898249daa05c66720610b7e11c823b05bd4fa62d982268e7311ec1c88738a7a70974077832ea033131480c53bf894e49da9b7c7a5235924662a786f312314b1e01e81fca4170d542df93bf0b751dce16f877305c9450e21f8445169d44ee39a876690774b8c58d46e18dc2011c13947cf811207723c5c4cd288d1e0e3c1878b0d4111fe64f844b167d105e9b7846487f310cc64c435f875a0c22178c28b22760da4247835e849f019490591ce840b50448184197809e2eac5c8820516de2e045e4873d032e093c5d984bd05e23fdc5dd42f1970208140cb84d1009e2eac5b7824f17660e4c25e8b9117921cf4250820306ee1e2421687c9122a21c443c82e9235a1d741fc427d9a5641c2127cb9124b22f24145873d009e2eac250837708aa1e243e48915123a3f2442f87fb049e11dc185824105ba0b7c38487670eda1d1c2e091ad0b6e1e948e8424fa35a1d743d28369082e2f120cbcb9117921cf40278bab09422dbc10189ad13522e7ca1082eb097e4b3c5dd92c717660e4ca1a847f0fde4a5c8a189151076218c127824d0196504410e82f106821f3c0cb827ca59f41e47e688890cce502a963c4cd097e128410184550f1242a448a887907224f7a685c21f03124b1c99c87d127d123d625c941e910712f44388fc907ee087413a80f506c90fe61fc836690cb10fc26d4205840a51ac5c88bbb17921cf421f878909be3fcc85443618bda17ac1d240c586c20312338c455017508165c082050ce22e440278bab0f122f2439e8fe315fa11143c248019eda41547b547859d5a4154754477380824b3a39cc41b04ea0d0a338cb811722013c3388baa84fb1e1413e4671894608b41028b9f17660e4c3c4842d17921cf43e489151a164f4a1fcc79324c50816a35822d084a11545c884a3098a2e7c5d982eb072612ec3c4820509de2f24683873d040f220c49087c8840b1e2425d839305d626b44d4909d226a08143a3879301ea2f24113880111e9081625d839305d6128c84e91350e8e1e4c1a3886310ca21b47e787ef10ea0eec338866d040a081c1fc824d049e1dcc3e7873904f9522e39e94899d2a3a6482ac6db20a9521e25c84dca27306bc3d29138a90b0bcc808832d008e520e36c827086933e942178f9e868b0d2423b8344a8ff147c2d5546b809e2eaaa29c6d50e3e1abc3c8544b835e44e2976d2ed1189511625a84daa84f00fc0c35359897a4d629f7c6a30f211de617487788dc70134371525f833219fc1fd925f044110be36a8790885310a464c843b196110a6214842f193d4fb6006801501614df69be8ea6a78b14242828604a777011c02283dca3e304a46b1505f89360c2a267c4cf20bd47ae24d830ea2bf0f8402583de9e230984a13416d807a3c42027c16d045a013a831c521030a181a7f5d06328891a7e256869e886b401402083dc809f4eec91684a5086a113c0b684c923d63f141bb8399009e048c5c08afd089a34348af91f11fd602e4a259364a3d7129421a844f02da13247e283770732013c34f89ab27da2e045e487110e7a26bc002915f092a0d2c8f891eb013a3ba49b681ab0daa4f129f6c04f17221a7e0ba869f254910d69dd922d176610d45b7845b08ba05b45c0904b09de2bf40918191010e38dca298d62886b10d49ddc7e5209605b2831d3ed28d510d621a922d176510d69dd84a502da13442788377009e48b421a47318eba4fba21acb6f086a418c5c087311a1a2d740c89071037e38e29ddd3bb1fde2eca9ddd22d094a05b426884f106ee013c9dd8b81086e2f24398c7110e7a3a9c3988ea8a777013c252816d09a213c41bb8c1918d210dc3888ea70e4a4eec36a8252a88b4fb4658443598ae048c5948c19288a) (ReplayFast.packedGroup 6 0x361c7aa8f5b056235fa6c3d4471b220a9c6c3544785520a947b4465b8352196c319543d80de01c404e5423853e3972a0ec0f9142d501e33c9448a7ab0f4c3064907920e137a9e8c4ad04124ef680993bd09294f2624e9112a78312749e89448a76f039c10b4cf5897233d4111535f897e4bea99bc6ed10a1492e25d924aa5bb19f425c92dca57f2214345529f8c9a1f0a3fec7fd09bd4a2e33d8618a43706a4a2086bb0d621e9a1fbc4bf04060fda8fdc0e910f717542d444f38996459a1a4c1111ff90676279904b033a0d24202d28717550d2627984c7080a0d2425484f52562119a3f5d2bf07791016279904b20e6067426387dd06920824254904709ea0e0420287ea869313cc825819d098e0d2443d5015897e481243dc87b09e62e047d1d291172121ee279904b033a19c69438bc88693129c8fd419d898e1f74839874702b22b3c5748ab115863e8c10484a9033a19c45528203097e12841a48ad310f60ba424a90f329650d2656784c70fba1e4c84c879f15ca19fc388878906921efc22b8903120a2a0445b8fcf0326191c7d2d47b20613e8e0ac8a9686932b3c3c483488ce312a421284f48c2f30e42208b5c89e7131c2798383208e2eac279847f0706486c26387dd209619c45b78793295a185c2538b9f097e2bf45d98b91202a0e4ca1a887299d7191c0c981df240913ce83987570ea6412c0ac8acf15d22b0c9458ad319d610b4552820325162b4c25d8acf0726131c3ee8793152e082425484a10f1213cc2308a81202a21cc7e794350fde42a455d82e90e6a0df4a2344f3959e1e242798fa506fa44147d18aba99d72a5c0cecceb03393e8e3c4873d1f4a1b6c7d1528b88aa131c9458a9688ff13148b343f79f9221c443c821d06720fda0acc47f02b2048c9af440988923dba0acc159245a102294ed115240608628dbc49508020d92204c40902b246dc958847f08cd13de94f84948813056425484c709ee056425484c704121f7423f904b02460e2420491b688ff11fc74e442988524f028e5c6d3205911fe027847ea237131c94e447fa09611fc8e5933702460e2c88d905d02b1446e88d8464a71b12747e65337a39611fc3ee84cd07f23ac28ebc735280d472e23f91c3898e1f7223fd04b08fe472c23081590246470a8e5c159024611fc8bb91c3a0ba0e2a674c02f19d1420e841841088ff0564104812323860e2c257804f08fe3ac423284098812085a8e1c15904120df48db845520e2131c0ac84a920e6082437e87a70efa1fae24a87eb042d46de0ac9177895251921d2c45508b60e928bacfdb236e1afa86bc067287a02ca0ddd0d7037510a6a3893c88037006c1cf91ca82e710a46148c23084e30ba075c0eb02e608628b7c53d229d450e20784649a67104ca5a447fa28611fa675d1350952470c269908d081e3ff484e8209296a1254062837d062a45bc10c415982b23a7265dcdc11ac604946f54a2383d642320cbc041016105660cb829d0246508ca588a2306260c7ca5b8373094e131c0cb829d009e32ec23387dd053a131c0278ceb1a6634ac24a877d074a003413886a3009e1df41d287a702b217bc8ba865b271545d600a800d053a048c05a8d77011650746fe4d33898e048c86b94b320e612542d98ce723ae34540958cd899d7131c1059177264932eea588a23062652dc25384c71a56125420287dc9447131c3ee94b7032e0a7465d94b106e6131ca308a2319d634cc39286510dee1a9c3d390a58a5e3402675d4b7032e0a7465d94b106e6131ca308a23094e41cc37e85b30ea633ac3928651013e1b5c8ba4ceb832e4cdc027812321ae52cc8528ceaa1af006c00a812099d7065c9db812321ae4f5467550d782460ccc86b8d6102564e346de4ceba1ea0c543be8ceaa7ab1a9c9dad0710f4d32ee26387dd032e52c41b994b714460a748e08cbb1a66131c32886d70e4a41cc04f91758ba21692699d3b526a64f5265dd4b729620dcc0cb829d2382115c51184c7024632ec83985b31a66194436b917519b2102404f85aca2eb065c14e94549a674edc6998d61025610246ea4a23898e0a74027820b226a42745118ffd211a103c2da85b308ce4c940f781eb0efa45d46b08315276e04ac6ea54b7832e0a7409194b7284552f614f8e64a36f33ac00f8120944746dc51154bb8b5e41caa5cc3a50929000e0018332a96f52c42539464a2eb1c948ba8650a96b0564a59c77d0749497e25e925ea963412c0cb829d02460e2474e538784ee10dc9c3924aa95f0a4c9c2807503ed52b61018b6ea95705cca4a529d88b64a72a54c78926ab40ec0649370a67b12bc9aa48838322220a125c4af01d64cf2124c24904964562a53c4c52119529661c824318d10c0694a9115221216aa103c49f06020ecc1d48206a77303249dc54a384863972a50d13306a64b8aa10c73d2841527e24c83bc85db0bb4065830ea93b17e42d5549b8e7a3fdaa4cc6e90dda1d9aa4bc241077152560768212a9270c9c1c5549198e6109c63e5467893a1f32a28c8b70c3550d6175849f0fdd0676254819ca8431e243e45015872610aca28472f9f9e1f241d7c85d0fde0ebc18544cf8e7a128c7e784cf0cda1f32267c2eb094621743f783a927f9105e41a88390fde219c1c8872f068108161049013202a400c9fc4197832e1f94102425d84ba5242102d04b1702)) (q (ReplayFast.packedGroup 6 0x567e28385050bb216527e5d4eb1f964bcaaced519130943262e090c8aa3719e424e951aaab31414aac8ec0a193141c00c801f219216daaadd55b1369566628385052b324b6c2a1959b8aa2368aaccc5070a0a3e9c3ed8fb2a11f423c26d50019a124002acbc67929e548e691c88caa57f4afc48f5595889e13d2419c8332a1525b6326863f12d9564e38487c4a4ab10fc3c4849d20624954490847526e556463c8958f8f123a624d7d56d135d56360739388ab171aa435d8790ab133fcc97955878a0a142430347e9889e1fa2abfc4a52afd4b8626992e0ab0b15146b7525f872610b43cd925eab07118438f558181560802abfc399089e0f82abec399089e130420c55598a0e3b34aac85431ddd55ee388929eaaf3254c4d3819312f155de6bb82a11d0d3b8e7718ea50766399aabac9f52a1955ce35b86a90a0a55c62d2956f8b4e0c9c3a2556d8412400281ac373206955ae1058676aad33dfc78d83071bc148de2539236aacf11748025565aaca55a42a695670a7a1ac435485050e3a3ae2ab4c5052ace141c7595567aaca15042ac85072ab23b1aab2d5652ab23b72ab2d5650a86141475b42f1899a0bc2ab2c5071d8918c628385090c61558e75b8ec50a8a35b2aadc5c30b922684aad892e9e0b19f425e8f04aabb55244c24cfb99f6400410485dd134133ee28385052aba400467d8d130a7e3452ab0c019002207d405981431d25556629e86b10d521c723edc55d0fb549c61cc84ab24e1547625f951c9a2b556468a9000aabf0dec7e2555b8bb2556aaaec5051a224002aadc507022216e24eac67d06922752aacc68f1a564002aabc20b200155562c68724a38f101c8e3519b80d6466aaa9c1250119554602981290ac60242aa6c0552a99553e3638716aa9b00b40e782ab0125552e0f5946caa93128c39e86790f99551e254933eaa771b24a9d46158e2a1c3c5e846118c2238ec30a8eca8c23184c3088e40912f14fc44b915699a3334461c870f18653346388871519a155160748146aa8707d405b5541827a49b252dc06914b534b615480571a5945ee8bd8ce4aa7f15dc0a18f0c8b9b017c09385ccaa7b017c8da553b806a1442a9cc059005607540495537828602e204bc2a5012d54d637a87208e7f1ca43af873ea5ef461497b9022aa6701540e790aeaa632014a97d04322b71b142ae915aaa5b3d048d9410180ae0494080552b805204ac04850af8aba42ba15cc06b00820ae405a421989520862a94c6d9059a0c8413655278ec21ca4183873eaa4b13bc1c34d2d8dd234b2a91cd61055e0aa472d5521897212641c984d707ee221aa8fc4b709ba11c62388346aa3b172407c8f48aa3712e433e9092aa33128c39e8cde9e9319f433c8f489afb13246be551788665112a8ac191212e10ac0ef518380d200fc8c1551380ce02ca9d7c2cd275d4c660169318a75f0c7c9d755118c1e43828d1c58d2345438637990e0aa1f1bac46b452da16a14b2a86ce5f1cee0a846b2425980760962a52d4a519594c7ea72931e8c2f185c6564ab3956630d258ec0e907020cba559cb1d01122acaa85c64d0d154f6626293d8a693126439e9348aa13064425e83109fa7194c7e952458732114c9225507a17a5122a82c37d094e0c6aa81c49d0e7a499ca0f55018ed21fec46754ff9122507aa7ec20b20e153ee95f888ea9f31d5c2db54f7a1d248ea432c49910c953d63888ea6a9e719ec31f8686a83301c497c43ff80b20ffa983c02d260d05b609e816ca7af117ca0c4d39806e34e2986c6d52619046608c93d6a9e300b473248f1806e23c28d7c2a9235d472615491c8a1a74e7c86948b380de22ca452c06f1149248e27e892299bf19e466f52ad80ee4ab2a77c9d70c8225521d1c20d074536c631394e69b4b36942aa8db0a9db128c3e551e9847647a29afc0f926bd53ae25c9204a9d301d487e540d81f25032a73c0770a755396009800901e53c167828688a9c708b41c254e18d1643a684784dea00b1294874439b801a0e6c0b89004a9bf1924a6f49cf8bda273aa6fc64d14f9537604481e0a9b7358c74982a91ce93eae2ae8faaa4a3082c928417f82fe1382a6cd1191eb5535e32489a0a9ab19245cd54d38c922df2a68c6d50db20f7aa67cfcb283d4fae25693eb07c20f7c11c817ea99b1274979429b853618c2a65c1890621486e269921b2119532611c823b05c5511e11c9446a8e319f43ff821ea437134c9bc92e11fc651c490d54c78c923302071c0e3004953161cc94c3899a10624e7c39b139d477636f91dca983499c26f4cf5893a33d2a5fc49d290d52de3c783dea96b14ec2b685a4a79f01c49e7537da6fa397aa58c00b00120482a3dd37909a6469484654718d7a1acc3d354618a1a4354984539389564e4aa2acedd1cfa0a9c752544784760b729e7d25d0dde4f3a8f8c42509b54786266879f2919414633e90509e5b37b475181271b8536d66da8f2d1b9204946b54f5d817e0a8c8f04f2d824e04a46a94f0d80da010405a4f05906608826dacdf11b6a04ac6ab4d9d9bd647c474743118cfa0c441104d7da6da1f826bdc399051135e66be8d9d1af60a8c1578d789b3b35f415882a71af135ee6bd82a91e0935f66be8d9d053e0aac6bc4d9d9eba0a846ce4d7d9e5a3c341528d7ca73b05e40b491029eb719343248b189b233a3c9ce8d629b0f) (q (ReplayFast.packedGroup 6 0x20e47e4885d1036221c184812d263a090414f807d084a0b746155267a94e004407b50118cfa5032284c49d24ce13721b5c2f306d60dd41b290110a120caaa82cffd0b6642728e1c7e3238553ee1168c7e83bf12e40ef8220a9af112c24e8fcaa91b1d5c3a986bea883155c52c53eb88164e12993c02d0542015c9938286a7b30b6435590c6a3bb0b6404f4011818201140085041a0823f5286ace2b23ba16b2698c0e328fd274e3688d3121aa274a014c0530052554a9e8ced91bf604a46ba4f499e9211b466f451b8a3603b42d353cb8e6a42da9e2c7530b754ef63808355238e0a527ebcd7b0f4d00460088fd69afb00446be53b380224f620bfc01102fd4e7600893eaa72700449c9536d80224e7299fc01127794cb600893d0836b00440da41a580220692851c0112145231600888c484ff004413f475580221d5214bc011052d4c660089440a1e3004487851b1802246c2881c01122054bd600893b2812b004404a52dd80224f2a937c01126d9486e008933ea1a7004486950578022415a82cc01120b147a6008926e9167004445948a580222292877c01121dd1afe00886be804b004401251d98aae455a8e4c4ff2a1d376e3748057055600b48e482871bb610e40494ddb8d8e376c40251c980ae1b1c155802d109a214c837880704ae1114049519380ae472451f516180da15c4838853aa24f04a486642bb80960aea87cc2cb2a7d43769969008a1931bcc032915921f2553a832d0651ad215046b350658ab6153c7594fbb8022551a78ec06b057e4672698c02d00aa024a52fc73d14bd33ee369874499d301ac163919c94c71bec163945c94b33d4486a952a94970afc78e4a3f80ae4c624edc13d229127561619542831b063438b49cda3fe34c446f452d8a5a20fa4d7c2d52a6d269e3838db09337055c801848109c126562e9875d10921cc499985b70f461e944c5c11d0a75254e10480e712a64b0a4bcc43d1f95259e2f486530c09254e2ea89458bf2169a497c5c921251fc6247848507b91dd605f919281c7004406c80e281ab004406f80d48a13004436f90dc8a0f003489345058eea523200cc5d90b350046aab80112ada25e2008c01919f626bc00885050cf24b72282c0f52435006667d89af0032555c28285070c7e276c96289788a0f18ec00c85070a1205dcac3450999f626bc31f89a68a0f33ec4d7867d0c76006400885070a1218cc0c48fbb1f9223243f8892f2ab6170433c8688925f33eca6b89ae8fe3006428292c48d6308c4368803b0fe11aa626581a708a63d2a008d56d0021006600c86b0802300444cd401980321aa432689528d53006431d93c5003218ecac581832b0d18c644392f28033004449786a9128a29642e4868b11923f243408019139a19f44b39097147e133431887e50fbd25fe2e494e092b31724a7d492f8d021aa400c90c90d16235444892252a3625623bdc5c90d150dae179837506d51ade24c843d09b51aa635486b199f626ba354c6810d5200443f295588d5355844ea8a630022292c34086b10d521c7431887e51df63bbc24e87630ebe337a00cc63100324272138c2ab19d1008e26687de80331f94008c01900221ada00cccfb0cf226ba008c4c7125e008c1c084a70d621aa400884f10032405c230871f04e242cc943897e8d6f1dec35b8979131633ec4d784c70ef618c44a9864d2a12486c07a90650fc21e944ca5065aaf251c24d0cfc9119253ca3bdc47f00451ade49792070047555c49786310d6e41f48138e79235a008c8b046bb898247621d2c44f20f5008e261892f06e6129c27882f300461aec1d28d090929007e26387e0803324bc25386310d620064261837305e640ac4d0877a803324bc35880230032004400f90652a0a47a235bc6b70d621aa435d9175243718c497a502789860dcc81349859d0a3be419f8dfa81cb0394195492faada486c49785c119f626bc4c28952936b247c442950a930b26144da9577aa1655ce465956b9f9e55228ecc44f1e953606abb8e729437476450d829f1b013b266e38e63060e3b2290dc92f0b8233ec4d7921b256225e44da867d2b39486e3188011243555960898368aac31764497555d8cf248f4aa4503983ea07ac31b500189520c6a7aac4c3207136862a485631b413456265908c94373d541518f689343115c73c47e9894a1fa2318c63113171704497d573200118c64d0892f0022141400f86312ada262c07985e10b4918c649786310c7626bcab6868b11963f3caae89b4934324bc35b86a90e89262e35b86a90e8a14142d5492faada24bc4c58e8e925f262cab289af125e18c431d87470d621aa4283837f07020dd438f85b901ea04e4acf95990d16286c525498baaca24bc35886a91316050c1bf83810e3e567c4d0498b925e1764ab286b10d521c744da8631131626863f295591341262e2838505094e131c27889a10e1e3ae476395612b0924be3188d15136a1d744d78509131624bca8e956b12f1559668a8630aa035404345555b8a0e1414ad04a1b91aa224446488612a3e286a52ed007044525b625484f08c6355944b685d114ba18c47674a5d99f626bc35886a90a0e14142e08a5d0b26164438f80ad219255b4aad4a5daaca25b6ab689a08c6333ec4d795650a0e141431f8edb0fa218c44b68a5d2b43164c35886a90a0e14142c880af0e3d) (ReplayFast.packedGroup 6 0x1d14212823b047e0004266841a800307a4212823b047e25c489981c71d1627940648239140e14f405782dd00020ddc501843f13fa4a944c040019376048c11c89f91fb603e46fb8de70002355a503c1e9084a08ec11f8971226626ec52f8a0b0cfe3a2c0918a071a0a27e47ed8d1e9a0b08ec6828425047e44cc4dd89e50d661aac35e84c9267202547358189092e35c625c93e50441281e00b86b3084a07a44b88a5f0a7608ec11f91331d1608f41f48d710992281c678c0f51b51281e212823f1d1607a44f283e9047625c489980170d66297c29d8d712672062450389bb141619fc3c9821f106e3f2445d888719e24554321861e99e31324426906f1cd6398c019825519e245f48198ebb1c42180c7784e6b93ca1094355823b047a280c1bb82df24260d9a731c2391a0613248098497290d35c64dd8123047227e47ed80f91bee37bc6f3930122a9297e11f92a892e307a44ae80c912e211144fe84a5042e26024b8c95d0896280a0f4c4251d1608ec11f83e903d2398c20d8419259608e406680c90246003c00b931b016646947648d71060e357c4b8808914bd25c639e89709ae31094359823b047239ac7408d7122aa213483790331de240dca648ee90aa227baa62ce95288f0c1c72e531b81924d92965c6b90d561d128eecd092025398e74580c9024608ec00780170472120426084cb09923f6c72d838b05ba0b7c9d1858d0165396e064821712f5385e1c58dea83d3109411d92cb03d2531411d823f226625d411c8189035e268c33f93fb094a265c25c94cf044107a674592cb12f608e44c681e9015e267470b81e5035e07b44d186431cce0ec470f4e17884a246611d823f298507a6212823b047e530c0668e8b259625ec4c681e9047208ec21282e3288e08fc89989750d7206240d789a30cfe24641838e171ae651a46b84e178e1225d4092812b043e20e43fd876d136124664ba8123002e08e400e8d5f024a379c10f81211f920ddc44388f5132d07a611c823b084a08fc89981c70246005c00e83b3076a396c6af8e17024a04ac6f38e65024216c419b93391cc607a448c8e669f6f08ec11f8213042e079424084189d1747747454f2d898212a48094e8b82460fa47458f2d0d721aac11c8fb724f3397c18391238e8a3aa27dbc29d02464c6c14e8123001e005c0588fb72a3613042749123010e33648095123819240ec4a74fb7819249e42278fb729f6265a796c29d0246003c00b8e8d22463cb4a7180b112ba021c66c953f14063edca8d553f898213a4809551b853a11aaa71c1232637115c1c75123853a048c11d800f002e08fc11c91232a1a44cc05851238996082c14e8123202613a4a714e8d82460fa4745ce8900c308ec73a82391cba08ec859829d001e005c1508d631c0a448c05a80b11b72309c71b8e910a7a07c47468e8b00c2184c70c86d112454776a11829d0246003c00b8239047627d405a80c926360a74091800f002e08e411d89f5016a032414f82ad23ba39faa11c23b0472508c73a531b9cb60a9c73491dd9b72309c2c685ad23ba16da796c29d0192048c11d800f002e08e400e937d2a1a36e405a8e890b1a4c6c7964fb789aa49e414e8123001e005c0588fb6a9f70a740918017095a4a9472b8fb6a4f3032411d823900fa021c4fa950d08a64e244a74fb7871e358a7d0c01d002e003c11e932d024603cc11d82391b8636f46df845108a602c46a982a112f51ece1c992788f571ecc7cc87ab1f411ece3d687b31f6d45de0278ae09fcf0664216879b097a3f9a1f0c39908a60f82659c4b927ca50325a4c73510f50c265a48cbf0cf245dc659951b17fe0c2410494fb0a121cd42d485c1212a19dc2f48cbca9f712dca7d551ba2ee32cc25c8b49197e0c2433c951b0a12170439a85a8a9ff18f42e2868aa7ef064c3208310a0070444114430986122ffc52380ed18b3134c7fe900322050c260648b49197e45dc33e93f701ce2b5407c940d1072219c1848fc318b14fde5a4917724b231fa91ad4ff11a92d265a492b4985708248384b49a2ee32cc5a48499245a326a5a4d23515aa45dc659865f0ca619745a48cbd1972112c0448fcb17fe48b42328d651856451a91ad1771966481c62c849b24862d241f3922d0ca6326c65e897906922ffa8bbd2b122ed41f63ae907ca2ef556ca9f8bff169248d465f84a909c208248bb8cbd037e19040c991a71c7d45dea9f8bff169248d465f903b22ee17042e28cb901e24fdc62c875d2a9e31fa8bbcb49246a32fc25484e102be45dca85554789860ddc7e351778c9a2334417922d193611148bb81e30caa551a8bbd22d193645dc32684451d4a13bc74852358fc645de8bb92b1169145de8bb84a92ab232fc91f8ad50d2a1a5c2eb8cb9011235dc8a49234aab35564aadd28715a95566a9f8bff0cfa5564a8588c91f9250348258c7eaab354fc5ff8209148e17049438ad5098e41cc3ab904b0fba1d4c63f90c32a9e1b740788c58aaaf1904343554f8cfa12fc07c940d05d620e47e4886711920d1ca8587470b82171465c93f7197a19e432092faaa8f022465c55438ba61a5a933c4a9042e499c270553f898a12a45238fd51d56486aa87c7a10f3a1afa615d46d001a3c52184c2eb097e0d1c3a3834104360bfc091833719660e2c18482230cfa32fc6e085d31e510c2624d8275106a)))) (q (q (ReplayFast.packedGroup 6 0x106414180f31b7a36fc6e1836f0c0217f46db8dc51b761b44671883f108e3f7444e91550a22371c29e91a486df0004091800f003a059414180f319ce08f4030807f047e08ec20c84951b8636fc11c8dbd1b960dbc6db81d9129e08043dd8dcd05b237021b7c3d90c0644446e281e500761b446a9855b28c10a0e11d807f047e106c355800f047a005c00e932d2209059600e800f00fe005c09180011ba203cc9ce80cb1d5a059414184c91fb637e4144843f283a2722144c9c101f2284a141c165003a003c00b939d019608e47378ead1a4608ec11e823f083212540c482111c460ec44fe8a29138212e4a0f93c1049f221c0f4c6672401059600e800f002e4e7406582391cde3ab4691823b047a08fc2659133092a084471183b11452112c4af407f80c21aac35e84510f2205941f4800108aa116403f823b047a093c26481e905061d741b34283866e08ec74186b90d560b5c16a835b1dd635cc3a28ef70dd224448a08ef083d308f419b823b1d060a746fc836500ba0b541408d73109a410c0f4424f82460e2c74c41e982523a6476b82d70b3e3bac8ad8ebc82cb0184228845903c21dfc091800f003a0fa4000845500fe03cc1048425053a08f43c48a2909be222c447882f110a05940af8211289a28b428b81e9049e197432a8a352b2e28c2127ce9105ae44048068ee483d318ec32386050bd228c20b2c77f0246003c00b823903d228b4044864f29ba02cc6af8d5b006e34e40a78845104605920f4c51725d21834518865d2b2e28d2042c78913f901fe35586bd0f2237440f081e900fe02146e082d51aa507a611d8dbf047236f414e83b71b6e370416b82d51b9a354c37487b500ae02241438dcb109a17fc7278dc483c31e244af407f847636fc11c8dbd053a370416b82d51b9a354c36386e900ae3f7a030c001024608ec00780170472007403f89e503c2109403080f31b7a36fc74682a11aa6538c05840618246000403f81e113ca003c11e8017003a0fa40658061070a1324a71932d2a3507864f2823b001e005c11c801d03c203cc0f4937d2a1a3a240658f37184e46f42d241e9801e007407989e50476005c11c89f5019614a45018fef087627f203fc001047a08fc141807f19ce07a44f684c1092a129412741e9800201fc09184d5071e370203fc28300fe048c35986ab0476003c11e80170d7a08fc11c801d01e608241448e5f1d12032c1c284c9012a106c996821113d2386c1db81e88513048c007801d01e60824141807f0d661aac11e80170d7a08fc11c80cb13da0a2472e83ad0bce0dbc2648095265a08444f483b11c31179e007823d002e007426581a7265a256c21e89e886df279c091836e875b048c11d823f083243fc26589e706df3f6c7ec89b68513003c00e80f3019627b41c28209051212b421f89e885131324809428380fe0004091800f003a0784079820905063cb41c74283a8463a220f0c23b047236f46df829f1b8501fe00081230d661aac11d800f002e08e41f481e11b7a36fc03f806105460a846e68d531b72309c8d18dc71b8a225c6e4407f80fe279c2648001084a3e8400081e1049f27a435586bd0f221e246e841e182461aac00786bd003a03cc06581e1095a093c4f487910f120e3c74c424f8246003c00e80f301960fa41c7806083c3048c007801d01e6032c10486b30d561af411f83e9049e01840f08384849f082403f86b30d561af411f89e703c3132404a40cb84123cb203fc0010246003c11e823f003a0cdc03f80f30412032c26084a90929032e091800f003a000419b807f01e608241758425047a08fc1f4838500c2341c4f6849b096e4c744438879051208e472e8211095a38641d689e880ff339c6e0953f0709000609182391d1601fc065800112f6396c4f384a9095a0e144f689e9288e12dc7fb40018196000406481e1049e03344c3424f8192000406581e100fe048c1278ffd050611541b780f9019a25d21b7c1231c2d0a0e7fe84cd019208ec00b8021047e106c20c8ded0f4a049407c81bd1aca3edc4ba424f8d721aac11c9279099a005c00e8121211a1aac11c8455081e4de41c5902d29890786091820b1fb634246868d3d05aa3362066c6b90d560782065c4c900fe0004745823b047a412c3ae936f06de0d9c07a80cb06ee13b472d40cba35a1e4c11680c9019603341278283259225d2141ccf50cfa19fc53289a3132a198c95a424fa592265a066c22d12aa18c44b1867f09363f32065c22d066e033406580c9047608bc00b8021038e06f4318828325e2064c41b8e351176191c0c9867f0fda140c2f3824f0c3d0a0e11686b90d560a0c4ba46318d721aac4d18283841207861098745293901fe0008e8b13ca01fc228845908aa27f44ae8a030932078411689bb0c623f24a75936f141507860008e8b13ca01fc22a8a03099a11444fe849908b225741f489f9096e135c443888b10c220bc14192e51416191c7fe908d01ea062420794dd03c21f84095874720a6453c1a2428393f2048c4dd8fdb01f2385a03fc001024601fc4fc8283099626ec7ed80f91bd90a0e03f80011a1a048c8098e89071613b475841e9a20a3ab203fc2390002397c11d8e771d16279435c86ab047e0fa419b84c92672106c03f884d20de0954891407fa2aa0a0c1408ea10dd201fc8d28ea70afa3592000c6b90d56) (ReplayFast.packedGroup 6 0xce21f6c2391ce608ec74386b30d560fb414e821f05420e343908d770afa04e42dc43ed864e3754780823b1d0e34a41f98d7712e20dfc91f89ed13d626dc19c83ed12c525c611d838d1fb60b5c6fe8459024a24fa3d7ce9d047239cc11d8e87054612cc1ac84c709a613343eb8f0107e635dc01689710f5e048c1c58fdb05fe37f40408129107e3b6c72485af1d990fce11d83f3071a3f6c16a8dfd08b224fc50a80f913890fce780823b1d0e34a435c86ab027237f419c837f05aa1d1422c85d71de90ce64f689e713d60ce41f9849d218241e23d7c2391ce61bc400b802100ae00b44b88091219a200c7668fdd226e1ebc7218ee70c4e07124b8c5510ac63b342d78eda92cf278438789d092c7137c4438fc919ea087433e83f51481253e6959012924b402c742490989a2125230fc61f09bd1e6624d8cb28f2b404407c90068e77120411e82390e7603a4199473b86fe1e540a1873a8f2b0c9c3ca86b90d661f5424686ab0b7a05148b0956e8f2b0dfc2408139026e08f411c83330e773f0c4bd86b3047608e470582828e6f025c514465988ba06e20f0c23b047e1094225913303c1187e21f8433144d136e25b9502845f197c95a41b9847e08e49fd4097812e268c0dc80cb8ca64ad204bc0cb129e127404b93e312e9025e269820b03721ae435986ab001e1af411f801d012e4e4c3a2834901e642da04bc61f0372032c4a786ab0d7a1e444c68789012e26c44a7849d0f921cec39b86470896249411784db120e222c3ca87990ff2235c3e288950e1e1d94286899d0ba6145c7d7461f896e08b44c341b98196253c22589ab0cf206e44d190e929e506e606589ab129e112c24e823b047e187c4c881b9099a1e944ba84230972062432c461f8196253c4d5864d0cf25424a7e897488b3242478040cb8c3e17a422c80cb132210cc35586bd12c61e444c687891a8219da4b1c61f08b208fc11c817d07ba255624390708c3f032c4c8843308b21acc35e87a713461e6c75744598196264424e86b30d561af422c89a30f4e1e6ca8b88871f924d644ba86910c3e1e444c687891df9187e25592cb0c3e3bca22cc0cb132210cc25a849d08b206240d4897512aa199ca0b4955893a032c4c884b5086611640c481a912ea19644d581e7093a545c4448fd31f9e4fd232cc67d282d11660658659135619e44aa8991047e08e422c877f02fa0f9424386570d664934306916103f1116624e8459280d196632c92b492ab032c4c8849d131a40c422cc9211122545a065c6ab0d7a11644d181af12aa25d44b18791131a257c4d589670196491a4b1c23b047e08e4229809d09024fea4afc679093a10fcac4903092ab116497289a288b311647f1897488b32554229898d0f1211644bd84250cfe12e424e823b047e505c9798189111613343fc84230f261efc38889b092bb19e4a03895ba07a53ca4aac67f093a24640c48d708baf175c5004911a98a373ca238dc0912f191c3cd87c08d23082c34841b9899608ec11f81b91a5d21167e792ba903319f432688178cf21a1a03fc64700fd0b8635986ab0476003c00b823901661c7417046b78cf24f02348c4d3202518f6314866485bf131c16f46318f122702030c65d00c1178e2f1910e85bf0b7c8ee84a90c3f05944d84603853a179e35986ab0e3d175e39e8a4685bf342416f90128837155478942df85be08e411d90b30d72175a16fc4a50d561af416f959113d10b7e25484a50d56003c01086bd05be13ac876879108350b7e35c82df0baf33ec74a441b8472445c4c643d98e7a28321d9c78914710eb63c4893a86df08ec00b8021047e06f49ae81c0856b4194ab142898d661aac11d800f002e08e405a87210507548c6b08e7f054239a210fc6b30d5608ec11c8e731d0e0a8c1508eef1d3a468c6bb41658e7a2602065c59d0b3e42da04bcff30d6d01fe33f819303bd01862eb86908003048c0078017003a0004030807f02ca1dfc04b80cb273a03cc6e18dc105b21edc6e640cb847601fc11f84cd0832032c04b807d000227f410f92e522660a0c144812d103221744fe8a1305d6240451c428980fe032c2668001012e01f44fe822d043d0a0e00b802101ea449210fc23b047e10640c4841b047a27041418cf1056a087c33f87a514610a0e4e0823f14260a2417584bf025a4f7c40b40cb82ca1dfc0658df3024608e4000807f02ca0dbc04b806101961dfc057801700420eb4141821b037a24621d6c5d10d721aac2c287450b490e1626590128507003c00e80f3041208e477192b5269e084480984cb05050dbe6de83b31b85032e091801700fe08ec11f8097001e02cc899816506de3c540d780cb00fe08ec264809702ca1dfc030823d0eba0d9c16c8726819708e43bf8ee302463f6c065838501f227444eb863d256a27721c2ca19143a18f495a8a1e86df01fc48c40cb9bda0ecc6f3409780fe08ec11f94c30472018411d807f05c6059414e8001002e0fa40658dbd1b7e370c6a986cf076600b412b883f108e3f744039155012e371c6e99089234a372c29e93088197048c030807f02ca1dfc35c86ab001e005c00e80f3273a0dbc3a280850f1228e439e8ea91dea1ee406587e50cba3b7a1b7c23904760b8c35986ab0e3905962668164850753bc4ee416582ca01fc030829d0002048c11d800f047e08e400e83e90836)) (q (ReplayFast.packedGroup 6 0x15b46ba80371a4e188c76c887d11a6153c8688ee491a70a848a8487d83aa075c75793231dc9188e3798e9b0ada35d415081c10a96461a182ce9b0ada35d4150802d00de01cc7208ecb262a3b942ff85fd1c4a3bf40e4814f1c65070674d83051dda15b46ba82a103820b5c75786230a7a152c2b08ecb1dca40842da85ff0c4e183c77c8e25266e3902311c3051dda3a6c0e082d70c463aba43ace491d951fbe74d86238ada35d401682a100ae0e14049880520de40cc77e8d27210d0e160ed81d51dca17fc71241c1860a3bb43f7856f0b06479c74d83051dda15b46ba82a1005a1fbc2b78ecb0b063b9498a8e410c4621d4712815300ae349c43e88032a56024c6e981c7146a234c87e8385038121f674d83051dda15b46ba87ef0ade3b2c3118e4890eb3a6c1828eed0ada35d41508ee500ae54b23f7c3051dda3a6c2b68d750542188c6938aad13de04ac6e980490182436401246238dae152c2b08ecb1e663b922b6c06702720b6461343059d3623cc6e98049026e168c7798765060a35d4033856d0a7a157c05a8ee505aa17f46828eae8adb019c74d813700920a8c37486c70e2e237c46e906f1fba39247658571016a02cc16a8eaf21423c3c67d430591e6374c74d81370b463bcc3b282a30dd21b1c07a8d251a4e015c01685631bb641dc6968eaf11be2374470833720de3f74403808104ae0a1c049830506060e4c25d887d0fde46bc43a88891a6a1ecc26b8ecb031207440ca807304563b94271856d0c463302479c0f51a4a23cc6ba80570ac604ac670919291e70a8c3638e9b00ce04e40218cff1d9601944798ef906b6341c2c28ee51a3e23945324d1f9dca3a6c05787bb1d5e381c7804d0780863a6c05a82d51d5e1eec77285fd1a0b1edc77e4cff80863a6c09c80671a4e15c405a82d51d5e43442c84cfb9c4a07947204cf5916a3be2678c5b51bf523062d18ef2916b16bc76c48258b5e3be23f9d1571d7d1cfe423889d22ad1a6e3138ee488371b943b1829d0aaa47fc46f90430d8a106c8ab802f1ce235d41ebc2cb1d350f2614e869b0e7e3bf48ef921707ae0f2475784350e9b0ac46ba473f8dca1b1427e8781118208cc8bd8e848d3744fc9018efd07a21edc757450d8ec61b942aa86c50a1a1ca43a688948b9f488c77c8eaf057e0ab473880411c5e3bcc2c885850b163afc76c87b71dfa44fc78583d70792389421a803905fe429c81f873e8b231eec77243cf80d6010479742599d7e1b1427e8ee5053a14f469387110f761ed47808eaf1dfa13bc1678e71046200ec1518e8519e237ec12c857723b6461479f8ed91c820fa41e7805b038e07c471291571246053c44a8899113e18fc3f98825116a1a6c2e742598e1213bc6788dfb24463be475f8ee50a7a3b2c2c891710286228c836904320de0bfc44982591c4a0e9c8714cf182720d4c1c64ce98272339e5da87bb0f6a3c047578efd09de0b3c1c78e71186b0bfc67b4bb585aa29963dd8eae94bf29641388dd314b700447124a4180de01cc3084a3583ae074471280111c8128c62f58676945b19e43c490bd206128a62228789241a2702513c02f0ab6467a50ec55b2341286600680090381285637a932890871b2c12a88432a4d040619f8101225a473a1d0c4a32981093e25c941f049e540a1b5c4c909060e7c1d091e906d5284e24e93e484ff132413f4a0d893225e228ac0390a29282e15895328e7f1b0c39f47db8aaa1f6a503c03f14b50e9626083a49407163c67442c38586466a500c2d92aa927f62a4953c84b31b4412c49f589164b72184c309176927ae3a09374875f127c1d74207860e081a1f8c4bb07e127a675593c293c313248db49dd89764e1a39cc4750e71275e10593f893a300e4904401b841a006a13fd39f04fd23e626888f8938b12dc96a417f895a05fa4e0c49f284126fe1a9920a9357133485149a3887248824cec4392799265e25193fc932312eca07498d88be3c424c0c4cd21e125d62ea90710b72083c106853701c600944b8c5210b4d259e2ea85ba92c717142e48c34923317a432a938a8fb3423c34347d7873e068c87f47af9a121c8611e823f098e12520dcc45f0371039625780e4819b08ec74382391ce603341f6833f1d3a37f409c8137027635dc6ea8edb0542015c67094411e9a3bbc76091631d99033611e8d2b047e033424a41e19d3a34ac26a8337047a08fc0f0872107da12543d7838b1f86025a3d7cd2b019b025c25780e701991c8610d907911123f3c4438fc91d3a08ec74384b7066e005c00e833f1bfa088c09086670276519c3b08eda83c33a7469586ab047a1af411f83330e42133424a87af081e3ac43eb87911dfe078431847d7895a025a3d7c333099a1ae43558919211a33fc77789670a2e1744ab843338fba0ccc3ec47219a561acc35e93b488b308f4695823f092a12a44c34021891a134426984cd20e228544df80170042071450e83f38332390a1f6c3331df60ccc1f684e71d2d0fb626883390666120474b8fc3276e0e2a19cc097132d0cce3ea86b90d5608ec3d78eef1d3a0d6426384cd0fae0ccc3a283871dea0b5c22c85d6866708ec74383590fae3c0437884cd09a6131c3d78eef047239cc2598481047a0bfc1f68ef506661b2c19c838d27b20b5c6bb8459264d0ce611c8e7304763a1c694813d06fe04dc6bb8dfd0542) (q (ReplayFast.packedGroup 6 0x3b94765861100b2020c9f88eaf060a28748408efc8337017c3078a030b1a474477291830c21017e02f90691ce2066c1d88d750b1a0b0a1d8c0291d7e00ec0418e4100aa0e1444f88091e6a3b942ad81d1011e048c74d8f0109de46b47f0438580523afc79a930d1dca457477e419b80523afc02f90691ce23b640cd92f919ca01440358ecb1aea151429388a3208647620cdc0291d7e017c8348e710da200ec0418e41033635d4161853d0afa3b2c0318e010a4d066e02f90691ce20dac76c8e9b01ff04a40148ebf0aae0d5477c80ff078a3bca07fd1570ec203fa02fc05f0e4902f69948e9a80bf017c6ba8eaf1a4e14f405e8ecb0af201e46728ee505760c14738862300523afc3688d7503b637ec029917e817b14f40148ebf00be35d40178eaf0df6149402c80bd28324be49f882951bf6390496f81cf03364f448c8419b8b1207fc31b8b33161a03e42ec8a7e817b188c757805f1aea0c1429e819b01790c1669382ab1ce23a6c0258e5329060d441e38ff88337017c6ba80590a7a3abc0148ebf0b123b9429388a31156410c404915d260e3bf489f8e70817b35d402c80291d7e00bc9e8918d0121017e11d806b007e4be419b819b2306054c503853d0afa009409181051d9602f46fd805f22ca149a0cdc06b25f21beca2e84c91a4e0b4c7388e411e1210740cd853d0afa3b2c031830486d7188c6fd430580523afc29382bd9c9e228a0cdc03f047601ac37d945d073e009497c8d2705a639c45018ee500523afc91580b7020a0dac0cd8ecb289647420cdc5250a8218dc6188ca3048631820b0cd7505b23a6a03dc7b91df9013683894e6805300a469385f8806f1ed477240319e2a36c40a186ff1db21d8c77c402b8dce040476540298ada3a6c0148eed1dca01ec757804d00523bb474d80371d9601ec75781011dca00c46ba8e250056349436382af02c23a1402b88ef11e22014401818920de3f740fc8257050e0e9c1f4846509de3c020b0c0291dda00c46ba82af0d8e3a6c01b8ecb00f63abc0808e251dca075c2b2802b237e01e415e8e4103f2462c58c8ce500aa3be42b583531db24f4447141018dd21b947428ef900f20af48c5407b8052164477640379c4a3b940188d7500523bb42b28059006e3abc15888a12a7100de0148eed1c4a3b940188d751d3600dc026ce71009a41fc03d4037884a0164373852503ae15940158d250d8e0abc049880510063c0483790b509de095c2958815074e18444788e85057a102c23140319dca3a6c0148eed1c4a0404738819b00623b2c3dd8eaf1e020b5418284ef1146229c45588211052215401b8e4103d646e42348e8507d20a8c8aa4037806e053c03181cd0c2646a41f48463074e0582182c0291dda1b9c0218e9b102a390472a8e050b0204e40e0ced913fa37ea018cee5020239c40148eed1d36010c2b8806d1a4e1eec75782d5016a45840918139027a00c437f8dfb1ba63a147ae8ef88337010c74d80291dda14f42a6855f1d963b640368143176a02d2080c0291dda3b9453282cf00f502368728e8480f71ed477e4031a0e2408a014ce9b03821b5c7128d270052160c018807b1aea352c908407b9c4a070401480311db237ec03d808d242a1c8a046c6d71e6501ee094802b00a60a7416b82cd05823abc7388e85070a0ec40468805033641bc720825722561a64765854b224d00c62c18dfb0b3e4c8c6e98eaf006228046ba838500f60a74166857f1ce101ee2cf8dd30dae3d3ca9a916d0df63be47658e85054a0402014c1c11bf61b5c7128d271dca00a46ba8d4b0086161c16c88db1d963be427f805f0dd601ec2cf8d470286374c74280b5006202fc11980691c8218440a78ddc80f7349c6a586d70b0e4842014cee5038237ec712807d00a600ac0eb8029060a0a7416b82cd1d5e080473883b10afe3b649e88561011e01ec4028ecb20de15bc12b8a7d0d9623040a2457f9bf6014c2cf8dd32aa6201483782550b3a3bca182cdfb0dae0c142cf857f2a6a45b46e98ef91d96153c79143059bf601f476c93d10ac201ec8b68eca80f7014c0478803216a43947908e8522963be2014ce251dca075c01581c11bf6014c03e80291c8201dc03a8ecb1d0a153c379807b060a4f4487543058dae167c2bf95351ba63c8c77c407b8a9e00ac029829d05ae0b348d991271d5e39c44028ed920de167c2ce917d1ba60c1c77940299c4a3b940eb802b038237ec029807d031207e403d829d05ae0b047578e85033600a40468dd30b3e4f4203dc07d1dca0c14738869b1d0a01ec15086f90ade2c647a785611db11a6e6fd805300fa1bec03c8f4f1d9618449e8854f23210c16004807d1dca37ec9d78dd3024a0c1403d86370c221bec53f8f4f02890c169d792a30df23d3c2d441c19c4a0704004806f00ce01cc0388e411aea3b2c74281c900560c147388e9b059a394ca41869b1dca29042a787ef2196438234dc2cd0b061c920e0c1c11dca15b62f88d270ced070669381c11ce21a6c7658e2d1d0a0134712856d1aea00ac0eb854f1d360b3472994831e821fbe02b8d272612023c75781231e4a3c9a34dc56f1a9115b62b68e9a838338940e08e850c47421474d41c19d3615b46ba82a10c463b2c2b790210b6a16c43078ef91db21bb40e081371ba6210c779884b05ae3abc3f788510ac21a6c72046239d36) (ReplayFast.packedGroup 6 0xa475f803b00963bb415186c521922ab409e81391ba637ec4b4914513f9012e02f8e8500f639c4046804b1aea00a475f9157112a42d4041857d0555023e4278ef880f7012c6ba807b1dca163c041c0830e4901ee0478e2520d201ea047c04b1aea020c7368ecb011a017c74280291d7e43944e888a280f73abc041913f00f502367a3808382c2012e0148ebf00963abc041855b0aae3b9476c93231d35020e0258eaf00be3a140148ebf010602340478e25017a39c436c82d1218d02f602b86d105424372047c08d0106012c757805f1d0a41a47388e9b05ae02f4047809f1de502f616b9180811f3a6c15080291d7e1b4431d8057005e349c77e915d144e33dc44a889f038e074417f83071fba20243fa8e411ba628fc12b8153008a048c1d381870712084419b8359069e181414084950bd60fa40aa408d8106012c757805f1d0a015c0148ebf011a3bcc74d808f017a41a435586d51ce23bf4150915d144e33dc44a81d1060e3f747208dd3002209c205ecef9011a3bcc39480291d7e1b2402f8e850dda020c0258eaf00ae00bc11984fd1a4a023c8348e71054202f477e915d144e33dc44a889f03a23f7446b87f5050a0a1c3b78257067a50d443987b2817b012c757808f05ae02f4357871e817b0f54217408f80be3a1404180291d7e023477986c91c4a402444a90b500ae43741508e71275e374c01781d7113e202404781251bf604ac15d8ed8811b020c31d804b1d5e017c7428029011a0a847388e9b20d24f54a94408d8106012c757805f1d0a015c0148ebf011a39c48348e2521ba1b3477e83d32a523a6a046c05f1d0a3be4376808300963abc02b80291d7e00bc69386d11d36437416b8e25011a3b642d08dd31e7637ec2d8834d02763b2c98a8e4103ce02f417f8e4d216102f60378389071e0cdc1ab84e9050a1254429840311525442046c05f1d0a015c0148ebf1d36012c75782d70dda00bc52c8f3d1ba637ec193813703ca4cac1c440839dca012c757805f1d0a020c7388e9b26463b6416b80291d7e1c948ec857910ea2252041cee51d36012c75782d10e4a3c0427790be8097017c742805700523afc01782a50106012c429880711524c240498ee5039e390489582aa8107034473880291d7e14f42a28ecb0df202f2025c05f1d0a0a9402b80291d7e00bc0258895113e202498480931dca073c720912b10e9012e02f8e85054a00a475f802f0096390434e8510809700a475f804b1d960344738912b1dca457477e80830a1e3892041d13f059a3a6a025c0d11ce208e402f8e85054a015c0148ebf005e23448e791551c820cdc1f4808d115620249848083012602447728e25038e048c02581530336440c0dd419b81a239c402f8e85054a015c03e93d104e2162450a8e9a811b017c04640d181a2066c40282c1a086079215dc5b10557439476542719d0a3be44c28f4283cb00a43f9419b80be3a1402b80291d7e03441388e25054a00bc984954d1dca39048958ecb00be3a1472690330c023bf2068c05f1d0a0a9402b80291d7e00bc29e85450ab6155c7658ee51db21be489585b11c8240dc1f58efd206620fc7ee82810b5e261202fc05f05823a6a041c5452a71017e0148ebf00be38940688d75055639c474d90851bf6014c0418eaf1e8e09c2041c1e5055639c40cd80d11aea017c7128083070a4c34720889b1dfa053c4118d5085573a6c15580d11aea42149d78dfb024a374a155c1e5033603446ba80291d7e017c71280390df63a6c8428dfb00a60aec402904320de0e1475782ab232a39c2155c2ab19c50aee7a3808e83cb3a6c02f8e2500523afc0688d751db2155c0f2819b007242146fd8053011e274440241e58c464f420cdc0d11aea017c71281d503923abc0418e4081a300a475f805f1c4a00e469382d300d639c497c83370336374c3118dfb017e079476c81271d36488c77c82bb01a20c1c77991f50a7a15f43ba8eca85771b44407880d11d22264a938f511de614f48fa41e594023a6a0cdc0291d7e349c1698e710da201ac97c86fb28ba13241f4805f1c4a00f40f2819b210a22c41ae813521a636e491580b11d9614f42c781a31dca390403182ba83cb1634990419b9bf600f476c819b03ca3b2c2be872483cb390402d80291d7e349c1698e710da21beca2e83e900d6017c71285250a7e0aec772858f13aa079405b42bb8c22248a0f2c05f1c4a1bec0fd81e50b1e44c477e419b807a00a475f8d2705a639c436886fb28ba01ac02f8e2523aa3b2c29f819b22a507960148ebf0a7e48bc0cdc895216a3a6c8b880ffa4463be202fc6fb0476017c30780ff1aea280c035945d007e474477292f9099218440f28a071e5622cc7ea40ff83363b640148ebf1a4e01f401785570586390402a80ff1ce241a415d913f1d5e01c477e81cf27a21b34798808e81ff0b0c720819b1db201f437d8d27060a3abc74d90851bf603fc14a840708023c04a9291971c0d0c160148ebf0aae073c15589d28587066c76c86fb0476349c0a9808300ea4fc475782bb066e0c1473882c31d9644ac77281db06d600a475f8557005e014c09494410126374c40180451022466401242c39a4e01d415d8e7101063abc37d93f1060a00a475f819b1db2155c017807d0476016452f93d10122393c402419b80be1bec0148ebf033635d439285890aea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1568218512805700dc6ba804b006200a402c85951d3601540158ed91d7e004c77691ff0ec63be4a98804b006200a401b80590b2a3afc6ba802f002602442da93d080b300dc6ba80291d7e012c7769531006e35d4009803100963bb40148ebf00b215cc2d8852f0a663b946fd8053231e42bc71281c703a244f4720405980523afc01b8d7500963bb47658059236a54bc451404780a633c201bce9b002600a475f804b1dda1b1401b8ef3008e3b643b2818d00963bb437486e501fe3a12023c0130062012c77680291d7e162c0a18ce71dc900de7178e71006e3be49118e8500f6012c7768031008e3bf43da8ee50af60aaa023c0291d7e004c36d8c35205900de0148ebf1c5e39c4009804b1dda1b1437289cd00963bb40148ebf1c5e39c400980310ec63b642c585771dca3b2c6748dfb057a45c2009c03100963bb401480131de6011c77c80371aea018c3b18e9b1db2162c12c403780be3a1414e804b1dda349c15882af1d363abc01b8e7080c7004c779805f1d0a00c414e804b1dda00a475f806b00f239c41568e9b1d5e09642bd858b03ea3b2c76c88fb1ba63d442e688951bf642d41a991b527d6018c72040798026023202fc04b1dda0aa41518d75010239c2023c04b1dda3a6c0238e8505520a8c6ba8e2f1ce1011e74d829d00963bb46938079006e488c73882af1ae9004e74d829d006200a475f804b1dda1b140098e8505520a8c1538d751ce23abc12c804103ea15ec2c588e51d963b646fd876513fa17344518dd320860c7c88a851507a23892009c03100523afc0258eed002639c41578d7504b2488c2c58ef90a1a3b62009c03100f20a740148ebf00963bb43628d270026462c77c86e50ebe1ca41e78f2f1aea011c6e9953b112a226444e90b511d6239c8bc82ff0792017a03cc04b1dda3abc2e7874c80270a740258eed00523afc6938013001201c403580791bf635d476582b11d5e0b2405e831f0626374c9de808f2a7502f6164826b04de0f0435186a506960a5417e91c6806f1b7c19092a304da002c00483cd07820a641a586ad05fa471c1494031806235d40148ebf00963bb4a9780368107012c77686e5104900de0188d7500963bb40148ebf114623b474d8037053a0ac415482af0e221c347578e851ce2017c6938ce51e7e0cdc1aa831d079a3be494a874f0e523bca01bce9b109a20140188d7500523afc0258eed0d8a00dc77283ff0f6a1eec7658efd1d5e3c0408084ef00aa42bc86e81c703a2389472083d5237e119474283e9050d015602b80551d0a46fc7204037900a00a475f80311aea00bc7808037038e024c02b805500b23a1472089a71d95017e96b8eca8057012c0158eec806f237c40280291d7e012c77686c5006e1c5c37386e51d96017c77c4037900a00a475f80311aea012c776870b006e3b2c02f8ef90ec63b6434786650c4e390450588bf1d5d017e0148ebf006235d4017804b1dda16d46fd9551116900de45180291d7e00c496b8d7480633a6c0258eed00623a1415f9223006e3b943dd8eaf0fc221242039384806f00c474280371d96017c73882bf00d6467471280bd01063aba05ec0311d0a488c15f803703ea474ca9b85bc80bf0ae4020804b1dda00a475f922302da23fc0a18ef91ba637ec76c87630b9900de74d80311d0a408c307870700d608ec0148ebf00963bb436282bf02da0cd48c28ce51bf60fa408c80351dca00dc7128893113e1fd402f80411ce2428475791db1c82016c491405f80d608ec5258025035e0e7c0ae4037807e460c01281570c6900d60b682bf19ca04641a88337230a0fa438383351bf6408c307806b0476012c7768f1d0c4e3894720814f00b600d475792f703960e7c0cf8025104e010483790a11ce100d60b68dd3017e00a475f803509fa349c1e791491ce2048c11891f28063012c77680311ce2010402f829d054e3abc1678efd017a3b2c03680b703ea00da05ec0291d7e00c4738804b1dda017c74d8e2f1de602f46e9953b112a42d414e8041054e3abc72a8e410dd22054772914923a6050c0e040bd806239c40258eed00be0a9c75782cf1dfa3a6c4ed803680bf00c4738805f011b3bcc040ce2f1d35017e0188e7100963bb437480291d7e1b1402f871711be410ca9d8dd301023b2c1eb8f0d027a3a6a040c0291d7e012c77686e90d8a392c02fc0311ce201040258eed00523afc3b28e9b1db20b2c87c81432a6e3b2c05a805f208654ec6e9831f29ca3fbc135405f80ca228c8da403180963bb437480291d7e0a8c02f8ecb0582237c8ff80311de61d943af8cf48063012c77682a31d36017c765806d01021cd4018808d1dca1eec7578f0109de30b426f849d1fe90236018804b1dda0a8c74d805f1d9601b416080811dfa213413a919d1c4a020c75781f523a654dc6fd805d04e20ca4780408380963bb40148ebf0e7e4282018c04b1dda1ba41518e9b00be3b2c16088df00523afc8ff884d05aa2ed47578ee51c06390431381ed0062199401e906a810300a475f804b1dda1ed467987b71dca389475782d5233901ee01482bd1d7d017e74d80291d7e00ec0258eed05461b1402f82d51d5e01ec45188ab20de215412b842d22a901ee0258eed00ca46d202fc0651d3600a475f804b1dda017c76c8143236a00ec15188a3115641bc42a8081239e0bfc706405f9d36) (ReplayFast.packedGroup 6 0x5c14e85e70002005c11d82392165005e000823d00aa08e400b802d003a039435c86ab0e8a00b400b8055003a039c0008e950472397400b8055005a00740918dc1006e00cc0698254806f000411c8910803b007400085dd05c1007600e8046805b005c02a802d003a1aac35e87e5006e1e4432f92c902ee18342cf869280ab000419c82df094e1eba023c001282900b60008e9c802f000435c86ab13ee005c4f680971f8627943a29376802f000416f8fc312f5000e32690908003011caa180010baa015400181230d721aac11d823900d60dfc1bc874500c63a1c7398edb1dea015c04087650b863bbc16b82d91d6235dc00b8a3f026e20146a28dd4802f08e4739802d0d561ae43a28ef50d963b6c11d8e871a56005c6fe805d00f60fb48098333096216e41d390891dce076c420408194aa0334512407b8ec20cfc512406b808e0154001806b13d901e60738111208101ae4fb80010d721aac0f089e706ea27943a2934a808f000c000806b0e760dfc023897a80d7015400086ab0d721d1419c80638baa039c2d44055800600041c1928712f5000e00086b90d5601e409e800307021d1443d4003800201e409e80550006020202ac06300f201ac0008139053a01ec02a4081800201e409c829d00ab01541c3407b80021cec11f8139053a1acc35586bd00f64e4c39b80970e3e1e447ce8a5480d7000403c813d0272018c14e86b30d561af411f84ef00aa01ac1c380032726000427781430fca47340fa8692800708f411c8487000501ee02a806b008e0e1a035c00109ce01aa03cc23b0472180c141406b8e760e1a031c29d047608e42f38e731dde0a8c743405787b229aa02ac23b047a13446d4404b89be3fcc4e04047841212bc80940358cfa32ca015c5c92a31008694084de801f20bc7044001801e000425189b11f862842000c00f0042295404b8fc3006a003c0108a5500020e2c52a8055012d000604b86b90d561af411c84ad095e28e41d987910e8a00045088d211cde3bc452383030c3e12d40154021803a003c4d8401d841212a4390400f8096007402386b30d5608ec00780170472015c1b8802113da0a243f2871f0ba60a0c349866301610086010809680af008404b801d008e00d411f8a1700ae293ca8e89c904161a442698ffd062a0c94930924080af011c01a8a17003a1ae435986ab0d7a01ac03189c922ea03e402b8325064642da031c23f0416018c348406b80961ae435986ab0d7a1f54269917526650156104805480c70c5419290b68097007402380350042550c0ac85c91db6087c04b89ed06e2285ca8e9505139100867e1801d808e0e2c0258063066e003c11e8017003a01ac39e807900424cb203cc6ab0d7a1e440428efe80d71aac35c87451de9018e02387e50096011c1c5805f8bba265202cc43f093a3fdc85484752051012e19c8047808e129c25484ed0d561ae43a281651de9011e39080470d721aac105804b1a3a00143a2837d136d012e10580470e7a26ec1be9345041626dc35986ab04761af411c8e6100961c7c31887911dd5011e35586b9008e0dcc3a28377098e00d400090131a563474277873d0bae343421b89e4808f086c26380350d721acc35586bd22ea011c07c805799de404a023c047143e172433e951913f23f0c4c340478fc6116201ac035008e250427184e909de253a023c035008e12d425b84b9127e24e44988ffd228e0d6c2078848808f252c04b922d00b100d64a580471282015c02f8063006a1cf449b8fc31255018e25c86911261017e11f823907ba060c49540599276526c7e1893680af08f400e8481002e003c023805700b24cb449d894b126e1cf41c586ab0d721d144a0823f1d5200d4213843d097224fc49394a11261016604b894080af011c4a084af012d015635986ab0d7a08fc2688094808f1acc355823b0d7a08e402384ed00aa015c49a87210e3e1e441d68e611a9d015e4a586b90d560df402b405589da252c35c86ab00aa015e3a289370e7a3474390405589da0df449a804b8476003c00b82390e4219640588cda808f011c2529464808f252c35c86ab008e24d41be8745126e1cf435586bd0f220eb47dc40479276252c35986ab053a1c7c38884431f3d00de25681b8806b3fdc49d40318cf21422015c393218100a624e86790c9a444a009c0291d7e012c77680130a7a150c2aa855d0ab23b2c76c8d751dca00ac74d803521f22492015c04b1dda00a475f80130aba35d42aa8ed90a863b2c0158e7121f23a6a015c02b1d5e004c29e80291d7e012c77685551db2150c76580830ab23b942ae8d75006207b40f98e411c4a428441f8fdd1e1e3a1401a8e9a806300ac75780130a7a00a475f804b1dda155476c85431d96020c2ae8d7500da15647728e9b006a050c74291890166389400690a1107e3f747878e410c4e16c4892402b80963bb40148ebf002615746ba85551db21564772853d03ea26bc74d401380523afc0258eed006e35d4017801300aa2012009c02b1d5e012c0148037006201642ca8ed91d363afc6ba802f00263bb4aa88a0b1bf6390402f80571d0a1c1c1a993f1008e106c77c405f809600c4014803700b216542cd8d7500563abc75f8eed14163904313802f00263b64aa88dfb012654ac0e381d51ba60dbc52d402b809600a401b8ebf1aea00bc776802b11be)) (q (ReplayFast.packedGroup 6 0x299c010922d146508e63f287dc804319e421f8020842341c4000820f041a344408682c08303003c4d6818112ee072e33e83048303049400789ad030217044d985c90b8624b44cf8111047216e20c0c181133204944d2800f135a1a2c46488d510c222447fe80f5023e262426f951f0e8e1e2c21989928303086c07b91471366135409289a5001e26b427f82950b92414c00f86290c5e3b12092c00f0a0613fc09281cb135a19ec183818113320a044bb84c5228e3f8c0c489930c36084445c88bd08f211cc23e8fcf10ee1e6c1fd843712fa003c4d687cb0f12263c80b89b306fa55244c14281839606044cc84c704060c1c00789ad0cf604942818501042206240cc899308ae0ae44408793122a3d2c818898e8423072c183800f135a19ec14041818396003c4d6867b063208444c98307099a12e428184ff06221a1c0c081891192109445b928b0f260c5218cc1cb12ee072c183800f135a134c33d850309fe06043438425119222dc945861b0f2606241f78993062b3d2c21f898e860f072c007867913590b460d181ab01a9072e09292d3039504268208109020600720e5c125039619ec16883058406140428186790ea10b4695881cb0cf60af44e5849d05a10c0e066908c85a319e428185010ea211e484842bf898a0232108c50309fe0afa0e5c00f12920af44ef81cb001e140c27f92b120ba2944507849d097232cca0f8a21110e22dca1586188397003c33f82bd13bd0496092800f12de19e4007896f0cf6084416881cb12ad0846007896f0cf6140c27f861b050222ec10188cd12ae1a141a489290b9225ca102c10925bd072e281850104061d42092c211032604944bb81951326132ca2741818a0614043438181119211cc4404125842206540c982050cf6049418184fd0a06140433c849d0ea206046878d17039617fc67c43038312272c68a8a3c85fb19e44ad9030855b0ab433b41818a0614043ec84790ea1049625484e103024a1c0af8189032612a40ca867b024a48c449989c7245a43cc81d89c301b6007440b850309fe232446688b7105e4a2c0f987931372115496c4125824a01cc27e84ff1d6617fc762421184220812156c5ed00f509fe4489224842313fc281867b0c3622ec4668816840b003c4d6922d146e08144ef82ad0cfe084452888bd207648cc41e8831008a057c0b79287129207cca8a940113e6290c51083770eba09fa102c00f09a608142578a0f245a28dc09b8a51087a451c0c4850309fe29b439e84df0742221c333945085c300dc10942df89960812165c10905950b5603691fc85a7057c96142d18312451a155c27707f9003e00785dd05a229240658a4d055625943228999245a28ac52b870f14523f0c50242ab801e0b444cc80cb149a1774524905d1fde197c5028a2b0d26170452b8643055627047e788ac85a31f8c34b8695297613f427f8eb31a26434215cc50309fe0ae2166d23304121f8c8d38694855713f427f82aa857703d49994295925a266423f89768503140c27f8294801f003c31d92b4801f4ad4007828105760b34225843f245a197c4b042bb845e0aea007c5dd059e003c0b642c984a21c72007c5dd059e082c164800f0e1e13f427f92b50ba60d243ab815505a2171c7d388c71f650b4649691a729290b3e7fe85b528f50a06164800f0e1e25dc7e182808577194c15d42cd893a12e47e182c9001e1c3c27e84ff059a1e2416787c30f264bcc44688af0ff6159c2e382d10e7a1d9c3a387e109024edc270818312790b4691689fe859f3f0c2ee890f1122245c98e899513f50b3624e870f0f8a4dcc4874281937a48b44e189c1087e483a007c5d313660b24349863b245a47b432f8a3b14d225cc21f828113c6451c7fe818900de0b2c4a6800f29b90b2e081803725850b262ee899f1f86282495a8a610cbe48b45178ff1009506b683885e9041e083416181ad0a6e4932161c047003a148430342c18a42007215fc19926b213e430d404d84164c4408f9333030e1d6c02642bda956134c04642bb934a0ab44a842b98372436a157c04300da02ca156c67f042213e4a7542ab8e1e159a151c4af1f820a6600884e0852f0e6422992a8852b06e445c861a851308f43e642858406140c2808673107a0882140c67f29d6191c41b88bb042109c60c18fd284b3112ca66423f92061f0211ec73526b508ee3d2908a847314bc4d2423381ea087e3ae93328423140c27f81930c3507ce043844103c5079e25290de83cb4e240c184ad208a0c641ee41e18c9a53820e0c4bb252506e6280850310fd06d603d85bb0b7208a43ab94e6834b28046b6419f893a2074a24419b80ca150415e914c802f00ec00b418d8412266c33b41878ba616e20bfd177194905b62e985b682cb1cb42df4161826a14a2000c00112e90046000801082bb0004a4641578002543a0aac00118b1053e0008d30826f000493340d580020352071c00101c504960008fba823300046be410180024eca07fc00102fd039600090c281a700049b640d1800206d2066c001034902f600089aa812f0004462409180021d52047c001052d02360009318810b00044eb408380022602040c001236101ee000910280d7000493740578002486a02ac0012625011e0009056806f000482c402d80022292012c0010d7d00760008024802f455c3688e508003) (q (ReplayFast.packedGroup 6 0x12dc0278ca9087a135c445882f19a6134c1b58c65267a05bc11e436b893a12dc26b88892a061cf41759349049719b41d7423da67a092c1c2815f011e1f3c6664131860e0c94098823d169a2d6c105836b0cf212dc01895030e6a0eb459343a1896a31ea11ec3a1000e0c941d885c10b921714667823d045a324211ec4b7047a00c21d8c1e107410eb6078949d26790e861838007199217241d0957718b90e867e18130871f12ec3d9438581e24d9a098cafb064a08b41838325000e3ff407a8bb9178e2e742e49079096e00c44468735103604c4097808901924d945df436b845a2cca1a8c4b7283d0c1e1928307068b04dc5e24307860e08b41924307864a0c1c09b8afa860f04dc00383070cf22f1c1ac85c913690c1e00384c504162f1c32685c92a16232c46788cd1f9e1fec3fc9549171e0c1c3c9836b06de1dfc1a2835116fd0d16252845b04b60df49e38d7b068a0944a2b436f8f7a1d7c85c436b894a54043b5900f0e6a1c3c5bf8bbf08b6096c1be90e70ba2493c1ee86011f0d0c1e183937886bb19342228a2c868b4e647eb433390c20d12192c00706660c94663835d24b2323a1aecb59009e32a421e849d181e12e426b888711123f247e7940b28190d562189390864b0ccc92c8324869f17240f0432586ba001c1aa836b093a00d4192834e86d719e419c8c8286bb19e40038c03161a2fa483c84b7111e1424442873518221dec325938318110d5e641951d19910d565a68b3306a7127401a434f977200d45ce4335988632cc62e4333800e0ccc5ac804f1952128419a84c319a611143c4834f094e0bcc5e2820906aa125448d839110de0ef40af9232869f013c654878919a6319439e9291186e0ddca444335866a0cfe6328fc317890cd66478007009e32a41758cd329522f12199c007069e0d5c1ae8fc30cfa001c19a80070cf219f41998377067e17240158689182e46b446687930ff20d46226957a867f0ddc003835d0cf2082433e8352866719e41ae82090cfa130c4b6833f06a200ac1998c5486a3082465e80ff06a10d7633e835d06e619e45e385c90d12232c7e7903117522bec7e2833f17610d7633e835b971e00ac5e34359a0622ea21abc357000d0d3e0038357069e0d646488fc306950d667e18007202220e443384bf01f2547463382eb068e40ec3a380c928361e521a7cb9d0cf2547407c84bf069d0d5e60885c916da2c3433c950b11963f3c916903117e90c9633c881911963f3c916832486ab1e2425089c10f92319439a80f120690d4e19f8350866719f42e4802b0952113c19982f313c203d47a4873526c50d4633c84a9029a32f434388cb1f9e40c4655844f1af60e640f242f185160bc407a8d0a869f053497d434b8cfa54740158c42867f0644a848f050b92053219ed0110b9220ca19cc0f9097e193497d4335964e00ac5ad4333989a0ca633c923910310c968188c70862b4abc14980752461045635d94e9074903fe260845512d9001e54a800715460c5456c80ff022a2a52191c5c31dc1045608a831515b2199c5738323158212dca818fc315710c8e18a9258863b3d9c2e88664860f082c518815d0e86147c2d285b301ed04560038aa3060e2b9454a813715b203fe269822f228e3ff47558a7f05462ae4573831d022a03fc566843d00950c760038aa3026e2b648a38ffd05462ae45738ac120f222247e7922d13822b3218cc44b03f50c1e33c8a95000e2a8c18a8ad9093a2b9c1168ac1096e0c1ca8180310b82475c55c4315800e2a8c09b8a94860f12dc84941518e6a4d92003c0071f862a52003cab9000e2b6425c8a9515ce526c9168acc800f2b9c54a8ab90e7a0544572867d000d054681d87e32532168477a4007800e2b045738ab90e7a128c54a84a90412086c33c954919be247c2e085c3110a2b7c34391ad0eba146c2dd87311bca420c04084570fad001e5738ab9128e016c572867d000d016e3f19542800f003c17584bf0946080caa48915123a3f2443c885f044608844cb890100b603ec0a88033000e033a182c7e324390c0e3f1904a85834a7472e42b98e6a03c485b41e18896078214ac4cd0f4a08e20dcc4cd0f3e1f820d6c51f0a420574156808f28f24de2092c6570359011e29785d10b6d003e0078047135a04940dc8a670c8e25bc95892d3129208563f281588373003c0238c2b1359059e10485d1214a19dc28d85ef00f5011e33c81671366011c2e48215024a18ec324863f133e269429785e9249a196c0c481af12ee3c144c9404782ce24b40dc8999042a059c092863b0c9218fc14a899f134a043408380ab0bb214bc2f48047286e166489082010a3a1bdcac1429582ce0494324863f133e26942ec94768373059c496834912ee19f41018295134a06e425c867d02ce26cc41a88cb04461a2407a85c3214a267a14ac63f02490a162f490a528de004484d421582ce0494326895081db036c076801c82cf04940b3864d0c7e30ac4b541fb8e7a0e820b3c12520ba4ac40b38a0518564b4c52689430cf600ac52b4167842a125c0bb86790c76140c2808167040619f425c82851102062444391f103f5059e6158166850352ac0464167842a120496494ab01b618fc18189d882134b0c07394ab02ce04220e5c427033d0606064903a824b0604092800f1856299c1408a4d039604dc4ec4281801e) (ReplayFast.packedGroup 6 0x258c08c841520e1108e7518ed11ad60ac433c840b039e0224a388bcc88231c941fd93431d56423497280b9052627c44b18f5b1d463b4476786290f62004a029c0c107f603dc0298093824a02e2029c4ef0e4a36d418f911912c63b441938ed30d86399417f8d6b29e242c442388071be2014c33c8411038e024c30a818f0e1e3082208c7251b6a0c7c88c867912c639946b583271da63b4475184111566102c3af81d5039e022476a8e1d1c7a376c3e887570c024fc49d240b38bd24c0c059841f80d201b492642e5a0622e52080c2e505ba1b6490940c187f60df46c1404981ee36440608101009250da1d1d37d07460a9ca3a43a39cd20a7c73f41d98ba20e849ad4025874600920e1c1c31ab635940ec8d6c88373b741538e7c882336d418f911912c619e42058ea31d9e076c6b54335a0924abc92d85be80df43d4037833488172c540c78b00880701a472b44018aca15646d143e387c63bba1ffcc872022301a1fec17d27e50fb63e883ec86af1e3c1ab43fb8d021f9413e43ef8d0249621f6c9eb02ad0fae3d2841e87c7150c76642858caa17a4142938a87b30f641f185432b090f8e763855d1ad10f667598eb90aa2359a1e7d09d09a64fa21e4c20d285d0f1e2db86dd02b90d2e1a580dd00390f06179890887630ec499e43b38866067a1d8c20901e225121d6c8b10732108a1d0c7430e8200921a5c34b00390d7e13383e486b74b6c3ed959b1f4d0d6623483e286af147c302434ba1de031a1a2c499291d0cfe92d92bd003d0cd629b8636861b1fd41e740859e8a0212177c53129f10bb642e8499096e0bac1af943482b7056c94442658112363a093c2f304c903ae208877d0e0900d635391ee804f129c1be9018801f003c117803509aa009a01ad259006a08540034035804e001c24e80eb078213744448fcf024e00d2075c027001e03ac7f182ed057a0bba176c4b7074103ae013800f011a1f94176408d89a6023425780ea806b0c34648803518210c36aa4834b17b90bbe24e84dd11123f3c5e39549171d0bb65ce9135213a12dc1768030835b19dc2f68a3109a606b20dad10d1201058e076903a804f009c0b1800f036a4ac45e242818b8e4e9a0dac281036a001c116835b0cfa2db2140c00f000e0a0411682ef061a17245e3430d8cf22db4828835885df0dccab3428186e60bcc253800f200240ac132c75d11f2409a0b1d259004d017e1448bbe804f003c1408027000e017c0278c8f19a632a43c4833f05d64d545e2412b8e22110c3e2405f800e4ac402f41279f86017e02f8bc6804f009c1a24119aaea049c4f84027801e082c013816314624c92013c1371ffa03d47f1833b228e001c73a802702322e745d8827716fd046609b84c5011a3ff423080a505ca0b7412893ad04ca4c2c6c840279cea131404680270342071c25380ef203213c46e0954b03de358c6c88e910256174482687250231058e09b84c5001e02347f1800709de13b40b18389173a2f1c5d88b8f05d600ac25d84a32a9219bc48a887907220e4c4c68ba882c704dc7fe80f51fc60df45ce8bb102c62dfa140c00f000e331c1ab8c0309a60a045dc42ed8e6a0b7e37e820b09a61d4c51880e50f4e147c0d393e90b4906d6958800e831f19f43ff9010824f1b641294119a9b6478a02fcb9d2a3a2db2007c00f02620c1c08c805f15f504665999079111212dc08c8b2705d62bec9168b5b167a1cf412541199f862bea007c3070262003c08c8127031e017c5b68bc70972540c2e9875d0cce16ec07a938c831f174c3ae8b8f0412265433b851b0649062e2858568823304c4183800f03161d7442489eb0f4604643a185d302da4ccc349811d2969062e3ae84d109aa21244f59395031611a4232837125de342497a418b88963434315816c824f08b4007c1b5060e001c24e84d502620e2c1d683c105be32446218be911ea540c39e824f110e222444686671a12063c0c58fc910ba3f3c3fd822305da42ec07a93330e8e061c3b487670dfe1d4c2e381271462009464491eb061a1e0438587b50a321974177800f1ee90b7e2e98007066a0b7c5b68b8f0e7a0f1a19ac00720f2221c4308fc90ba60f046338c1105d603e4a0683470cce1d1c2848f2927950b7e83c88891f9e0f0424e84d507662f741d882df06690ece83c888910ba0bac39e890104960f1c1e443b197ba318422580f90112171c3fe43ad82620eb40c68b9c875b06d41838131031a2e3c5e3873d171e271406483b0831b134c105818d07663aac076821285bf199c14441b5836a3f0c5ce41b5836a04c418380070ba641e4446881b05be2f1c5b68693078e1cd485b865d019204cc5df41b58262082c2e983b10cee03bc06e85ed055a06d41d6801c801f003c35843d7801e1e0a1e9c00f0fcd0f3e00786a0879b003c46b43c981924e245fa43c7893a03e496743c1897212dc5f4430787820c1a1e2d07501ee16cc94c43c180b604c2183c307177104ce04481328763082c33b85ed0ba641ac84d852103690c1e1d883068767469c95a43b1859a04c21d7c52120d50c1e098805f060d0eb62998186864b16ec2f68080860f332400383070b8e177466043078ba60b7c1c58e8e85bf0824078933d0bf241aa11ec4ad05bd04c6192822d02622f14098830716b2001c647823d0649092e7e79467049642ea11eccc7093a)))) (q (q (ReplayFast.packedGroup 6 0x2eea03cc5a921f6169a025c04b02b601e45d5415b82b605cc1bf823682e7056c0b98379046d05ce0258c73195a2fdc6278bab01ce12e4a8190790baa018c2d38667110e43ec9f3415b80962eac104815a821f1754936851b0289042639a91fa8097092c02580e90a5d012e125804b087610f40848379021e20ec0b94109887a0ea40848b3516ba0eac59443a997222f2421e83a9075712dc83c84cf11110ea6a488fe31669012e12580791792012c5c8424b8abe0dfc1bc824a840f0bac39e83ab0752081c950424b8ada15cc2b8824a8ae708245ef92d3165241c45068c648ae34f74a4d424b89324f7426e888918d2324c17580630e6a092a2b6d3dd0ae22f222afc56d0abe1f9407485d50dba020a2b8d49b1721157e0b9855e8adb14941c3455f8fca118c758415b97564b4c838815b167d030616580c087574a5c1d5936106150ac6200856c8553003400481c4854f04e47fe42a585520a9415382b11b090a967b082a51b6510062af840109d1157e2a9855f0ac2369a154cf9b1b3e0aa47af456f9c3e38540e88d5a8adb36946d6456b80ee06f2299cbdf0a662fda0adc49d02b511ae0e3846a8ad307dc2b3c0a908690e7e1cf816b1c8915961e480e28a6b1c4422185348a2302ac28843a5889e0e64a68871f261e1bdc1d24519815a146229acf6923f23c5a299c243179d14c669f86651c7d056e5fb8fcb195104461058111044e175433b815b0b7114be2ea81ad0b4d14ae083810d003a038c4b8452990d2442a292c1130a4908de21f823680ff112c03f45279016033a292c75d12cd13fe24d84fe836f06440db451d848630a228dc10d003914662ec81488a2b0bdca1d45138e7221e2288c6610401143e04c801c8a1b0e6434f42b7899a41ec7a582b70fc114260c481fe8a0705a40bc801c85eb0bd493642378892308a11ac235046e21e2280c4a115e513fe9418cd70231026e086809a89fb18ecac944fb8ca6003a27cc06b0fc113a67d68fb50ab636ba271c70f1631135e2cd86f90b250fce0df83f288cb082425783c0868b0e4c25a834508ca221a241c0d10cd2542213fc79b1459081633c80d4820719e426540df88aa0bc206ac64d04fd034625e879b09f5015e10290c50206015c17080370906037c06a80d11c89132e33d955684ff1a1c13f88d480071274001448b8fca50e21c7c195071d121e2538229089e1c6223ec4a70452113c8b4447b810e4e82178c4c706ee0bc47aa44798bb21992189c28b06d9094618987f0824f094422d8126875b06fc71b422984b612ac92882f5099a0e6410591e504d2099c03580d126f20eb41144473889a11ca23ac845119511ce46687f9119e1fec388900f251a4a7a20ac2f90829119643889a2800719ec25b800287731264121905f08f60ee222cc6bb074a01d40de442f897e4fda213c6792a050d5625c83548847193419f441baae6206220ac4c921bd104647a8b86881700f405b43ed889e094219fc5c9066b4afcaa4431f8c921934585409b813605220d2c4c70f4a1e2c0d2844f1e960ade3ab93f0855f0e0c7e3412786e6049a0d6c20b0359079624781e483cf13040f3429f8da6409214dc049001d09f62b882ae84a30dcc80241b7884e54820d9c439112d065e25b84b917d9058646a889120f1046624d89168183459c801848b036606dc06a80c705c102c614e811880930fec128804880cf412414d863280930494024827c80a71304aca40498182012467283fb067e1e2c3d2870127e218e2024cd830bd20fec26380c109de012402981190c76107c058404980920fec53990711a1a111421c8aa9034a2aaa029c4c709de046405c852f00a605842c783a3032e019c2dc4053817214bc75280531cfa16e414f93ff0082399a058d30301610a6e824829a851b129c95c4049809209f212ecd7705523a1a012c2f3118609741468025010101261fd804904a30dcc253936f235a1d74093879d0f42409c73c82b707424e3a0d2c7a5074905862c5858913e1014e7528e7d08360a940d2404980a6174402440b58b32164c36b90c6812739eca5e8ea280930fec05a804900ce03040298093268643d49b340e58fa2004a049c06702c24d9a024c0c1016a037404983fb00a60394a6d86551b2250dc024806f0dae244a072ce8f0b923f0c5c1409387f6139c02980c10caa024a05ad47700a5024e2978599286e09448b94053816a03942d985b10b820fec060831f00a61e2c00f8725066a1e743d083ed29b60e8433c94fd0126102c19783d904d21b8a072c3fb018202d418f80c1016a0374392805301ca536c4b140e580a63a3a06ec8b1279d02d61fd84a70182014c06e80b5017203942df87d120724ae2072cd4d0a6a3c342d78d09065e27ac3a180e5003d02d69d1803d215602d206ec05301820fec07b8d9d1976024e06485c107f6129c39280ef01ba167c1e4801d0a6e0f6404994db066a01d42608639081a13c2049cc1d0f2a2f32029c0c107f6024c029831fa8b64d0c05c405387f6014c04985b313d603d42e080c10e4a13bc00f878b1e72055c4f88743024a0c7a205cc1d031e2f3218fcf5b103e0324a3f40938182024c09283fb01ee014c2e080c10e4a13bc17f90711a1a336468d82b11a7a19e418f859f0816340c688808919ed014e09280c100a60fec27784e70822516c07a87250846) (ReplayFast.packedGroup 6 0x4ee06a8b2d005a2f8c0148c6c826319e43fb8c872a9230fa088c11118ed035601680d5026248b45784131826204ec32692870cf2542411f83811f8a4a1c5cb413ba50e2d8a098c13115e20684098813b0092059c14d819303821304a2c8819119a20bc545847b16e90706102819302ce1a040df8c7f157e38fc2e486650ba238f20d0c13116c504ee0d0867d0382193409d8a8a82634d5c0d0867d0262070653b8b3700562c7a098c1a10d0219340c18c2b026208140e0957f0efe19e433e868727ee232c2369256840b064c3268482838330f420d8c7e83432c1454e8bed08462f4a06ac02d01aa1a043f281a103824d5c57880291a56081433d907117d107060d0935717310686ac68227034212e40e0823f970a106c5d0422797ca2cbc643841b187d070659b8427163d06865828bed17a619e418c418591ea2e12088c8f51879040e33c93c881ab0ea4024868101aa0e3414e825b0fca092c739853d002e145c76040d58d025052016c349005a03540818111172a0354016810302224ac4636411182224d0c0078fe30342009c7f7867b15162e845ba8b970b9218fc3cd86790e2210dc0c241a19fde19ec5458ba1047e2e12088cfef1731040e0888102830b1a1493a87c2820700b40818abd18ea19e42e48b2d0c9a542c19f88cb18763f3c7e182e48207040c0168185026e2bc20c2c68129fa04c433d8641026e061433c84cb119222dc10581a108fa2e5a0d0c5770bca19da0c2c681026206145628ab50cf255cca7941858d0204c4320813b97420cfc5c24103805a0354636922d1731029635793ee805b0d24016408da76e4b0c073848100ae0b2c0b7822728da0512016c0a5020600b406a808d05362e940138fe31ffa03d40c240a5820600b406a813b1592131455b82eb04162b447f18ffd228e0cec56380f5034212ecaa48915123a218442f82bf068e0d044cb874704ee09049bc9073155252cc23080a5018a471416e413b820600b406a813b174a4d0c0e0800e847f18fc2e4955c830b2eb45d18b770c7e061209dc2bd020700b409d8fc3151a04ec0168fc315e604ec0168fc3047e19e4269829b0206233c3fd88cb1f9e2324438864100921a045d685c908e62ddc1be82610e6a1f343e3876d08da11bc3db89a304a20c72130d3d3270619941328ba684a311545d1423f805a03543408ca10b92122a09dc02d04161a0411f8a79156e19e45689549123e2214838813a847f08fc016820b0d0241c40e08130847f00b406a823f026e2b2211fc0d5005a08fc09b8b38847f04dc01680d51892108c65041c18cf6056e5c3802b1759034e50d8ddf1b0d00b62699167005903167fe84d326fe03147df9378805b00b426992e104c2056c7f19459228e3fbc007818901a618fc54c8a8f05562a1a069c4d3001e3ff407a90171fc60cec22e8fef28b212ac10582bf01a6500c128877f27321e3c129815d26f21e4c31f82670cf607042e4823f0e2235e401e93470cf21cd47e8423f8cf22de434284bb1192232c46688611f9e1fe43e5836f08e107061848b83086e070411f42ad8e6a42e20adc261005a4b84340817d02b612aca0984d304721f949ca909d1ffa057403d839d0f1a0d7a0adc4ab08a6056a0e0c79b0381098601684d3055a11747f190171ffa0cec1c482bf01a6098405293d705c617dc10042ad805a134c3409413055a0e6497184530d5250f403d91330fca1bbc041878f27ad0ab69708681055906163888184855b134c11c87e50d6a4e5484e874505bd00b61a4802c85571c441554111841641c4088402d8ae200b42ba42ab8f3610dc15594630f8506163cd8437038249ea016cffd022e451c1568487030a00b2156c049055911f6243847d0af317ec33b4577832a1e6c30e45758ae23ff48a381170aea53f41564575894a113c7e2802d071209840c28718855b3ff48a3820b14320ab2131c263296d0c7618e8f648ae72e2419f83088ae30ea4024820b0d021f9484e824b0eae28c40ec456d8b865462193c63f298d07064388861086e27744c881c0850b552453a42299532552454441e1a6b60c9c84d41a98ba20a1206ac34901a9059e326863f1665028e051814a82b708a438c411189a613cc08840d5835215b406a815b165903562b681a9157a19e406a81e10cf617145ca800f02ce31ba2b6c1a90ada48b45454265a88609922b6c1a9245a135434087e517421724a1c455f85362ada297c63f102d13f633c909109362a22267c63f001d101601e91068777127433c84b709ba223c44294f30757049400742e1a0e2003a11bc4b70cf219ec11b41a9896e127426e888f110a0b8433c81a929e6003a0d4c1a909aa1a0432b924d1ffa16d49204237893a08da144cfcf05110b8626a8681075601247fe87e51d3a427412585b305c10eae26a83a98d020f0a170d35b2926426a125c68116a6199477342378c7e42420adc2bd172904ee265813082130eec1de824102be0b9c27e820080971e243e08903120a22dc7e78fa4800b012c202800480970014943838317020014943804b07023e8a025c671000b056c084804b02b60dfc6178237027604e400280e923f619dc2d383170bda1484087423782b60424025815b06fe30bc00285d50b7216ec37f91fb14620e820b9c4a10e5d056e02585d502b601e44b3810d020e0b845dd415b81ce)) (q (ReplayFast.packedGroup 6 0x140c0fb83e10e324e6c71586610f1a4ab404883d916fa27c48338848846f1a043f2938083db083c20a4157a23227c403a81c522d60034783412783da451a00bc017074e000c34081271ff60fb4a044127874e000c3409259002e0e9c0938002829b41c412841338cf61494007410589ae166c38f86d326b5036617c810501b2031a00bc017074e149400140958eb21e8400f4017802e0e9c8258002802f0e9c00184d10d02053431d84cf0bd204cc1ab87e52a8e09bc129823709de005c05c94d8802f12942f48357026613441d3853d047e37cc28b878d0122007c3d08157012a4cd46868d1b1a22340c20f932f002d08de1d380030d02053426782370fc9053634087e504c605341d38003094a551c13284ef073609ec3ae91ad137e55f4283808128f109ee26886810eba46b44df86b5272a094c3a293830cca02e4a2a827b156635b2132ce911f8a098c1d380030d0219948d685d126b61ad49ca874484c70e9c001922d0d021f94aa3826309de099468c907084cb1a0432a80b90e4a41c48d68d0d19b218f499d8cfd039e2bb2131c3a7000608deaa38237200909866f983d527e508de26890710eba46b424988d906cd07965e89549179507561b483650dea27d20cace2703aa35da0c1c363285a4ea20a6c3a7045a000a099c5e920c5045633c87110c7e19ec3cd84370f86240c482890d10c221c47e7888513ba492c342876108de1f32001c05f0cf2268406a805f000604540ca802d026608dc25f844f094a19ec110936b031203d4abe86bb073217549e285b900d6098c6724133829a23247e4813315d650045374133829a113c25282091af6060c0f2871904b60984099414d8cf6183c40b814d2475098646488cb1f923f3ca008285150505360a685c91bc906560ca81150006017c0169287046e2bd4068d35903323f24464923b29e619a434180d0846f4a1c5754195822a017c06a802d046e06547e488c92b2d08de9168aea832b4d648088a7a826719ec5888a7100564d5c5814053894a014a08ac05f00060354016824b0c1e19e4265819507321294465844f1f9e233c40d813326ae2dc411b81152afe4e6c3c68096846f4d5c3d1879f074247ec2638a8528b217242398b5e8267040c1cc867904124e24ac690f71af603243bf80c329da2f8454d813327062f6a0cac60f037e08dc9ab860f037e06545b34237846e06545eb42378cf2132c4658fcf2a922ffc0cac195045310e4059ce431c7213bc71b400380be035401680b3000608dc9168af68007000c114424b8cf210ba001c679000508a67e18679085e2da2059c05f01aa00b491680b315ee2bfc25b86792a062bba059c679085e132c46588d51f9e224483c8c072a922f6202fc0d5005a017c059824b05360e0489782290cf20a6c1c084bf04a22bec2ea864d25f60c44a8480f503122ec42dd86bb0fa21fa2125c02d01aa017c059824b04510946943800e849719f40079287178e2e3c0b3856d01924d9c5df4229801e4a1c5b641b58292051c04c80e2816704940da81c101aa00b4024922d0cf241c40d48229009218eca6f80b301f2063c66c8cef2762350a114c6790cfa4d7c34388cb1f9e08a211fd3f3079637ca0dac1250369089e47b9548842302842874205802207fa0fecb71067e2a12081c10316e106d606a802d036a07062ea821100020f24285810d01c6169a0dac04918562d845b88a8502ce0cfc0649367063d059e17581b52a91040eaa48b6080bf03540b3922d03820fec5dc84bf0206127426e88891f9e192433c85d500bd0706016922d07f62db20c2c5d5256d059e0078049075103560888b9501aa4b4c088818518da059c5ca418582222af40168be30cfa12e433c849d125e31d20b3d2b101a904ee1688568826319e4aa485c32479044606a8111005a04c433e8167027611740be8511256206120d0c5671fc9061633c8b8529aa1a1c4658fcf2a922e820b3c02d01aa0444098816725621174252817d053619e4a7988c91f924d6446687f911963f3c31f8ba1172e491438c877f04b642e45ba87350e2206120b3c02d01aa0444098867d25622e145d0802b151504ee1c0912e82634ac45b1411181aa3fbc5d0802d01aa3fbc08881a10cfa19e4098863b0c7e192409d84ab173212e450982210446062407a817d139e059c229871903fa099c04c834a82cf2e742f4817d07fa182463c877f076504ee33c813b0972540c62183fd188104ee0b383fd190104c633c93c9173104460d0868102222e84098863f05360f0a098c67d0cf21a1c4648fc9026212ac14d813b248a1dfc4ae8b9882770a6c9ac8b96826319f409d813082230684088863f0c92003c14d81c107fa32320e0c38b0d021f949c4911f258a1dfc2d18f950e7a30fc25c86b6822319e408893c9190d044633e86790d0e232c7e78175095a0444229926b0efe501c7e18130822319f433c868711963f3caa48fc30cfa04c40888ab483433fbc5b1418587320adc3c987bd0efe0f7c28a826900d5059e31f8c82822325fc3bd843311aa2244088413b897219f427e89590309035606a8b2d005a2f8c63a816718e219e440c841b27ee232c4668c3b08da3f3c41787cd0e6a47ec06a8b2d0276129c0168be3040a31ac0c9864d157a11eca088c1a82cf035463a8b2d027600b45f1860f083630ec14d83811b05) (q (ReplayFast.packedGroup 6 0x1d429d905b0c5a44e403341ef8c76195c343868b0cf6170c604416b8002053c0548461012205ac100817b07b609cc36c872682d7023c048865702d62fcc17e8c0882d718ec0b5414f8002023c0488725029e07bc324816a83df2fcc0f78bcc82d7170c19a414f81224a54135826d001a00240a7410782f605ac03a801d020e14620dac52b036908163d58ef283df1c44121902f1ea5072e0e592a683db1c941d1415b82b62a320f2c0ab040a56020e5c485039504262168393021104c65c1813116f9072e0899226834f11d434441a3899a08e2076c43b0771000600081a301da065e615800e81db03b40cb809105fa3122076c001041241c40d3819703460004048800f0cf603b4a7f817703964dec82a9382839700ac66240ed95ba0264a8c856d02ee17040768ad6834f232c7e788c91f92065c0478681034e4964aa483fe834f068c4658fcf032e552456e4197832e069c0e584b90cfa257c048849d18a219e449741cb834e00040bb81970346023c0488bd5087e072c5f085c90ef653dc324800f27e62f6a0e5c09103ca2f520d3c1970346023c0488a9b12be2ada0cbc001041241c40cb867d0346003c110852e832f068c000820905c20244047800103461a043f2904b039619ec0d3802b032e42520e5ca9f0cf210fc0fd8aa6834f17042e485c5181a05dc04c80eda7064dec9b3946901da1d4c9cb41a3a5a600020ccc0c70a1e0512093c5d50a55031617e800e800303140478b690cfa2e2c000812683171c4c11340d383460e7a000c0010143175405040c5818a19f400080f50972088c7e488870122219420840c5811e02440694001811e03145b4867d17160004093ca9100562ef208bd36f001d040633d83aa818b00040488101018a12e408b8b93170e172424c84dd111e221491d83aa822f19f424d88f51966223c442818b0d161dec2e08ba10eba16ea062c101011e02445b28b7103ca03143bd4101811e000433c8a85151212e4a818a9881a719e45b2878905fa072c0694001820200042ea81c10b76049c1934101820200045c58bbd0baa16ec08b81278156145c33093832396006208bc67d02622eda080c08f16d2000600081010382049a080c101022e0002099c20f0ced045e09981c1022d04ce47a956b1111049e31f8bc6822f18fc5c74101818a0002069cb6d22722d9a062c08f0c7e04945b64001800219e433e868711aa224406280d28003023c5b885250cf2023c080808f03ca0004343867b16d904060488bd509b60352069c091082103360998be8818b1264889408f89a6082c048808f1fc608b40d6867714620afc062836102f64c9424a84eb019a18341009055007a16aa066c08f041628c41a4822d264a134c0488fe30cee0d84062849509d613b415f817b067600b47fe8117035a4d0c007867b228e0af431d81270cc20b3c06993790b6e03342e088bb119a19e434240d3812216cc0ae81010b4a1b4c06981a712c6066455541a786b62df2047c2bd041641c4269834904160244340822d035a19dc518802d0bda12c40f682390fca07bc84e85c10eae0b7c2d387a70186069c880808e83df134c11c838b0fca42747c487571f7a0f3a0f6c20b0cee08b426981ef0be617d43f2838b1ede38c41da8f96819b1e4c0c481a7019a18749ca85210bca4414305408f811e05ec29092c70b4d079621f90e8833318fc216827e82af05f42884015802a1d7404092cc822314ac2dd40a18a56026610690d8812302841d3809100be00b404c867929e6232c081cfcf020502661d3809100be18fc04c40a19fde005a04cc679002e3fbc1d3809100be19ec34388d51122232c7e78111013202841a895491779028683c8b8a81330e9c048805f0c7e19e41d3801708ba12940488111097e05f4188818902ae07942b480a1013212242478491267e55042784157874e024402f867b0d0e232c7e7811126be005c25292b102ae49143bf94ed1511055e25f831126be0664547409182ae14940f6822d0122003c33d801703fa0fbc958823796e200ac54241fd96c24ac45ec4091812207f41f741ed83da005c94283ee844312e491a41ed802e07b495883ee83db005c0f681252b2e003a0f6c8c91f92005c048845f0cfa08fc11b88c91f92232c00b809108be19f40be8251097a4d640f6822084a33f3caa48308846f23247e480170122117c33e8237047f0fbc25282f0846f02441f788c91f9207f40079359171107f61bb8d8283cb08040fb863b299502460488017031704942674091a45a062c0ab8091045a2a14548801702fa129422e8435073219e433e868711963f3c4648fc9151253b4aa4877f27c2195c007935915a9062e9168157012208b40c581e50cfa005c0be84a508ba10d41cc86790d0e23244658fc91f9e07f4a76877f27c2195c00793590ae507f633e86790d0e23247e4801702fa129422e843507322e2425e9359062207b600781892901079611681fd045a2d820c5c01702fa01f433c81e50cfa1a1c46588cf1f9e22bc5c584a329da1f345bd877f0e6a4dec98f8bb70b561c542e2818a83cb2f6419f8c0682af13541f74091802e024422e83ee8123005c7f280171fde024431d822d002e05f432b866103ee003c39281570cf619e434388c911963f247e781e526b22de2048c017073249f4264850d046e12941d281ed052e) (ReplayFast.packedGroup 6 0x4aec48f88850d0e0ca417e802104120024838815b0199008600c80090d020bf4194835d0f2600840a784b3047100865dc94fd16d1006600c80470042002417e81c11699011e0988019818a011c33c801900920b4c92a4049a576245417e8047094200040048b23169a1494004868100ce2c2497287e51a520122033c203052a0122023c0470033000400486810cf22bdc17e801915f61e2421f94050f4a067c57a4049965e069c5a1401983062bda004c0190a4a002400c804900570dcc25391ad0eba409c684806707810026068802b09520244004801901a603ec33c80fd235a108c5ea867d1032193446488cd2a123f244178c4701be1e9460a800f032611ea07ec009005612a406980fb0cf2024400c8bf90c9a19f440c95091192233464d8fc9105e037c612847b0326045a015c091001203ec07e8b8700562d9207ec091175903ee069809115a22a7c20d8ab681a700040488b2114f22d040158b0680130024068c22d003100260048025003100260a6800901f603442e480d281f703ec00440bd86ee11549479276812b4dbc39840098012011e10480fc8013006401280bd15d602f457f83a700320bf40078095235a1d740048793008e05949b7842512aa006426392b302b905960b2802b164a19245164165a9be28b20aec019098e119c05c916b09e202c4589802b14e502f600c8001004b0bcc1b984a7098e41f48d6875d204e27ac01288f91a12420a00cc0bd038e000c00c928702ba00b406a8679175a2d9425f85d50c9a106c97d8b8701ea0e04aa2415d803211fc17e80bd00324a1c0e0832916d903461948b708033006410582e101a2006200fca310ba20bbc0ec4019803e035405e81c7000619e408a833917f219342e4833f0d162f5446788cd05361fec4178b65267a03c40af899d17de0e1400c8bf2822b2a7c56881e50836157a00fc0c5029a02f400f80d30b9203ee4da92ba81a72a2420d8a84803f02f454c80d30e8e007c3c9835c81a72e4c5b88199174102f605e847f01f6012400780bd01a30bf401640bd81f602f40699287009203440bd80d481a303ec06992870092003c33d8209017a000c08a80d12a3a172458384a119be4cf4078873529390346943804901a2003a08ac67916822a0c2508b11031e40442e085c5106a0a245ab40d3817a000c07d80d305360e04684907115f5034e17e8af281a30bf453c40bda56203ec05e80d50262031602480c4817b03ec068867902620124007816705fa53cc5b288cb1f9e11745b884a702fa02f45b3811516be0df412d93db0fe21dfc156832c817b05f422e8131094e131c1cc924502ca034c9cd877f0f1a52c4a1e90b902ba02f487787350e65059e33c816681a304c407d8a85097e04c4024800f05fa2a3433c80d10c7e2a3c97d80f502c9006638783230eda1d1c39a89eb037200642d5416582fa117425384c70e32034c0b2826721de007410781e682cb0e640d5841d08320e641ee939b04b601ac67281650a29059e31f935e81f703ec23f80fb005a082c07ed071018903ee00080fb250e03f40b38b37163e00ac53b40fd8412000404880fd160d059e9438001012205345a0951d14f1053610480fd85fa053207dc00101fa03ec06a8b37163e05ec01581c114ed03f60008aea81f700040488af30002024428080fb1656547417e8a7503822c9a07dc4bf0cfa080c1758aff2a3a1cf4aa4816702e6245448e883510f208d442f8223072a0c2c07d80fd049a0f4c29341e584962a7a0dec0af0a11069e175921e8333404407c84bf0a5101a603481bc831744549018212830b0d34a5c40d781ae1592088c0990221060e4af8aea82f70bf4599416b800600b4583415b980612dc0a7c8651fe64aea099c0750a3504c600081098baa03a48fd80990b4e049c0da8521062e0662083c133058504163238576820712dc1a14059894a0e9200ac78900b1002600480148203060c95740eb8c76100206bc10d0309023e06a8c72802f071c00b4003874e000a02fc3a700bd01d606b82f4804b0dc40124067891e03aa00cc51f0179000600c800125621354047809103fa2e1c33e867905fa4aec5c7891f110a1a1c32481a91719006608080012562024400c80751759006603385170202198400c80012562023c048802b151a4a4454380af0ba24d9c9c1859b20aa472c9bd86051e5205ec192410180ce000405586610bbe040484d838308c2079428c402b8cfa00aa080c5df0a2e041203ac2fd0755019e03380190cfa000495881010cf2000403380190cfa4ac4048856d00ea056a080cbc300562a4a03aca990b8a069a033c001256202440338ba705fa07045df4067800201d41c184c708c213c424b80a9003219f4958809102022eb433c87892062192448d891f10de1fe444281090d0a0c242e080668203006433e856c80eb006433e80012562024403a810125222f0c33c84430e2a1e24818864924190406a69813080eb2eb45bb8ba70b86062a033c0d30369006600c80012562023c080823680330004958808f16e20004047809100ce02ac33080750706118434681ff02f6006408382dc80334424139871b003101d69588b6525222d7a033c001098e4ac4047814f0706118405484f10cf212140b582e705ba1bec38e86d70da6244408188cb03de08040ff80110292019c15a8b6a80cf))))) (q (q (q (ReplayFast.packedGroup 6 0x56c9488198854b02bc137801305020dcc15281ff009e07e40f281830e7a11143c48784854b004c958818e852f013c1918e5e8523063c09b81d884df004c057837b06e608840bd826f04ca4a4416f428186f60dcc277815905be088439e837b09de05640bd82df09861c4477786510da63bd213fc373060209be1bd825b809e0866916819482c347dc94a91f91bbe0a92057c165015e48b400240af85de05640578164827f386c6b293ed284d02be05780c19f860b9a057c4ed09de0bbc00981ef05fe059495882e3089a013c047929d2039004e1bb837d0706016c177815909ce13bc276816503020b9c177815902ba08640b282e504121cf4177804f011e27043c48915123a4dc47e487fb05d211dc1408495027e02bc3f080130e8e1d9c3d886771d5a17ec91940af85de013c69980af05c6481448c8160815f082401880af02c203040fb4219826e05920f4c5d3256a05d686885a482771a8c14840098416002207ec4bf01f214a4a00403f807e4ac40b3403f85e20994215813704e606442508393097a1e24919815f077a49940f4886a807b00fc01e8218815b0e64952817525fe12b409d401980320144137843f04c6563402882368033014400c825b04dd006600c80ad04fe033407e427f852e013c0078031032902b618c80ad063210cc02782f084b7059c21f804f04c503f621f8198815b013c1694051838e0c44225844504b60c24212804f065a0cd43f29099055a191c84c82ad04fe064c027829d038e390c77386650a7a02b407e8d770bfe43f4760805119d90cd6225844504b6013c1a4832d88960b4a194c1ff03260762146c04f032907863f2816882f30e0414641698e4a0c9c7774133826603a42ea814b00ea0264108413381d2175403a800503c205e40b48211026605120f0c37506fe175400292d3065249741c087e503c10ca625580e90732114c1ee832110f50a8624e926883c3056c0b2818f059e1c4413b81e10e4a3d8a129c32123f509462ea85b8824339d46b194db0542094c36c8e5c822f450c7444115822a04846504115822e2d0408a8bf9228e0624194888b105e09441a48ad084a3112c1288c850bba329a194c117244a2d0208ac1210229000600093dc800b0004002417f800205fa193c00119a10c96000861686470004a52431f800210a20acc00102b10c7600094ac863300041fc431180023faa185c00122510c2600092ea85fb00042e542f980022c3a17ac00116510bc60008ad285df000456142e780023112172c00117d50b8e0008b3485bf000457442d380022b6a168c00118f90b3e0008bb28597000464c42c3800232da15ec00119610ade0008c64856b000466642b180022f12156c001198d0aae0008cd285470004605429b80022dba144c00117f90a160008bf684ff0004602427b8002304a139c001154909be0008b4e84db0004661426b8002332a133c001189d09960008ace84c7000459f425b8002327a128c001195909360008b58849700045a3423f80022d7211bc00115f9089e0008b548443000455d421580022f7a109c00118bd08060008c6883ff000458d41fd800230da0fcc001184507be0008c1e83cb000460c41d980022f3a0dcc001185106be0008c2e835700045c841a780022eea0cfc0011781067600089a8833300045d5419580022a5a0c7c0011701060e0008c3882f70004558416b800230ca0b3c001150105960008b9e82c30004647415d8002324a0adc0011791053e0008cbe829b0004570413f8002322a098c00118c50486000805b1959045e0008cad0cbe000495a8cac822b2eb408a8ca1000232b424e8121193604c45a093e3022d04c696481772492197c168813f03f104860008cad093a545c4438fc926b2045e9558caa822b328424e811527c632ac6158bac822b2d040668bac81fb065475840fb86fe028a075c2a3228d037e036853a81ab000492180052829034e268875d01024b9a068c1af07d50336018800f0412447c84392c4818b00041418c3281831f4c3d284f681230ac4075809109d2155c7d840918ac63eaa046c0010a65019e1c9842d0fd63f9a018c22f2562496401840198fca0062018c22f0062019c916808e80cf0af4033404f8002013a033d2b1006248b40008c9f0002127456793bf17ed017e33f8a5c80630af4018404980020852023c643287d00c6117800100624f7400084d50fca0564574949b20ba2aea016c001005900c611780010062056495887e4806300049588ada805b147462b40298002067200cc00102b22b6a00bc0c101190026107812080071d7426894308003000400483ee8003006401680d5008e00040988003002e05ac33c9079111e221426581c117e9005e00c80d5008e00040988003005204c425b80310e6a018c5794001808e00640168001002e012454f834f17f101260008017008e006406a802d06a60452000c01901aa011c00083bb02d5000600c804701aa000414d959702c20352000c67d01220004590879914f1011e00c80d5005a002434080470262000c5f88b390c9a19e42179509193a0a5464a4047803203540168009008e005c6508bf1067a2b22023c0470032002402f829b00022ce2023c01901aa00b4004804716d2059c5484047803200b47e180d2804316cc2d3401980320024340835d0f26501433c80190c9a) (ReplayFast.packedGroup 6 0x9ac0db820104f506de0c18051029e07a40db823e840309aca7e818300a2053c0f4823f068a0aaa0f9d4fd001d07a609282ab03d200c40ad406f85d6144a02bd25902b9014602881d500de0122028c051022a01bc135805704f607a411f8a0d0556068e3d281a283d34b4c0ad406f80a201bc0f484c1000a25b40ad406f80ae09ec1018051022a07a40ea806f047e056c800803120ba00f4007820101f212fc24f82eb25521e2c1c887472355015e7f1823f00de07cc02b815a83e701240ea40ad826e056a028c051009e07540f4823f015a056a0f4c1e904d6115c037823e83d307a40ea815909aa1f920d1c4d5034507a626a81f303d2035411f41e983d209ec212849d09aa3f2c14a82aa83e707a413d849d09aa114c3f2823f27c607ca0f4d14709aa103ca02405180de09ac24e80490fca01440f4827b1f9607ce84c82aa80df01bc0c1c247022901be26084d5038e0e9c222878902b612a409b827b03063ab4278903b007a00142708337097e07540af860119d603e41838ded0f4a01ba0c1c28302b604dc13d84d508aa060c149825303e50a4e943815a85070e9c260815903aa0014823815a85031e2475286011d5909fe3c482090af23ab2129c15b0477057c91987e483e7075402781150882021c0e3829d04a607cc0ee863b0c8e06240c883070476053a129c04f022a1e24250882b105a3f244368fcf077a094c81883910cce1194a06815c82174c3c81340d985b61c92051c0d90216038c051801c839717842d685ff07cd02ee18181cb2452130c1bd90470176557c13f41cba35a0dec3e881cb081a559213fc18f055a01820e5d1ad06f61f440e541fd83fa099a137c26f088a110c0ff426f83f2113413140bb88aa0dec93b928f017509a6a298e9884bb098c11f929105e9094e08a8323077d094605291308473090c29a41fd8e7a04520efc6ed2375076e228927083af1e247c941cd8046406a0e4d06711621f82087d29103dd042639a8b1c816f133427c4023816e008a062c26f06b61f6c6d04023821e0014084837f06ea0e043f28019245a3ac40e48023080e470411c402387020dfc3f280c5000a008c09181691b023a1c12e853d0bb209a47778edb1e660bf4766410f9f8607340e480b786fe0424074802320d642dc18b80b720d61484835810f041a434205bc5d50272161402190ab016d07360748023039a41ac85b877721a107361bf80e9004604241c0800523f60c8496885ff0bfa0d62011c02302861a4c01180c5854e481c1ba81c9018a05920e4c37f031d03160628381240e069a0d7cfcf24a647ea062d207018a06bc0e082b0835f3f0c9a688871f92405414d40c5821202d2011c10900464ad405acfc3046d008e1f3837f00461c941c0837506fe02d40e6818f0392008c0eb83d1018a0a0c14991c12316101c3f040c58692072405a838106ea0dfc084802303ae0f44212815f03b6339429b8283018a07f40d781d90c8a19fc19481de83b7043412841d78e4a01443f283271f3d073691681c8816b02d40e181c904a612ac084837f070207343c7878d08d2103c04b41cd87ca0e6423441c987ce00120a2c1db1c7d02d62b780b50392075c71f40b59ada07346ae402382120e0413f837f01d200643f285d9028a3ac423480230b6a02d213fc5d90d2509be1ad826f0aae14fc6d5426f9b4e152c7d442498c1a135c840859a847b2ef411e8bc6848f48b40ad423d824608f4122c245048e490c57f4247848a178407392c30d2617fc968424582b64b4c11f423d83d207544a994d716e107a61a481d583aa2b740f48ad50866091c553914703120b7c11e81150f1217745718245000e1e6c321804b0cce541a11ed22d153107a61238aa703aa2b7416f820b153208f408a8249158a12dc7fb873503d10926123822d154d091e1238a83019a2a62123c1d515ba12742258fcb000e09166158a9883ab0b7c1668a98835712b410b8aaf1ffa00448a340af858e0752030c1ab015e1f8c030824516c206ac05787e309a6091c21284f5094a2e1c1228b61088a10b45778fe31711091e0d580af0fc6091c90e8aee848f2e34057864f048e09245444247971a06ac05791c30f2641d43a38b930e1e1f0c976890a815f09145b08b8b015e2bbc5c982471512112c26f888d11161fec3fc826f171a1c3ca3e864f0e8e50943e1426f8bba06aa123c24506922d82057c1ab0cbe02bc0d5424583560914577824704de2a243f1827f171612e426e88871f9204945c7940126d608cc5c2427f83561f8c24e8b8a84df06ac2ed824515de49240d54247848a2bbc90e81aa848b06ac1228b8b172641d43a38247171a1c3c32782491512171c1379263121509be0d591c30f261f8c3de87c30f1211345c3911b16e5092694d81aa848f09145c581ab0fc60182122d4d7171e06ac32980af8d26174c0d540939d5a514c753403d802602bc1b9826f054a00f404982f525620dcc0d58093807a013c049826325620662049c28104fe407a01ec28104fe0dec1b9830104920564276804f052e021c0e3844d0e22397c6b28ea7048a091c05c8e57007a37640368a010b0e39dc750809322b23a7a124c087038e05642768201089a1c4472f8d651d4e013c05c8e57007a37640368a010b0e099c73b8ea10126092474f430183560bc602782ac852f071c1928296855b)) (q (ReplayFast.packedGroup 6 0x27c051ca7d161603e424e943305c1027e031818d012a112c26f888711123f247e1809f002f005c0538bda813f53ac27d409580fe018c04a822f1661025603f8063012a2f9c0c68052812b48944438fc929d6065c0294017893a018c00b8053019a08245ab844b031a30347e582e0802f127403185e124922d5c2258017181a3f2c0e08cce802f018c2f09249002e014a03fc07f0ba6018a03fc05300fe149404f84b90936033404a800f014601349f293588147027ca6b8063013e086c0518b56813f01fc1168c0d013e014c06089211122137c21f80b081832704058d58d17e5027e03f8063045a3034268849b15421cf40608b0b00a648944438889116e21747e789c10f9a42ec5f986670cd21dfc0588271009a0414604407f845a01fc0658bda80ff0344116805308ca0e44076809f024603345ab8209267a057c03f82e0813f048c04f806281db048c0668b0b093a4894444886d267a03c40af844b271249fa068c22d00a60344550920717b5034602984b90196127426e84650722481c82e8a7d111221b499e80f102be112c9c48acb0f12527a065c063297e03b4443406389aa018c024814c80c7018c969805280c7089c24e83490546032c0d18053044e0134218849d06920a8ca2283551112199c7e794670e6a018a065d3e30569014e0658bb7033e014c1e28b6a80a7067c11780cb176e067c10d80d1177e014c02687e307e5014e0688bbf01962edc0cf91c30f26014c5d3804b060a2be2025c67f0326191c222804a80a7032c5db819f0fc6014a068c19f0ca64ad40cf40cb833e032c0cf8bbf02162f0c0688b6b021e2be424e844b09be222442e812100c21cf40cf822d035a174c2d38b9b01924a0a090cbbf033e042c0688b6b02aa03bc1d7410f845e067a085c19f2486070457c8bbf29ae0d245b5409f841241c40cb8031013d03b67e48b8d01da03345928101a9d6065a076c49d0bc24b0cac68c4b02ee47b4592897918c1034633f849d15264efc7e682331735030609180cd16d5028e24e809f18122c2c912888910ba3f3c0518bdb0e7a2dac0538be7099202c44e08bf2816308241cc84ad27724e22053cfcf0e7a519c336885d093a12dc175928302e603249c48bf281472c2c9128889111620bc43680a3014e2f9c056935716d502b625b8bf31fee0ae45b540a795422c2c0538371179a111c0438b6b267a057c32381e2814f0bcc2648b0b014e127421e8b6b04124cf425780f102be12541958391292d029e9a08bf281472dac9038bdb0e7a4894444885d10da1784961958d02be2fcc0b7843d01da0dac5e68be706f2028a04fc09f014e096425c88871f9253ac5df920718c2563439e8ff71945029e25c8af92b1a481c59d949b1649027e24e800f0cfe535c53e8fcd277e03d410f8b30809b01340538caf015a2fec04f8b45197202c4409824f18a6481c5d740b185864aac02640ad869201360268caf014f016c161404d8586029c25c8fed009a2fea053c49d014e2fec5d78209019a2d149f190711969029e5d78fc30356314c64b949b1971027e92182c2812700149168164808300a404982e300060b9c1d38041015a00f43c4810f08c201aa049c093250e0592049c04109aa059409b809305c901060b280c1005201041718445007a1e241d3810f08aa01aa020c3a7007a000c22b804105ce08e40f7409385de013c04781650412071c168925f20e20c1a035c2ff0e7a2002020c461007a131c4b68164807f00f40148061094e49dc0c7816500d650a2013c03f0329000e04f8041004e06dc95881330306024c0018029053a1c4474994532b1d000e14e80a7011e0bcc00140a78596131c14e833704ee09e473a4093853a065401e84ef06e6024c142909f0595024e014829d08861c44049409f804e06dc9588457053a027c38481990886024e3c48092813f027c2218198813f53d4014406b86e6129ca42809f0da6042a020cfe300d60dcc0c184ef004e0a7418a84c501620afc053804103d901ae2628027053a060c253831b09e23ff451181010241009e0998027004a074c09284572562009c18e8029098e04cc0ca84a70536063c0b2878906fa01ac07c940d2802199c007903101a21e2c48a82750e8e0cca035c0f9097e128441a88391f9e206c854873500d6032409785c72706067a035c32f0662097c03541d3a56206dc0cc406b85d20bdc0358416824b4ac401381b70266049400782cf0332497c14d40278436009c14841b7a56204cc1464183a0ba0564099819482bb1c440494121898e13bc090414f8f12200209fd4fd13d1037609f8199029e008c0d3829b02ba221c7e494eb0562175406e814682bb069c22394cd0535037614e811301ba39d414a815c829f013c0748194827f069c223829d0536071c1d3814f030606dc0ca80871aca04fc05c815f03a63f2c52282950561074e71c8193056219540e941b783060e9c0d38447000a3a220c1c3a7053a11aa0aec2cf04ee05920adc49d0946084a0a7c499034d00b601682ca815b0b44216808e80af0a1409b819880a312f4101887905d2220a014c051029e07a411f80ad04f6064425e820300ae060c2158393098e1284014887907ee0ba40ae803d110500a60c181e9047e00a4028814f09421e240ad842b072621ac11d83bc8053015c0c183a7005102b6056805780ae) (q (ReplayFast.packedGroup 6 0x3047c540b59ef23e140698d9a81573b0c75a80d11da1019e0008e0d0079016e02d80b500b6031c02d824d0156529c17c8237000e056404b82f5245a098c24f92332076057c064825d0f1207fc033937104960bac05e82e28157016c05580c7a50e08da055c05b000e05641268097015608dc10492331f8640ec0a982f5002215ac39e86770b7234042df85fb0b42199408587d11f1a13bc10240ab80b604dc11b409d826e05640ca4097812e016c0144097813a025c588409d848a2d4424e802903aa2bfca4388871f92065ca00943304662cda04bc029031a2bfa047cd8f01a63dd2018c031001d022676881311d690106020808e80cb05642ea8006802f005c08780891b11005e6c680171ee500ee72e823100761c9414e82db058a025c04e806501fa005c7c18f571ee21bc42cf92fd1bc23e042ce8f7f2ad21b2c12a8729264e20fc3cb83cc80cb025c6bf8d8b1b32066c6c4859f25fa35546ca80650b3a364a032c6f300ca08c436582550e5220fc7ee91c90f2e0a1a04ec0970216397414f809d1afe362c6c980650de603346c4859f1aaa14b412a409d8dee03f400b911d1ee1025e04b8d8d01fa3dea04bc0e1021e362a01dc7250df2397414e82db058a025c6bf91631b12022401d86d11b1a16c46ac871d0da61b546c98d9700ba16bc6ca405d84621bb402e8729109a21541eb8dd6812f005c08791631ee634dc08590710baa003a049c1272665016694d8000805b359475281d11c71009e41c881b030204b2002c113266642dc3a3913a8003009c1c18005245a069c013802906920de40008023000a48b404980610e7a128c26e9503138a221c33380c905363f249b4887b25a2175407a90fb0b75009e002922d00460d24013803d00b201a40be802d0fca05a433085170bbe0922034c029031e1f940b4826100d23bd409d8e0b26a501a60ad80290e7a084c15b82f527c6085202cc027007a1f9402c80191d610166002922d004e00f40ab818f0fca1c941938f9f0892069a013c005245a008c19b807f094a016422e817d0a221c940138399248a10d49cd81a10ad21e340c7806920ce025a034ccdd2159009e19b807f000a016422e817d0a221c9401184a5073648b4a57818f004e17a432b8fe5083e041a013c023000a0e6c0be80271af21fc409c813d018e0842013c023000a0e6c0be83491c5602740fb82a9038a4a8c03b8027028216aa02cc349066e01fc02c81c100d102760118143027a4352034c31f037e01a418580b280d306fc18f81b9045207fa02cc00500fe12941a4802300b2113c260839b0156035407d809d0ad601a401384790b2e00e207dc005069201fc01184a5089e0e6c05580d508b20164672945f004e11e42cb83271dba34fc085824c81ab01fc0d2800481570e6471582fb0e3102962518060812b03040ea403980723b1c76e80cd1d7100b601681f5256900e601c80fb02523aca01ccec501a23ada016c02d08ae00e4029c049000d00e6016845308ae0352016c02d000e00e422e800500a607c40fa86090bda0252029c14d0072000c22e8ddf005a001c052945d000a02ac12890b2807300b400380ab03c100b60aa8123256211740018ddf005a001c0a681eb03e200a40ac84ef00a6099c38880391c323a4c1db826880a7001c178814c80731c44212807d1c52391c78f82b314c61c9402988591e06161c2be8e6512160fd478c8f1b0f7e1b3401c9158805b058415e800308ba00b46ef8dff1cb9058626a800702ab013c231414d829a118c7f7818e829b063c0f89232802f156c00b41318aba005a094c559002d022e0458016824b193c00b41218b8e005a08ec557002d045e2aa8016821f158400b410b8c86005a080c551002d03f62a7801681f7153400b40ed8a96005a075c549002d03862a3801681a7151400b40d18a86005a066c541002d032e29f8016818b158c00b40c18e1e005a058c29d02c100968308024815b135406a400b8016034a053c0e101f5028e09a840480bb01740ef409f8946081a04ac5d503690246004822a8113154c00b407f870e008c1c6406f9ade3b440948df480c7056400340538b1a0362026c089002d012e048859b002d011e00b83e31d8100ae3c48198804f16540628016800f08640038fc30329001e110800705a6099401382730972526c0144027845a088400382d304ca06540668167087a0bbc1b58028800f00a40ca813704e6080c01384c104ca4ac40b384a10056088494889c102f6245422a8861008e001c0258793235a1f841778747097e01ba023cc2b032900ae0ca8197032a4ac40b38445026e09cc307802b05de12fc9028789032a20dc3fc8047070a005e0298017059a005c09b928704120a8c0bf8063009a497c83882b480c7018c00b928702fe01fc113844504fe48ca031c07f002e1154031407fa562005a031c017250e05340b58227010e02e4027817f1f86062c6af82430261005e4a9801704da174c1d88c5b041219dc2f2818d18022b5c0668b4b0c42065c3238063190203e407e928d0fd9018e2e9875d235a05b42dd811d2609005e029895300a601fc03184d5019a027c00b869303563ff48a38ff101d616cc1c5811726f1005e03180cd04120254051844b09be2224053801726ae02b2053c44b09be221c7e481008147028c04a409f80c603341048095031a) (ReplayFast.packedGroup 6 0x223411a887910ba3f3c3fd8771132e42ec01987870f52095c01f876680a712743c984330f5a1ec43e4891d0ff61d9c3a387e10902133410b8af480a31cf424e84ff25061eb49b040058f260014ac691ad15e1001601a84b9293600045798b2d01ce0de458b8711283e22343fd8004806b008c1a48b03012e1cf401a8b0106f22c1425b8ff7160e5634575403f8e961d24186403580b20a74292807e80574ad40004025820235aa00fc01f23da000200fc5db000100760448d6a802f005c7ba8f87023a363a00cc0ab00323ae40658ec68033045c0758eb2800700ac1a4801900c200ac0998237003a0a6c00181a7059e10c424e944506aa222433381ae803b00742ea802a803b00ac000801900c2000c00f8035013601d4053801d05360a54015801900c200940cc817103b500d600c8061005604cc001801f046e03740c7401f89e600aa00cc0350332096c00180350332007c16782ff06920064229845100d1006601a819900521cf40008003034e007c16784cd05fe1f942048f6f1f2a063c00c80a90fbe020c8e59350806b00a40158003034e0d24960829a8057000c0294025874e000c0d382b1015a283411b401f8052000c0d384330e7a000c0d384b50936067498e82a1110e2224336886110ba3f3c3e4801f004a059427f82eb132e0d04019887902061b3c05f83970e921d2c1e6880b0092033a00fc19d0006069c00f8165004b000c92c401f8e7a12d498e888d0ff6526424d88891f9e1f2442e82a10cda19ac44384ff06d60bac4cb8277006621e4367839704ae20fc1e687490e55003603580288007007c167800d000e00040018061014a00ac0b2822d053600d40cc9285046e064421c8025122a00a439e8d09007d009625e8fc910e2087407a91ad004a0db201fc7cd0cce19a484b88371176041483882b0806b007c1678393001a001c0158165045a0a6c2618003014a0184000842d006a08dc0148051122a270201ac01f059e00340038001000610b41d38061055a01ec0c7402b803e0b3c01581990006018417580a5006a0c7490f8915138200a201ac00d08fe001a015c4c7094a0034003800109e200ac19b800d000e000400f82cf084a117422d8237031e034405993171fd100ae19b800d000e000400f82cf098a0abc0c783151fd1000e006800708fe0034003800324e60592001c01f000608dc068829b059e10e40068007005606641c984a10f120fdc435891528d61f241208108805700a401a845b005500d619b801f059e003400380012432063a015c00d02f2001a012c79327550036091800d004a003419b803d009e0664014878929160182006c02b0536131400f813f024600ac14d809d007e13bc2768029098a082c0278199003e000c030873d057e03dc006809f1d5200d40c2409f803e10b4167403f82ca048c015829b009e066400f82cf06761e242168fe9031e01ec11b803f03e501ee2308e88807f1e6c1c79463036500ae014816501f2086c02781990246007c1678159085a00840308003046e034405981bb1bd613bc6f640218942270417583f11229007e00f81650176001c0ac828d017a00fc156818e803f01ec014801f0246056412d8199088a1e2401084ef1d5a00ac0c7837d00c241547ff402b853a0572010c01f024601ec12d819900521e242228e891d321154a299429031d007e00380010056007c03080070042063c1d382ac803f001c000802b000e00840c7807b00521e2400380011a12027c095801f0249027e4828fcf0f1203a45a490a88043130422a8021039a0182010c45500020084260809f055e066204fc0290e7a0bfc14d84bf063a0e9c04f814e80f70084014829b063a08dc001845700c201ec00080bb219e05940cc84bf013e3a2203dc07b000e056405880bd02c902c61468199000e000c03082eb00420a6c07c84bf00521cf422b831d0982027c0b9883510c6241488587470f161f8415887930f1219fc3e082250c7606f4085407b8052000c030873d031e01ec14682ac80f7000c0308457000202ec86780b129460662010c07b0042063c1058fe31f8a53f41588029055a018400f86650e4a031a03dc02100b202747fe9147036201ec27784c10392478401e8337071203bc05b85b30b6a0f1a05bc059007a0cdc1c480ef09de478426087e113d61e8c05b83a10a4616aa015cfc5033100860108165007a047c189402188aa130407080fb209e3f8c11b94fd0562191c105806105d619dc0108f670be6469c7b6957f0055008626080f709da4234014873d1fc608dca7e82b10c8e082c26081ad01fa0d340f384950332104c3c4937926e2032401040fd9f324e0c33240fb9fc608dc22a820b098211140cc84a50732079c7e2908d1faa06c41a6807b22be4eec84385aa81c311fc03140af842a02bc07d803d00520a6c10a82eb245a0a1424f830f10be2474916828513820852057c73d0051028e05180af01c103ee0c0829a8147085439e81d7042a1cf424f877f0f92247442f80e101924a0c05140af81f6085406483a7015e1dfc0ac84eb08aa139414d937121e608243bc40af8e7a075a051c2e5007a03ec1d380af1ed610b414480a303ad02be39e821481471b84261828b0a0a1dcc16e86d5015e25b405140fb842a0e9c0ec91152945038681d829a81ab0004a0a40d1859e064414d40c78216)))) (q (q (ReplayFast.packedGroup 6 0x7c065811d1ad10016028800480ab00bc0ba401b80da006a029c6f90009002668483710011014637a800382da000a027c18700050126aa18002808b4ccc0014041a3da000a01fc5dd000500f68358002806f197c00140318fc6000a017c5d3000500b63498002804f1a3c0014013a56a000a008c0030bc2000400880130295006e00192b5004e41ac014813523fa4cca008c01b002216142bd802980064b4409a81868037006c0088027800600840c3933121a10086036805521a1006e00185e100364b4409a85bb05aa16e200dc0d725a1004e00180010bc20524086809901c500461f38002801f42dc001400d8cba000a005c5db0005001e3298002800b1c94002871c80070034001800b250e001a006c00b01aa001a005c04900164ac4001400b8092002c014805b20e206a424680c10076346a005c049000600440e381370016003418f83ac801b013c006801b00ad003600684a90016013c0918011001e071c0c980ff04de004c919815f03ba20ac7e492f101ea36742018e36803704dc0918011001e002c02780290c8e11143c4801b08aa01ac10a8f671eda180499e401b8016013c0148013006e3a3c1c281208023000c091860f032d002e16692b1026e00841be802f001a009c010800b007a12fc09b837d005e048c031821d0312006a006c123026e01f41668c2b0062016c043804d001a00b401f803d00a2070c022903b0022002c0ec4011837e0fa407c8010807f04dc6158123006200fc0df84a900a60a6481d403f824630ac018805b001e00b400686471c7d00b600682cd024630ac018805b010e003c03e81370312073c18f832908aa00b2006c2cd024630ac018805b010e003c09b805d00be00fc0e783290326013c22a80af042a015c3c4800c807f01741668123185600c402d8087007e48b4020403f807e03fc02f403f826e30ac0918031007e017c1f4805d059a016c0268087005e40ec9198011a1fa0044a3980771bd245bc6f7403f80be13041f482cd00b200fc02f80ff00b1017e09b82cd024630ac018804f037e0c7c02d805f0165017602c82cd024630ac018813700ba115418f81bf06fa38da02ec05d00b1017e2228439059501761be84a9257101661668123185600c4916863b00b6021c254826f03f2016414084e080b3048c1668c2b0062016c043922d03f21e24254805109c2180474c4053859a01f47e280ff00263672028c4ef00c5011603e802d039e0512009c0131f86010601481f90f12019ca4581e4802700848008fc3005201040098711010e3a4c392858d1ac5010625482c0806f12a409b808d058100be01e80f9015d008601e833700023f0c1c4401b89da139c1be800b00360004003803d01f200a4027802f05ea092c0108262805f0004003804f007a08248a38337207619dc1b085e9092a00bc06193828037000401e800b06fa13bc19b84ed09ce0fa401b803f0326003c1f5878b051e006c0b1403780b60fac81d923301b60a3c01b403f8002001c01e800b01f212fc14e83370052378c10e88392076206c0648091025e01c403981211c6a45bc71d403b85920014392402f837e0c7c298402b893220b4417886d1116136200bc725000a484a009c26304860bd2005c13706fa02ba002c03f000a174c03240058da61b5c002800b0d1e1692005c0050ba61a4c002c053000e005c36c86d3000a00ec024400580a61c6c0288017000a1b5c36986d50fca16ac0648007098e181430680990bd20114007800b0026021405784bf01f2017a005c045098e001c0148fc712da0214a72910701e64084005802f005601040fe80f90145014e2ea803e80a300fc2ea87e5002e1b6436b86d30daa16ac028820f0cea082401d80f3008a182a028c71b000641c40188664807f1b5c36985a480770df491b402380463ad2017cf771efe03347c6402b9c26383c0668e10802f0b5c0028e8f0db20b5c16d86d70e36005c2d8802b005e02d43f284611b061992017c71b0dae1b6416d82d7002e16c4015868f016900ae01d808f1ef9005e2e9801708aa118436c82d70e363ff46c1831f0cca06fc01d8e58802f005c3f28064802f005c16b80051d1d005e00b82d70d1e3a7200bc6d905ae397416282db0dae1b4c36a871b0d820a7400b803b1f223d647c68d8f1eea00bc0698f7d1c2601742d78f8e804735ac0698ec2803f359c0768eb2800b1b5c36985c10b49000600085e3007e00141a4802b003e254c02880010046030426f888d0ff6221c7e4873d03f62db43b3866709721d1c15d822280a3254c015801f178d008e011895300c100fe00f80590056254c5dc40359ace045c6b74033823a3ae2002c44b000900ae4a9834900b200ac5b4802b0002254c1a480330046018439e849d000a112c2f180c1006a23f444889170a4a2d8a01ac0010bc21d9c3a381108067254c1a48b7080570014a6b895300b200ac25f8032805701644a9802b006714945cc402b80b2254c01180610c1e08f439e8001014a176c015885b2506032403c8099012500ae0028fc924090016000802b0cbe0164002895315ed001600280012a8600042f08099024e03942dd4005812e008c002806100661cd400092c301ce072a019c0350972008c7fb8b212b1a0182002c49d006a12e410180590e7a526c002833705d601fc14e80510192014c08c88871112) (ReplayFast.packedGroup 4 0x4486b401b9b6a001a005c0111e5100260178041002600a4004801b000e00bc29090d10042168c106808119a900260088013005e00a40058043008e1d5c29c85bb1e520024868803c808f001c39a802f00820e8406f853b146200740398d3b19a9010e008802f0082004c1c5813b1a12037c006d0d10039001e009800d002200bc0ea802900a6001c02190d0800f001c00dc01b003900a600280288087030468d40398062012200dc037003500d6008806d10ad00ce02194428053004401b80290032008c0218032805300642f880271a5619da00cc0390032009c023401f808600a200ec01f00a60072012c0370025008e01a8024803f007c011403580a203b40628ec6803b007402c8034804b3b0c0128ed0805300a402b401b80da006c02bc8570079000600082d9017100cea89804e8017017402d800b00ae00dc00680b9012a35bc017803280bb0034392405b801a1c9401b800d001602e402e804d00ae359c6b7811700b5017602b8037001a002c05c8725012e048402dc02f003900ce019801c80b30074062803280af002c01b800d00ae016404a804d0116138c04b40598be200343928d1b0ced015e005800d006e02e42f88cd90ced01466b780eb1ad1002e0058051014216e2028c00d006e028400580010292051c036840a803f)) (q (ReplayFast.packedGroup 3 0x1e2422580f1267a057c015801502a2002a000c007008204940e3844b0012004c06c80011d11004e0098d7680170494005400d841600bc00f800c802f06b402540139ad6009c6b6400981823bbc0608edd004e0022005c04103c5002606080071da1000e01c803f005e086c01280130006002400b800b009e00a4009802f003a006c02185a30182015404b804119b1002e01085b500450026017800b0012003a001c75d235a000c02287030c4a262a002c0530009007e00f8029805200ca00fc04f0236007c0234033806a00f2008c0110065011e0089512800f0484003404380de001a020c04d000d00a6008827c8043) (q (ReplayFast.packedGroup 2 0x47f42109378800f134c01d85c1003e003400b4003a9fa000601f80030002301c5b48125018248b47e18bf114522f62000c007007e0002003c00316e248b40018b71089604543c4800717c2137c444888b1f9e20bca7690a90cda1cd401f81250016241c3c9800f235a2fb2007c4df11120bb4064800e800f) (ReplayFast.packedGroup 1 0x17803f005a00040028037012e18ec0044001809200c401f81c70002000c02081250016001c009400b89a600ec0088a530032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33252 : (runProg 6 (evenMask 217) (s33252,get4 s33252 0) p33252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h60 h62 h64 h80 h102 h103 h106 h120 h124 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s33252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z617 u80 80),Z4322,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1388,Z5258,Z1388,Z1388⟩,⟨(R u106 Z2178 106),(R Z7083 u24 24),(R u106 Z2178 106),(R u106 Z2178 106)⟩⟩,⟨⟨Z147,Z3595,Z147,Z147⟩,⟨Z957,Z4746,Z957,Z957⟩,⟨(R u93 Z1484 93),Z5532,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R (R Z7418 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z323 u39 39),Z3854,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1101,Z4921,Z1101,Z1101⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6270,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4130 u14 14),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1241,(R Z5083 u14 14),Z1241,Z1241⟩,⟨Z1857,Z6807,Z1857,Z1857⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7656 u24 24),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z747 u16 16),Z4403,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1411,(R Z5336 u120 120),Z1411,Z1411⟩,⟨Z2215,(R (R Z7197 u16 16) u80 80),Z2215,Z2215⟩⟩,⟨⟨Z178,Z3642,Z178,Z178⟩,⟨Z992,Z4774,Z992,Z992⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5604 u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2505 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z347,Z3879,Z347,Z347⟩,⟨Z1134,Z4953,Z1134,Z1134⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z6337 u16 16) u80 80),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2677 u120 120),(R Z7508 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z539,(R Z4152 u14 14),Z539,Z539⟩,⟨(R u93 Z1293 93),(R (R Z5111 u14 14) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u102 Z1966 102),Z6839,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u127 Z3042 127),Z7724,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,Z4494,Z883,Z883⟩,⟨Z1427,Z5421,Z1427,Z1427⟩,⟨Z2249,(R (R Z7305 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1022,Z4820,Z1022,Z1022⟩,⟨(R u93 Z1580 93),Z5711,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z395,Z4006,Z395,Z395⟩,⟨(R Z1169 u24 24),(R Z4987 u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1820,Z6522,Z1820,Z1820⟩,⟨(R u102 Z2770 102),Z7533,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z562,Z4202,Z562,Z562⟩,⟨Z1335,(R Z5152 u14 14),Z1335,Z1335⟩,⟨Z2030,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2030,Z2030⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3536,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z923,(R Z4575 u120 120),Z923,Z923⟩,⟨Z1456,Z5467,Z1456,Z1456⟩,⟨(R u106 Z2283 106),(R (R Z7401 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z285,Z3799,Z285,Z285⟩,⟨Z1038,Z4863,Z1038,Z1038⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5998,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z480 u14 14),Z4071,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1190,(R Z5058 u14 14),Z1190,Z1190⟩,⟨Z1836,(R (R Z6780 u16 16) u80 80),Z1836,Z1836⟩,⟨Z2843,Z7618,Z2843,Z2843⟩⟩,⟨⟨(R Z590 u16 16),(R Z4238 u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1356,(R Z5218 u120 120),Z1356,Z1356⟩,⟨(R u102 Z2071 102),(R Z6973 u24 24),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4331,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1393,Z5271,Z1393,Z1393⟩,⟨(R (R u106 Z2185 106) u110 110),Z7089,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩⟩,⟨⟨Z159,Z3615,Z159,Z159⟩,⟨Z962,(R Z4753 u14 14),Z962,Z962⟩,⟨(R u93 Z1489 93),Z5545,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7423 u16 16) u24 24) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z331,Z3861,Z331,Z331⟩,⟨(R Z1116 u24 24),Z4926,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,Z7492,Z2628,Z2628⟩⟩,⟨⟨Z512,(R Z4135 u14 14),Z512,Z512⟩,⟨(R Z1250 u120 120),(R Z5090 u14 14),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1861,(R Z6819 u24 24),Z1861,Z1861⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7666 u24 24) u64 64),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3427,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4426,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1415,Z5358,Z1415,Z1415⟩,⟨Z2225,(R Z7203 u24 24),Z2225,Z2225⟩⟩,⟨⟨Z184,Z3649,Z184,Z184⟩,⟨Z999,Z4786,Z999,Z999⟩,⟨(R u93 Z1529 93),Z5638,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2509 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z360,Z3975,Z360,Z360⟩,⟨Z1141,Z4961,Z1141,Z1141⟩,⟨(R Z1788 u39 39),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2682 49),Z7513,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z545,(R Z4169 u14 14),Z545,Z545⟩,⟨Z1309,(R Z5121 u14 14),Z1309,Z1309⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z6848,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨(R u60 Z3054 60),Z7735,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z897,Z4515,Z897,Z897⟩,⟨(R u60 Z1431 60),Z5432,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2259 60),Z7309,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨Z1026,Z4827,Z1026,Z1026⟩,⟨(R u93 Z1590 93),(R Z5739 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z404 u80 80),Z4031,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1173 u24 24),(R Z4998 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1824,Z6606,Z1824,Z1824⟩,⟨Z2791,Z7546,Z2791,Z2791⟩⟩,⟨⟨Z567,Z4210,Z567,Z567⟩,⟨Z1342,(R (R Z5183 u14 14) u120 120),Z1342,Z1342⟩,⟨Z2050,(R (R Z6938 u16 16) u80 80),Z2050,Z2050⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3542,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z927,(R Z4679 u120 120),Z927,Z927⟩,⟨(R Z1464 u124 124),(R Z5499 u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2298 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u102 Z289 102),Z3816,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1042,(R Z4894 u120 120),Z1042,Z1042⟩,⟨Z1643,Z6058,Z1643,Z1643⟩,⟨(R u49 Z2579 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z488,Z4083,Z488,Z488⟩,⟨Z1197,(R Z5062 u14 14),Z1197,Z1197⟩,⟨Z1844,(R (R Z6784 u16 16) u80 80),Z1844,Z1844⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7637 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z595,Z4262,Z595,Z595⟩,⟨Z1360,Z5229,Z1360,Z1360⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7069 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z714,(R Z4354 u120 120),Z714,Z714⟩,⟨Z1401,(R Z5299 u120 120),Z1401,Z1401⟩,⟨Z2197,(R Z7109 u24 24),Z2197,Z2197⟩⟩,⟨⟨Z164,Z3619,Z164,Z164⟩,⟨Z979,(R Z4757 u14 14),Z979,Z979⟩,⟨(R u93 Z1494 93),(R Z5573 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2482 u110 110) u111 111),(R (R (R Z7427 u16 16) u24 24) u80 80),(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩⟩,⟨⟨(R u103 Z335 103),Z3866,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1121 u24 24),(R Z4933 u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1735 u38 38),(R (R Z6310 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u60 Z2646 60),Z7498,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z518,(R Z4142 u14 14),Z518,Z518⟩,⟨Z1254,(R Z5097 u14 14),Z1254,Z1254⟩,⟨Z1865,(R Z6823 u24 24),Z1865,Z1865⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7670 u24 24),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3439,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4446,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1419,Z5376,Z1419,Z1419⟩,⟨(R Z2236 u111 111),(R (R Z7237 u24 24) u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z188,Z3689,Z188,Z188⟩,⟨Z1009,Z4794,Z1009,Z1009⟩,⟨(R Z1552 u126 126),Z5658,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2513 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3982,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1145,Z4969,Z1145,Z1145⟩,⟨(R u103 Z1797 103),Z6378,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2720 113),Z7519,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z550,(R (R Z4174 u14 14) u120 120),Z550,Z550⟩,⟨Z1321,(R Z5132 u14 14),Z1321,Z1321⟩,⟨(R u103 Z2010 103),Z6863,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u60 Z3061 60),Z7748,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z88,Z3503,Z88,Z88⟩,⟨Z904,Z4535,Z904,Z904⟩,⟨Z1441,(R Z5439 u120 120),Z1441,Z1441⟩,⟨(R Z2264 u42 42),Z7314,(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨(R Z270 u38 38),Z3762,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1030,(R Z4834 u120 120),Z1030,Z1030⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5779 u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2532 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4051 u14 14),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1179,(R Z5008 u120 120),Z1179,Z1179⟩,⟨Z1828,Z6666,Z1828,Z1828⟩,⟨(R (R Z2812 u39 39) u63 63),Z7555,(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨Z574,Z4214,Z574,Z574⟩,⟨Z1347,(R Z5204 u120 120),Z1347,Z1347⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z6943 u16 16) u80 80),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z933,Z4734,Z933,Z933⟩,⟨(R u29 Z1470 29),Z5515,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2308 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u102 Z293 102),Z3823,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u29 Z1057 29),(R Z4907 u14 14),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1653 u80 80),Z6114,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2590 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4106 u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1228,(R (R Z5069 u14 14) u120 120),Z1228,Z1228⟩,⟨Z1848,(R (R Z6788 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u49 Z2908 49),(R Z7643 u24 24),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z605,Z4294,Z605,Z605⟩,⟨Z1374,Z5236,Z1374,Z1374⟩,⟨(R u106 Z2164 106),(R (R Z7074 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z722 u110 110),Z4382,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1407,Z5322,Z1407,Z1407⟩,⟨Z2210,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2210,Z2210⟩⟩,⟨⟨Z172,Z3635,Z172,Z172⟩,⟨Z986,(R (R Z4764 u14 14) u120 120),Z986,Z986⟩,⟨(R u29 Z1501 29),Z5593,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3875,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1127,Z4942,Z1127,Z1127⟩,⟨(R u102 Z1750 102),(R (R Z6322 u16 16) u80 80),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2664,(R Z7502 u24 24),Z2664,Z2664⟩⟩,⟨⟨Z531,(R Z4147 u14 14),Z531,Z531⟩,⟨(R u93 Z1281 93),(R Z5104 u14 14),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1869,(R Z6827 u24 24),Z1869,Z1869⟩,⟨(R u60 Z3007 60),Z7713,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4454 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u60 Z1423 60),(R Z5408 u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2241 u111 111),(R (R Z7296 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z192,Z3718,Z192,Z192⟩,⟨Z1018,Z4807,Z1018,Z1018⟩,⟨(R u29 Z1556 29),(R Z5668 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z385,Z3994,Z385,Z385⟩,⟨Z1160,Z4980,Z1160,Z1160⟩,⟨(R u103 Z1810 103),Z6494,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u62 Z2743 62),Z7524,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z557,Z4191,Z557,Z557⟩,⟨Z1328,(R Z5142 u14 14),Z1328,Z1328⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),Z6903,(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,⟨(R u60 Z3068 60),(R Z7847 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z908,(R Z4540 u120 120),Z908,Z908⟩,⟨Z1447,(R Z5450 u120 120),Z1447,Z1447⟩,⟨Z2275,(R Z7336 u24 24),Z2275,Z2275⟩⟩,⟨⟨(R u102 Z277 102),Z3773,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1034,Z4853,Z1034,Z1034⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5970 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4056,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1183,Z5042,Z1183,Z1183⟩,⟨Z1832,(R Z6736 u24 24),Z1832,Z1832⟩,⟨(R u127 Z2831 127),(R Z7571 u24 24),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z581,Z4231,Z581,Z581⟩,⟨Z1352,Z5211,Z1352,Z1352⟩,⟨(R u103 Z2063 103),Z6949,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z944,Z4738,Z944,Z944⟩,⟨(R u29 Z1475 29),Z5522,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7414 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z308,Z3829,Z308,Z308⟩,⟨(R u93 Z1082 93),(R Z4911 u14 14),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1657 u80 80),(R (R Z6173 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2604 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z499,(R Z4124 u14 14),Z499,Z499⟩,⟨Z1233,(R Z5076 u14 14),Z1233,Z1233⟩,⟨Z1852,Z6793,Z1852,Z1852⟩,⟨(R u113 Z2928 113),(R (R Z7651 u24 24) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4314,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1382,(R Z5243 u120 120),Z1382,Z1382⟩,⟨(R u106 Z2171 106),(R (R Z7079 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4326,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1389,Z5262,Z1389,Z1389⟩,⟨(R u106 Z2182 106),Z7084,(R u106 Z2182 106),(R u106 Z2182 106)⟩⟩,⟨⟨Z148,Z3596,Z148,Z148⟩,⟨Z958,(R Z4747 u120 120),Z958,Z958⟩,⟨(R u93 Z1485 93),Z5536,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2446,(R (R Z7420 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z328,Z3858,Z328,Z328⟩,⟨Z1102,Z4922,Z1102,Z1102⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6294 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),(R Z7489 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4131 u14 14),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1244,(R (R Z5084 u14 14) u120 120),Z1244,Z1244⟩,⟨Z1858,Z6812,Z1858,Z1858⟩,⟨(R u60 Z2950 60),(R Z7658 u24 24),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z748 u16 16),Z4404,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1412,Z5347,Z1412,Z1412⟩,⟨Z2217,(R (R Z7199 u16 16) u80 80),Z2217,Z2217⟩⟩,⟨⟨Z179,Z3644,Z179,Z179⟩,⟨Z993,Z4778,Z993,Z993⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5611,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2506 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,⟨Z1135,Z4955,Z1135,Z1135⟩,⟨(R u102 Z1757 102),(R (R Z6338 u16 16) u80 80),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2678 u124 124),(R Z7509 u24 24),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z541,(R Z4166 u14 14),Z541,Z541⟩,⟨(R u93 Z1299 93),(R Z5115 u14 14),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u102 Z1969 102),Z6840,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z3043 127),(R Z7726 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z894,Z4495,Z894,Z894⟩,⟨(R u60 Z1428 60),Z5425,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2250 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,Z4821,Z1023,Z1023⟩,⟨(R u93 Z1581 93),Z5712,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z398,Z4007,Z398,Z398⟩,⟨(R Z1170 u24 24),Z4991,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1821,Z6542,Z1821,Z1821⟩,⟨(R u102 Z2779 102),Z7535,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z563,Z4203,Z563,Z563⟩,⟨Z1336,(R (R Z5153 u14 14) u120 120),Z1336,Z1336⟩,⟨Z2047,(R (R Z6935 u16 16) u80 80),Z2047,Z2047⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3538,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z924,(R Z4576 u120 120),Z924,Z924⟩,⟨(R Z1461 u124 124),Z5468,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2286,(R (R Z7402 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨(R u102 Z286 102),Z3800,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1039,(R Z4864 u120 120),Z1039,Z1039⟩,⟨Z1637,Z6006,Z1637,Z1637⟩,⟨(R u113 Z2558 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4078,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1193,(R Z5059 u14 14),Z1193,Z1193⟩,⟨Z1837,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1837,Z1837⟩,⟨Z2846,(R Z7622 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R Z591 u16 16),(R Z4239 u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1357,Z5222,Z1357,Z1357⟩,⟨Z2074,(R (R Z7053 u16 16) u80 80),Z2074,Z2074⟩,(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4346,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1394,Z5272,Z1394,Z1394⟩,⟨(R (R u106 Z2187 106) u110 110),Z7092,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩⟩,⟨⟨Z160,Z3616,Z160,Z160⟩,⟨Z967,(R Z4754 u14 14),Z967,Z967⟩,⟨(R u93 Z1490 93),Z5546,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7424 u16 16) u24 24) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z332,Z3862,Z332,Z332⟩,⟨(R Z1117 u24 24),Z4927,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1712,(R (R Z6305 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u60 Z2633 60),Z7494,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z513,(R Z4136 u14 14),Z513,Z513⟩,⟨(R Z1251 u120 120),(R Z5091 u14 14),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1862,(R Z6820 u24 24),Z1862,Z1862⟩,⟨(R u60 Z2961 60),(R Z7667 u24 24),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4427,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1416,(R Z5359 u120 120),Z1416,Z1416⟩,⟨Z2229,Z7205,Z2229,Z2229⟩⟩,⟨⟨Z185,Z3651,Z185,Z185⟩,⟨Z1003,Z4787,Z1003,Z1003⟩,⟨(R u93 Z1531 93),(R Z5639 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z366,(R Z3978 u14 14),Z366,Z366⟩,⟨Z1142,(R Z4962 u120 120),Z1142,Z1142⟩,⟨Z1789,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1789,Z1789⟩,⟨(R Z2705 u61 61),Z7515,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z546,(R Z4170 u14 14),Z546,Z546⟩,⟨Z1311,(R Z5122 u14 14),Z1311,Z1311⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z6850,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u60 Z3055 60),Z7741,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z898,Z4516,Z898,Z898⟩,⟨(R u60 Z1432 60),Z5433,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2260,Z7310,Z2260,Z2260⟩⟩,⟨⟨Z250,Z3759,Z250,Z250⟩,⟨Z1027,Z4828,Z1027,Z1027⟩,⟨(R u93 Z1591 93),(R Z5743 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4034 u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1175,Z5002,Z1175,Z1175⟩,⟨Z1825,Z6630,Z1825,Z1825⟩,⟨Z2794,Z7548,Z2794,Z2794⟩⟩,⟨⟨Z568,Z4211,Z568,Z568⟩,⟨Z1343,Z5193,Z1343,Z1343⟩,⟨(R (R Z2052 u38 38) u39 39),(R (R Z6939 u16 16) u80 80),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z930,(R Z4694 u120 120),Z930,Z930⟩,⟨(R Z1465 u124 124),Z5509,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2299 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z290,Z3818,Z290,Z290⟩,⟨(R u29 Z1044 29),(R Z4904 u14 14),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1645,Z6070,Z1645,Z1645⟩,⟨(R u49 Z2587 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4099,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1198,(R Z5063 u14 14),Z1198,Z1198⟩,⟨Z1845,(R (R Z6785 u16 16) u80 80),Z1845,Z1845⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7638 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z599,Z4266,Z599,Z599⟩,⟨Z1368,Z5230,Z1368,Z1368⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4370,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1402,(R Z5303 u120 120),Z1402,Z1402⟩,⟨Z2198,(R Z7111 u24 24),Z2198,Z2198⟩⟩,⟨⟨Z165,Z3620,Z165,Z165⟩,⟨Z983,(R Z4758 u14 14),Z983,Z983⟩,⟨(R u93 Z1496 93),(R Z5577 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z7428 u16 16) u24 24) u80 80),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩⟩,⟨⟨(R u103 Z336 103),Z3868,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1122,Z4937,Z1122,Z1122⟩,⟨(R Z1736 u42 42),(R (R Z6314 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2647,Z7499,Z2647,Z2647⟩⟩,⟨⟨Z519,(R Z4143 u14 14),Z519,Z519⟩,⟨(R u29 Z1255 29),(R (R Z5098 u14 14) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1866,(R Z6824 u24 24),Z1866,Z1866⟩,⟨Z2999,(R Z7679 u24 24),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4447,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u60 Z1420 60),Z5377,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2237 u111 111),(R (R Z7293 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z189,Z3690,Z189,Z189⟩,⟨(R Z1015 u24 24),(R Z4795 u120 120),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1553,(R Z5659 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2514 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3983,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1146,Z4973,Z1146,Z1146⟩,⟨(R u103 Z1798 103),Z6406,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2731 u101 101) u125 125),Z7520,(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z551,(R (R Z4175 u14 14) u120 120),Z551,Z551⟩,⟨Z1322,(R Z5133 u14 14),Z1322,Z1322⟩,⟨(R u103 Z2013 103),Z6869,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u60 Z3062 60),Z7770,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3505,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z905,Z4536,Z905,Z905⟩,⟨Z1442,Z5444,Z1442,Z1442⟩,⟨(R u106 Z2269 106),Z7316,(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z3763,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨Z1031,Z4844,Z1031,Z1031⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5853 u120 120),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2549 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4052 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1180,Z5015,Z1180,Z1180⟩,⟨Z1829,(R (R Z6716 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z7556 u64 64),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z575,Z4215,Z575,Z575⟩,⟨Z1348,Z5208,Z1348,Z1348⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R Z6944 u16 16) u80 80),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z934,Z4735,Z934,Z934⟩,⟨(R u29 Z1471 29),Z5516,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z294,Z3825,Z294,Z294⟩,⟨(R u93 Z1070 93),(R Z4908 u14 14),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1654,Z6126,Z1654,Z1654⟩,⟨(R u49 Z2591 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z496,(R Z4107 u120 120),Z496,Z496⟩,⟨Z1229,(R Z5073 u14 14),Z1229,Z1229⟩,⟨Z1849,(R (R Z6790 u16 16) u80 80),Z1849,Z1849⟩,⟨(R Z2916 u61 61),(R Z7644 u24 24),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z606,Z4295,Z606,Z606⟩,⟨Z1375,Z5237,Z1375,Z1375⟩,⟨(R u106 Z2165 106),(R (R Z7075 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z724,Z4384,Z724,Z724⟩,⟨Z1408,Z5327,Z1408,Z1408⟩,⟨Z2211,(R (R Z7191 u16 16) u80 80),Z2211,Z2211⟩⟩,⟨⟨Z173,Z3637,Z173,Z173⟩,⟨Z988,Z4769,Z988,Z988⟩,⟨(R u29 Z1502 29),(R Z5594 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2491 49),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3876,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1131,Z4947,Z1131,Z1131⟩,⟨(R u102 Z1751 102),(R (R Z6326 u16 16) u80 80),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2670,(R Z7503 u24 24),Z2670,Z2670⟩⟩,⟨⟨Z533,(R Z4148 u14 14),Z533,Z533⟩,⟨(R u93 Z1286 93),(R Z5105 u14 14),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1870,(R (R Z6828 u24 24) u64 64),Z1870,Z1870⟩,⟨(R u60 Z3009 60),Z7718,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4455 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1424,Z5418,Z1424,Z1424⟩,⟨Z2242,(R (R Z7298 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨Z193,Z3719,Z193,Z193⟩,⟨Z1019,Z4808,Z1019,Z1019⟩,⟨(R u29 Z1564 29),Z5693,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z389,Z3998,Z389,Z389⟩,⟨Z1161,Z4981,Z1161,Z1161⟩,⟨Z1815,Z6506,Z1815,Z1815⟩,⟨(R u62 Z2745 62),Z7528,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z559,Z4194,Z559,Z559⟩,⟨Z1329,(R Z5143 u14 14),Z1329,Z1329⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),Z6907,(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3527,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z920,Z4567,Z920,Z920⟩,⟨Z1450,Z5454,Z1450,Z1450⟩,⟨Z2277,(R (R Z7398 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨(R u102 Z282 102),Z3774,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1035,Z4854,Z1035,Z1035⟩,⟨(R (R Z1629 u16 16) u64 64),Z5974,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4058,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1184,(R Z5043 u120 120),Z1184,Z1184⟩,⟨Z1833,(R (R Z6749 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u103 Z2832 103),(R Z7572 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z585,Z4232,Z585,Z585⟩,⟨Z1353,Z5212,Z1353,Z1353⟩,⟨(R u103 Z2065 103),Z6950,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨Z139,Z3591,Z139,Z139⟩,⟨Z945,Z4739,Z945,Z945⟩,⟨(R u29 Z1477 29),Z5526,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R (R Z7415 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z314,Z3830,Z314,Z314⟩,⟨(R u93 Z1083 93),(R Z4915 u14 14),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1658 u80 80),Z6190,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2605 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4126 u14 14),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1235,(R Z5077 u14 14),Z1235,Z1235⟩,⟨Z1853,Z6795,Z1853,Z1853⟩,⟨(R u113 Z2933 113),(R Z7652 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4315,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1383,Z5248,Z1383,Z1383⟩,⟨(R u106 Z2172 106),(R (R Z7080 u16 16) u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4327,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1390,Z5263,Z1390,Z1390⟩,⟨(R (R u106 Z2183 106) u110 110),Z7086,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩⟩,⟨⟨Z152,Z3613,Z152,Z152⟩,⟨Z959,(R Z4751 u14 14),Z959,Z959⟩,⟨(R u93 Z1486 93),Z5537,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2456 u64 64),(R (R Z7421 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z329,Z3859,Z329,Z329⟩,⟨Z1113,Z4923,Z1113,Z1113⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6298 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),Z7490,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4132 u14 14),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1248,(R Z5088 u14 14),Z1248,Z1248⟩,⟨Z1859,Z6813,Z1859,Z1859⟩,⟨(R u62 Z2953 62),(R (R Z7659 u24 24) u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z750,(R Z4406 u120 120),Z750,Z750⟩,⟨Z1413,(R Z5348 u120 120),Z1413,Z1413⟩,⟨Z2223,(R (R Z7200 u16 16) u80 80),Z2223,Z2223⟩⟩,⟨⟨Z181,Z3645,Z181,Z181⟩,⟨Z997,Z4779,Z997,Z997⟩,⟨(R u93 Z1527 93),Z5612,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z354,(R Z3903 u14 14),Z354,Z354⟩,⟨Z1136,Z4956,Z1136,Z1136⟩,⟨Z1765,(R (R Z6341 u16 16) u80 80),Z1765,Z1765⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7510 u24 24),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z543,(R Z4167 u14 14),Z543,Z543⟩,⟨Z1304,(R Z5116 u14 14),Z1304,Z1304⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z6841,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R u127 Z3044 127),(R Z7731 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z895,Z4496,Z895,Z895⟩,⟨(R u60 Z1429 60),Z5426,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2251,Z7307,Z2251,Z2251⟩⟩,⟨⟨(R u65 Z232 65),Z3741,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1024,(R Z4822 u120 120),Z1024,Z1024⟩,⟨(R u93 Z1582 93),(R Z5713 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4008,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1171 u24 24),Z4992,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1822,Z6546,Z1822,Z1822⟩,⟨(R (R Z2782 u120 120) u126 126),Z7537,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z564,Z4206,Z564,Z564⟩,⟨Z1337,(R Z5178 u14 14),Z1337,Z1337⟩,⟨Z2048,(R (R Z6936 u16 16) u80 80),Z2048,Z2048⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3539,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z925,Z4674,Z925,Z925⟩,⟨(R Z1462 u124 124),Z5494,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2293 u124 124),(R (R Z7403 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z287,Z3806,Z287,Z287⟩,⟨Z1040,Z4889,Z1040,Z1040⟩,⟨Z1639,Z6030,Z1639,Z1639⟩,⟨(R u49 Z2576 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4079,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1195,(R Z5060 u14 14),Z1195,Z1195⟩,⟨Z1838,(R (R Z6782 u16 16) u80 80),Z1838,Z1838⟩,⟨Z2852,(R Z7635 u24 24),Z2852,Z2852⟩⟩,⟨⟨Z593,Z4254,Z593,Z593⟩,⟨Z1358,Z5224,Z1358,Z1358⟩,⟨Z2083,Z7054,Z2083,Z2083⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4350,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1395,(R Z5273 u120 120),Z1395,Z1395⟩,⟨(R (R u106 Z2188 106) u110 110),Z7093,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩⟩,⟨⟨Z162,Z3617,Z162,Z162⟩,⟨Z969,(R Z4755 u14 14),Z969,Z969⟩,⟨(R u93 Z1491 93),(R Z5547 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z7425 u16 16) u24 24) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z333 103),Z3863,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1118 u24 24),Z4931,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z6306 u16 16) u80 80),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u60 Z2637 60),Z7495,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z516,(R Z4138 u14 14),Z516,Z516⟩,⟨(R Z1252 u120 120),(R Z5092 u14 14),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1863,(R Z6821 u24 24),Z1863,Z1863⟩,⟨(R u106 Z2982 106),(R Z7668 u24 24),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4430,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u60 Z1417 60),Z5363,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2230,Z7208,Z2230,Z2230⟩⟩,⟨⟨Z186,Z3653,Z186,Z186⟩,⟨Z1004,Z4789,Z1004,Z1004⟩,⟨(R u93 Z1532 93),(R Z5643 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3979 u14 14),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1143,Z4966,Z1143,Z1143⟩,⟨(R Z1791 u39 39),Z6350,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2708 113),Z7516,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z547,(R Z4171 u14 14),Z547,Z547⟩,⟨Z1315,(R (R Z5123 u14 14) u120 120),Z1315,Z1315⟩,⟨(R (R u102 Z1976 102) u110 110),Z6856,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u60 Z3056 60),Z7742,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z900,Z4531,Z900,Z900⟩,⟨(R u60 Z1433 60),Z5437,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2261 60),Z7311,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z259,Z3760,Z259,Z259⟩,⟨Z1028,Z4832,Z1028,Z1028⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5774,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2530 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z406,(R Z4035 u120 120),Z406,Z406⟩,⟨Z1177,Z5006,Z1177,Z1177⟩,⟨Z1826,Z6658,Z1826,Z1826⟩,⟨(R (R Z2808 u39 39) u63 63),Z7550,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z569,Z4212,Z569,Z569⟩,⟨Z1344,Z5198,Z1344,Z1344⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z6940 u16 16) u80 80),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z931,(R Z4695 u120 120),Z931,Z931⟩,⟨(R u29 Z1468 29),Z5510,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2301 45),(R (R Z7407 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u102 Z291 102),Z3820,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u29 Z1050 29),(R Z4905 u14 14),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1647,Z6078,Z1647,Z1647⟩,⟨(R u49 Z2588 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z491,Z4100,Z491,Z491⟩,⟨Z1199,(R Z5067 u14 14),Z1199,Z1199⟩,⟨Z1846,(R (R Z6786 u16 16) u80 80),Z1846,Z1846⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7640 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z600,Z4270,Z600,Z600⟩,⟨Z1369,(R Z5231 u120 120),Z1369,Z1369⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7071 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4374,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1404,Z5314,Z1404,Z1404⟩,⟨Z2199,(R (R Z7173 u16 16) u80 80),Z2199,Z2199⟩⟩,⟨⟨Z166,Z3632,Z166,Z166⟩,⟨Z984,(R Z4762 u14 14),Z984,Z984⟩,⟨(R (R u93 Z1499 93) u125 125),Z5587,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z7429 u16 16) u24 24) u80 80),(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩⟩,⟨⟨Z340,Z3873,Z340,Z340⟩,⟨Z1124,Z4938,Z1124,Z1124⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6318 u16 16) u80 80),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u60 Z2648 60),(R Z7500 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z522,(R Z4144 u14 14),Z522,Z522⟩,⟨(R u29 Z1260 29),(R Z5102 u14 14),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1867,(R Z6825 u24 24),Z1867,Z1867⟩,⟨(R u60 Z3002 60),(R (R Z7681 u24 24) u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4450,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1421,(R Z5378 u120 120),Z1421,Z1421⟩,⟨(R Z2238 u111 111),(R (R Z7294 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z190,Z3691,Z190,Z190⟩,⟨Z1016,Z4799,Z1016,Z1016⟩,⟨(R u29 Z1554 29),Z5666,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z380,Z3986,Z380,Z380⟩,⟨Z1147,Z4974,Z1147,Z1147⟩,⟨(R u103 Z1808 103),Z6426,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2734,(R Z7521 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z555,(R (R Z4176 u14 14) u120 120),Z555,Z555⟩,⟨Z1323,(R (R Z5134 u14 14) u120 120),Z1323,Z1323⟩,⟨(R u103 Z2022 103),(R (R Z6886 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z3066 60),Z7797,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3506,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z906,(R Z4538 u120 120),Z906,Z906⟩,⟨Z1444,Z5448,Z1444,Z1444⟩,⟨(R u106 Z2270 106),Z7318,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z275,Z3764,Z275,Z275⟩,⟨Z1032,(R Z4845 u120 120),Z1032,Z1032⟩,⟨Z1606,Z5954,Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4054,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1181,Z5016,Z1181,Z1181⟩,⟨Z1830,(R Z6719 u24 24),Z1830,Z1830⟩,⟨(R u103 Z2829 103),(R Z7567 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z579,Z4216,Z579,Z579⟩,⟨Z1349,Z5209,Z1349,Z1349⟩,⟨(R u103 (R u102 Z2060 102) 103),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z936,Z4736,Z936,Z936⟩,⟨(R u29 Z1473 29),(R Z5517 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z300,Z3826,Z300,Z300⟩,⟨(R u93 Z1076 93),(R Z4909 u14 14),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1655 u80 80),Z6138,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2602 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z497,(R Z4122 u14 14),Z497,Z497⟩,⟨Z1230,(R Z5074 u14 14),Z1230,Z1230⟩,⟨Z1850,(R (R Z6791 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2921 113),(R Z7645 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z611,Z4296,Z611,Z611⟩,⟨Z1380,Z5241,Z1380,Z1380⟩,⟨(R u106 Z2166 106),(R (R Z7076 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3397,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z745 u16 16),Z4398,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1409,Z5330,Z1409,Z1409⟩,⟨Z2212,(R (R Z7194 u16 16) u80 80),Z2212,Z2212⟩⟩,⟨⟨Z175,Z3639,Z175,Z175⟩,⟨Z989,Z4770,Z989,Z989⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5602,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2494 49),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3877,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1132,(R Z4948 u120 120),Z1132,Z1132⟩,⟨(R u106 Z1752 106),(R (R Z6330 u16 16) u80 80),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7505 u24 24),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z534,(R Z4150 u14 14),Z534,Z534⟩,⟨(R u93 Z1287 93),(R Z5109 u14 14),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z1962 102),Z6833,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z3037 127),Z7720,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4471,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1425,Z5419,Z1425,Z1425⟩,⟨Z2247,(R (R Z7299 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨Z194,Z3724,Z194,Z194⟩,⟨Z1020,Z4813,Z1020,Z1020⟩,⟨(R u29 Z1565 29),(R Z5694 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z391,Z3999,Z391,Z391⟩,⟨Z1166,Z4985,Z1166,Z1166⟩,⟨Z1818,Z6510,Z1818,Z1818⟩,⟨(R u62 Z2749 62),Z7529,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z560,Z4195,Z560,Z560⟩,⟨Z1330,(R (R Z5144 u14 14) u120 120),Z1330,Z1330⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6932 u16 16) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z921,Z4568,Z921,Z921⟩,⟨Z1451,Z5458,Z1451,Z1451⟩,⟨(R u106 Z2279 106),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨(R u102 Z283 102),Z3793,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1036,(R Z4855 u120 120),Z1036,Z1036⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5978,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z455,Z4062,Z455,Z455⟩,⟨Z1186,(R Z5047 u120 120),Z1186,Z1186⟩,⟨Z1834,(R (R Z6764 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7582,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R Z586 u16 16),Z4234,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1354,Z5216,Z1354,Z1354⟩,⟨(R u102 Z2067 102),Z6952,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨Z141,Z3593,Z141,Z141⟩,⟨Z953,Z4741,Z953,Z953⟩,⟨(R u29 Z1478 29),Z5527,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2386 45),(R (R Z7416 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z317,Z3832,Z317,Z317⟩,⟨Z1091,(R Z4916 u14 14),Z1091,Z1091⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6234 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4127 u14 14),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1238,(R Z5078 u14 14),Z1238,Z1238⟩,⟨Z1854,Z6800,Z1854,Z1854⟩,⟨(R u113 Z2934 113),(R Z7653 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z615,Z4318,Z615,Z615⟩,⟨Z1384,Z5253,Z1384,Z1384⟩,⟨(R u106 Z2176 106),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4330,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1391,(R Z5264 u120 120),Z1391,Z1391⟩,⟨(R (R u106 Z2184 106) u110 110),Z7088,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩⟩,⟨⟨Z158,Z3614,Z158,Z158⟩,⟨Z960,(R Z4752 u14 14),Z960,Z960⟩,⟨(R u93 Z1487 93),(R Z5538 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z330 103),Z3860,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1114,Z4924,Z1114,Z1114⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),Z7491,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z506,(R Z4134 u14 14),Z506,Z506⟩,⟨(R Z1249 u120 120),(R Z5089 u14 14),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1860,(R Z6818 u24 24),Z1860,Z1860⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z7660 u24 24),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩⟩,⟨⟨⟨Z35,Z3424,Z35,Z35⟩,⟨(R Z771 u80 80),Z4422,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1414,Z5353,Z1414,Z1414⟩,⟨Z2224,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2224,Z2224⟩⟩,⟨⟨Z182,Z3647,Z182,Z182⟩,⟨Z998,(R Z4780 u120 120),Z998,Z998⟩,⟨(R u93 Z1528 93),(R Z5613 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z357,Z3974,Z357,Z357⟩,⟨Z1137,Z4960,Z1137,Z1137⟩,⟨(R Z1787 u39 39),(R (R Z6342 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7511 u24 24) u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z544,(R Z4168 u14 14),Z544,Z544⟩,⟨Z1307,(R Z5117 u14 14),Z1307,Z1307⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z6842,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨(R Z3049 u124 124),Z7733,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z896,(R Z4498 u120 120),Z896,Z896⟩,⟨Z1430,Z5431,Z1430,Z1430⟩,⟨(R u60 Z2252 60),(R Z7308 u24 24),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R Z244 u101 101),Z3756,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1025,Z4826,Z1025,Z1025⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5738,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2526 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z403 u80 80),Z4025,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1172 u24 24),Z4997,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1823,Z6578,Z1823,Z1823⟩,⟨Z2787,(R Z7538 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z565,Z4207,Z565,Z565⟩,⟨Z1341,(R (R Z5179 u14 14) u120 120),Z1341,Z1341⟩,⟨Z2049,(R (R Z6937 u16 16) u80 80),Z2049,Z2049⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3540,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z926,Z4675,Z926,Z926⟩,⟨(R Z1463 u124 124),(R Z5495 u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2297 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u102 Z288 102),Z3813,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1041,(R Z4890 u120 120),Z1041,Z1041⟩,⟨Z1641,(R (R Z6042 u16 16) u80 80),Z1641,Z1641⟩,⟨(R u49 Z2578 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z486,Z4080,Z486,Z486⟩,⟨Z1196,(R Z5061 u14 14),Z1196,Z1196⟩,⟨Z1839,(R (R Z6783 u16 16) u80 80),Z1839,Z1839⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7636 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z594,Z4258,Z594,Z594⟩,⟨Z1359,Z5225,Z1359,Z1359⟩,⟨(R u45 Z2096 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4351,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1396,Z5298,Z1396,Z1396⟩,⟨Z2189,(R Z7108 u24 24),Z2189,Z2189⟩⟩,⟨⟨Z163,Z3618,Z163,Z163⟩,⟨Z970,(R Z4756 u14 14),Z970,Z970⟩,⟨(R u93 Z1493 93),Z5572,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2478,(R (R (R Z7426 u16 16) u24 24) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z334,Z3864,Z334,Z334⟩,⟨(R Z1119 u24 24),Z4932,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z6309 u16 16) u80 80),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u60 Z2645 60),Z7497,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z517,(R Z4139 u14 14),Z517,Z517⟩,⟨(R Z1253 u120 120),(R Z5096 u14 14),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1864,(R Z6822 u24 24),Z1864,Z1864⟩,⟨(R u106 Z2992 106),(R Z7669 u24 24),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z830,Z4431,Z830,Z830⟩,⟨Z1418,Z5368,Z1418,Z1418⟩,⟨Z2235,Z7209,Z2235,Z2235⟩⟩,⟨⟨Z187,Z3656,Z187,Z187⟩,⟨Z1005,Z4793,Z1005,Z1005⟩,⟨(R u93 Z1534 93),Z5653,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z3980 u14 14),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1144,Z4968,Z1144,Z1144⟩,⟨(R u103 Z1796 103),Z6358,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2714 113),Z7518,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z548,(R Z4172 u14 14),Z548,Z548⟩,⟨Z1316,(R Z5128 u14 14),Z1316,Z1316⟩,⟨(R u103 Z2009 103),Z6857,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u60 Z3060 60),Z7745,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨Z87,Z3501,Z87,Z87⟩,⟨Z901,Z4534,Z901,Z901⟩,⟨Z1440,Z5438,Z1440,Z1440⟩,⟨(R u60 Z2262 60),Z7313,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3761,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1029,Z4833,Z1029,Z1029⟩,⟨(R u93 Z1593 93),(R Z5775 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4050 u14 14),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1178,Z5007,Z1178,Z1178⟩,⟨Z1827,Z6662,Z1827,Z1827⟩,⟨(R Z2810 u39 39),(R Z7551 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z573,Z4213,Z573,Z573⟩,⟨Z1346,Z5203,Z1346,Z1346⟩,⟨(R Z2055 u39 39),(R (R Z6941 u16 16) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z932,(R Z4733 u14 14),Z932,Z932⟩,⟨(R u29 Z1469 29),Z5511,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2305 45),(R (R Z7408 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u102 Z292 102),Z3821,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u29 Z1051 29),(R Z4906 u14 14),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1650,(R (R Z6110 u16 16) u80 80),Z1650,Z1650⟩,⟨(R u49 Z2589 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u106 Z492 106),Z4103,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1200,(R Z5068 u14 14),Z1200,Z1200⟩,⟨Z1847,(R (R Z6787 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u49 Z2902 49),(R (R Z7642 u24 24) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z601,Z4274,Z601,Z601⟩,⟨Z1370,Z5235,Z1370,Z1370⟩,⟨(R u109 Z2122 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3392,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4378,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1406,Z5321,Z1406,Z1406⟩,⟨Z2209,(R (R Z7188 u16 16) u80 80),Z2209,Z2209⟩⟩,⟨⟨Z167,Z3633,Z167,Z167⟩,⟨Z985,(R Z4763 u14 14),Z985,Z985⟩,⟨Z1500,Z5588,Z1500,Z1500⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z7430 u16 16) u24 24) u80 80),(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩⟩,⟨⟨(R u103 Z341 103),Z3874,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1125,Z4939,Z1125,Z1125⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z6321 u16 16) u80 80),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2651,(R Z7501 u24 24),Z2651,Z2651⟩⟩,⟨⟨Z524,(R Z4146 u14 14),Z524,Z524⟩,⟨(R u29 Z1267 29),(R Z5103 u14 14),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1868,(R Z6826 u24 24),Z1868,Z1868⟩,⟨(R u60 Z3003 60),(R (R Z7686 u24 24) u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4451,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u60 Z1422 60),Z5403,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2240 u111 111),(R (R (R Z7295 u16 16) u24 24) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z191,Z3716,Z191,Z191⟩,⟨Z1017,Z4800,Z1017,Z1017⟩,⟨(R u29 Z1555 29),Z5667,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z382,Z3990,Z382,Z382⟩,⟨Z1148,(R Z4975 u120 120),Z1148,Z1148⟩,⟨(R u103 Z1809 103),(R Z6454 u24 24),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 Z2736 62),Z7522,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z556,Z4190,Z556,Z556⟩,⟨Z1327,(R Z5138 u14 14),Z1327,Z1327⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R Z6902 u16 16) u80 80),(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,⟨(R u60 Z3067 60),Z7824,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z907,(R Z4539 u120 120),Z907,Z907⟩,⟨Z1445,Z5449,Z1445,Z1445⟩,⟨(R u106 Z2272 106),(R Z7319 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z276,Z3765,Z276,Z276⟩,⟨Z1033,Z4849,Z1033,Z1033⟩,⟨(R (R Z1627 u16 16) u24 24),Z5958,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2551 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4055,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1182,(R Z5017 u120 120),Z1182,Z1182⟩,⟨Z1831,(R (R Z6733 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z7569 u24 24),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z580,Z4230,Z580,Z580⟩,⟨Z1351,Z5210,Z1351,Z1351⟩,⟨(R u103 Z2061 103),Z6946,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z941,Z4737,Z941,Z941⟩,⟨(R u29 Z1474 29),Z5521,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R (R u109 (R Z2328 u101 101) 109) u110 110) u111 111) u125 125),(R (R Z7412 u16 16) u80 80),(R (R (R (R u109 (R Z2328 u101 101) 109) u110 110) u111 111) u125 125),(R (R (R (R u109 (R Z2328 u101 101) 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨Z302,Z3827,Z302,Z302⟩,⟨(R u93 Z1077 93),(R Z4910 u14 14),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1656 u80 80),Z6146,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2603 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4123 u14 14),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1232,(R Z5075 u14 14),Z1232,Z1232⟩,⟨Z1851,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1851,Z1851⟩,⟨(R u113 Z2927 113),(R Z7647 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4298 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1381,Z5242,Z1381,Z1381⟩,⟨(R u106 Z2170 106),(R (R Z7077 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3399,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z746 u16 16),Z4402,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1410,Z5335,Z1410,Z1410⟩,⟨Z2214,(R (R Z7195 u16 16) u80 80),Z2214,Z2214⟩⟩,⟨⟨Z177,Z3641,Z177,Z177⟩,⟨Z991,Z4771,Z991,Z991⟩,⟨(R u29 Z1505 29),Z5603,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2497 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3878,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1133,Z4952,Z1133,Z1133⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z6334 u16 16) u80 80),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7506 u24 24),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z536,(R Z4151 u14 14),Z536,Z536⟩,⟨(R u93 Z1292 93),(R Z5110 u14 14),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 Z1963 102),Z6834,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z3038 127),(R Z7722 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4472,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u60 Z1426 60),Z5420,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2248 60),(R (R Z7300 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3729,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1021,Z4814,Z1021,Z1021⟩,⟨(R u29 Z1567 29),(R Z5698 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z392,Z4002,Z392,Z392⟩,⟨Z1167,Z4986,Z1167,Z1167⟩,⟨Z1819,Z6518,Z1819,Z1819⟩,⟨(R Z2757 u38 38),Z7532,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z561,Z4198,Z561,Z561⟩,⟨Z1333,(R Z5151 u14 14),Z1333,Z1333⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R Z6933 u16 16) u80 80),(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3531,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z922,(R Z4574 u120 120),Z922,Z922⟩,⟨Z1453,Z5459,Z1453,Z1453⟩,⟨(R u106 Z2281 106),(R (R Z7400 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z284,Z3794,Z284,Z284⟩,⟨Z1037,Z4862,Z1037,Z1037⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5986,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z4070,Z459,Z459⟩,⟨Z1187,(R Z5057 u14 14),Z1187,Z1187⟩,⟨Z1835,(R (R Z6779 u16 16) u80 80),Z1835,Z1835⟩,⟨Z2841,Z7583,Z2841,Z2841⟩⟩,⟨⟨(R Z588 u16 16),Z4235,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1355,Z5217,Z1355,Z1355⟩,⟨(R u102 Z2069 102),Z6953,(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨Z146,Z3594,Z146,Z146⟩,⟨Z954,Z4745,Z954,Z954⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5528 u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2395 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3837,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1095,(R (R Z4917 u14 14) u120 120),Z1095,Z1095⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6238,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z502,(R Z4128 u14 14),Z502,Z502⟩,⟨Z1239,(R Z5082 u14 14),Z1239,Z1239⟩,⟨Z1856,(R Z6806 u24 24),Z1856,Z1856⟩,⟨Z2946,(R Z7655 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R Z616 u80 80),Z4319,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1385,(R Z5254 u120 120),Z1385,Z1385⟩,⟨(R u106 Z2177 106),Z7082,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33252 ok33252)
