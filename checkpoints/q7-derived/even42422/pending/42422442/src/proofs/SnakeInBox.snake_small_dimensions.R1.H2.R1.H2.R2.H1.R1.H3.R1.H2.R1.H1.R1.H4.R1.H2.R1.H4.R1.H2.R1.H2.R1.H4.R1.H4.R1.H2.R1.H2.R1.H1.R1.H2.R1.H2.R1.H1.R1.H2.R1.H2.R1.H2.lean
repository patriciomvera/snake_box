import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s16515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896161322331974303790) (lf 57349) (lf 57349)) (lf 106114751766673) (lf 696393) (lf 3416479)) (node (node (lf 5435957257) (lf 117661435084876) (lf 5435957257) (lf 5435957257)) (lf 31339638497305) (lf 6778560549) (lf 16913031292)) (node (node (lf 237595) (lf 6494001588452941152268) (lf 237595) (lf 237595)) (lf 1663171) (lf 8389566549) (lf 6715317487938654404632)) (node (node (lf 11745468587) (lf 8560118003799113007142) (lf 11745468587) (lf 11745468587)) (lf 100344827939109294114947084) (lf 3309861) (lf 112160655638556))) (node (node (node (lf 4764803079) (lf 9298059832039456702516) (lf 4764803079) (lf 4764803079)) (lf 93091568025198314593337364) (lf 8389369933) (lf 89620398538776)) (node (node (lf 1466515) (lf 6789032397843495747592) (lf 1466515) (lf 1466515)) (lf 105565532881048) (lf 7986798663) (lf 702640709391581200)) (node (node (lf 6509764625) (lf 8560027921910960783380) (lf 6509764625) (lf 6509764625)) (lf 117661167575234) (lf 16577880247) (lf 6715398552731947221016)) (node (node (lf 97318390292621) (lf 8560181059691454447664) (lf 97318390292621) (lf 97318390292621)) (lf 52232238784583) (lf 3424567) (lf 864790088797028392))) (node (node (node (lf 1155211) (lf 109963377180726) (lf 1155211) (lf 1155211)) (lf 6936804533563976614036) (lf 141302345474257) (lf 98966985670696)) (node (node (lf 117110136316053) (lf 8560036922513145774088) (lf 117110136316053) (lf 117110136316053)) (lf 8389107765) (lf 128108541542600) (lf 6715389541134645952528)) (node (node (lf 125355869642914) (lf 9002758795676143108132) (lf 125355869642914) (lf 125355869642914)) (lf 44535120437257) (lf 114852565098911132447113276) (lf 7822284261949826400280)) (node (node (lf 1433647) (lf 9076843020541638803512) (lf 1433647) (lf 1433647)) (lf 14430150867) (lf 3342661) (lf 16912449576))) (node (node (node (lf 112711552966797) (lf 116561118134336) (lf 112711552966797) (lf 112711552966797)) (lf 16577405111) (lf 1990887) (lf 12215148598)) (node (node (lf 1761463) (lf 7674728314962298044424) (lf 1761463) (lf 1761463)) (lf 4228309039) (lf 130307497500845) (lf 105562780467216)) (node (node (lf 57727649128487) (lf 8781587017975575740452) (lf 57727649128487) (lf 57727649128487)) (lf 128107132035209) (lf 3449251) (lf 774704900767809564)) (node (node (lf 16040452263) (lf 9076861048134287851600) (lf 16040452263) (lf 16040452263)) (lf 1761367) (lf 3195235) (lf 11543363628)))) (node (node (node (node (lf 1597587) (lf 123156980039726) (lf 1597587) (lf 1597587)) (lf 105564995960976) (lf 761931) (lf 3539325)) (node (node (lf 11879456909) (lf 15033172046) (lf 11879456909) (lf 11879456909)) (lf 4362543145) (lf 15638241445) (lf 6420151563962208682000)) (node (node (lf 103914386137229) (lf 8707655913298387664908) (lf 103914386137229) (lf 103914386137229)) (lf 97926090784102505085681668) (lf 139104664330421) (lf 8264843990133075312664)) (node (node (lf 15771984011) (lf 8707908129171172032550) (lf 15771984011) (lf 15771984011)) (lf 130306155323589) (lf 3309863) (lf 8265105201110486532124))) (node (node (node (lf 22541129293829) (lf 12080234548) (lf 22541129293829) (lf 22541129293829)) (lf 134702591025331) (lf 15101305037) (lf 13087473688)) (node (node (lf 46731190542357) (lf 8707529810309797806088) (lf 46731190542357) (lf 46731190542357)) (lf 94905178124558540946620442) (lf 16577798375) (lf 7084252365015470014480)) (node (node (lf 319523) (lf 9002803822876323872788) (lf 319523) (lf 319523)) (lf 1646665) (lf 974953) (lf 95667712540696)) (node (node (lf 103915728511141) (lf 9076861030542101807152) (lf 103915728511141) (lf 103915728511141)) (lf 12322920488879407095882) (lf 3440955) (lf 900825483422728232))) (node (node (node (lf 1155085) (lf 8265105215404137693238) (lf 1155085) (lf 1155085)) (lf 9002857885867424645268) (lf 17181712592) (lf 1597480)) (node (node (lf 954862087250813074) (lf 6789194527430081380360) (lf 954862087250813074) (lf 954862087250813074)) (lf 12953559221) (lf 15638249672) (lf 9297933711458680799248)) (node (node (lf 88859811120682653817520134) (lf 8560081973902582349860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7047094345) (lf 17249001711) (lf 9298023787849274884120)) (node (node (lf 11142112670088899674150) (lf 1153051259327840312) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 6241820741) (lf 3293511) (lf 9297942734051098345516))) (node (node (node (lf 918828892453732493) (lf 123158187999296) (lf 918828892453732493) (lf 918828892453732493)) (lf 1107986675685277862) (lf 1925315) (lf 1008913531800387648)) (node (node (lf 3825410069) (lf 8707754990291166740488) (lf 3825410069) (lf 3825410069)) (lf 106115557171377) (lf 1135037413930401964) (lf 112159850332176)) (node (node (lf 31339370061861) (lf 8707908128071660404772) (lf 31339370061861) (lf 31339370061861)) (lf 1044945627757707400) (lf 3383707) (lf 8264925057125391384604)) (node (node (lf 35737416622125) (lf 9076870070726705397868) (lf 35737416622125) (lf 35737416622125)) (lf 16577650899) (lf 3342697) (lf 123156845821996)))) (node (node (node (node (lf 2483101701) (lf 8264961099116549947444) (lf 2483101701) (lf 2483101701)) (lf 12282405043) (lf 1810635) (lf 774708755769425936)) (node (node (lf 14027202705) (lf 9298167936022699835476) (lf 14027202705) (lf 14027202705)) (lf 101717107974297) (lf 16443547813) (lf 7379382255796850196496)) (node (node (lf 120958896808076) (lf 9002839847275296391180) (lf 120958896808076) (lf 120958896808076)) (lf 954875284611965122) (lf 1135041812513849524) (lf 819738698689347608)) (node (node (lf 59926403964941) (lf 7305739412282139934768) (lf 59926403964941) (lf 59926403964941)) (lf 130306155323533) (lf 3506477) (lf 783720896249823272))) (node (node (node (lf 79791760605869319544422404) (lf 8265105214304626065460) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 103916265447589) (lf 16980353237) (lf 864780749122306076)) (node (node (lf 83418980840616371656237060) (lf 7674584199774221926408) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 12617924778) (lf 16040911047) (lf 774698303698042896)) (node (node (lf 1466531) (lf 9003074038853966594068) (lf 1466531) (lf 1466531)) (lf 5436416071) (lf 958521) (lf 7822230218754297856024)) (node (node (lf 130304812916909) (lf 8560172056890246201400) (lf 130304812916909) (lf 130304812916909)) (lf 12396576851988690042896) (lf 3375425) (lf 1008911876090232872))) (node (node (node (lf 42334217805837) (lf 138550679928886) (lf 42334217805837) (lf 42334217805837)) (lf 93696104730989123407855654) (lf 827459) (lf 11544059948)) (node (node (lf 12282175635) (lf 7231952413996934955016) (lf 12282175635) (lf 12282175635)) (lf 12685058221) (lf 15906726091) (lf 7084360451406527102992)) (node (node (lf 126456052375714) (lf 7674674287159932289060) (lf 126456052375714) (lf 126456052375714)) (lf 128106595147973) (lf 2015470) (lf 10201186328)) (node (node (lf 11142328850567662002214) (lf 8560181070686570725444) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 117112149942421) (lf 3457359) (lf 98967589650476))) (node (node (node (lf 11678122122) (lf 13422411848) (lf 11678122122) (lf 11678122122)) (lf 3825655861) (lf 8929278100447367282850) (lf 13691543628)) (node (node (lf 204809) (lf 8707908112678497615880) (lf 204809) (lf 204809)) (lf 106115490054320) (lf 131407344877742) (lf 117657408552976)) (node (node (lf 57728185999397) (lf 9076861023945032040484) (lf 57728185999397) (lf 57728185999397)) (lf 13758980235) (lf 3326217) (lf 100066027552796)) (node (lf 35737416622097) (lf 712789) (lf 3252619) (lf 7896026214343152943150)))) (node (node (node (node (lf 2483200005) (lf 105565196386356) (lf 2483200005) (lf 2483200005)) (lf 31339638464533) (lf 6510321741) (lf 954870333050617872)) (node (node (lf 936845489248239752) (lf 138553498501216) (lf 936845489248239752) (lf 936845489248239752)) (lf 105565532897460) (lf 7047274567) (lf 7895891089861657165840)) (node (node (lf 4362313745) (lf 9076861010750892507148) (lf 4362313745) (lf 4362313745)) (lf 1630279) (lf 2023543) (lf 10200875032)) (node (node (lf 59926403915789) (lf 9002839867066505691184) (lf 59926403915789) (lf 59926403915789)) (lf 8707854109071898132620) (lf 3424565) (lf 11543085096))) (node (node (node (lf 10201727113) (lf 138550545711156) (lf 10201727113) (lf 10201727113)) (lf 134702591025301) (lf 16980353181) (lf 10940022812)) (node (node (lf 117108525670547) (lf 1153011673687425032) (lf 117108525670547) (lf 117108525670547)) (lf 4362575901) (lf 15503777959) (lf 1008885487810969616)) (node (node (lf 88255274378863047984037892) (lf 6789149506826970382372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4899528713) (lf 2072701) (lf 100065759117336)) (node (node (lf 8707655931444491223180) (lf 8560226100085774745656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 114912656949392) (lf 3178821) (lf 13690830888))) (node (node (node (lf 95118293049483) (lf 954868679756595264) (lf 95118293049483) (lf 95118293049483)) (lf 101717107957927) (lf 1990885) (lf 900818892459933748)) (node (node (lf 14429905049) (lf 8707691939896383438856) (lf 14429905049) (lf 14429905049)) (lf 16980091053) (lf 1071986469458493610) (lf 9297978747454954586128)) (node (node (lf 22542605918217) (lf 7674728330355460833316) (lf 22542605918217) (lf 22542605918217)) (lf 128106595147913) (lf 141304224555201) (lf 117657945423896)) (node (node (lf 131403519221927) (lf 8560226107782356140102) (lf 131403519221927) (lf 131403519221927)) (lf 990909030104334484) (lf 3490139) (lf 105564659515436))) (node (node (node (lf 44531361882121) (lf 138551887888456) (lf 44531361882121) (lf 44531361882121)) (lf 3825655849) (lf 7047258149) (lf 14228676692)) (node (node (lf 12416393365) (lf 6493992581253686394892) (lf 12416393365) (lf 12416393365)) (lf 565315) (lf 16443662515) (lf 702645107438092312)) (node (node (lf 57727649128457) (lf 8560081975002093977638) (lf 57727649128457) (lf 57727649128457)) (lf 44535388872717) (lf 3473693) (lf 105563585773596)) (node (lf 35737416572945) (lf 712777) (lf 3187075) (lf 109962840309806))))) (node (node (node (node (node (lf 1204363) (lf 8265096203806836424750) (lf 1204363) (lf 1204363)) (lf 105564995961004) (lf 696345) (lf 3441021)) (node (node (lf 44533509398537) (lf 123158993305676) (lf 44533509398537) (lf 44533509398537)) (lf 3825639465) (lf 15906709733) (lf 5756068777307456864272)) (node (node (lf 1286173) (lf 6789149493632830849036) (lf 1286173) (lf 1286173)) (lf 1728707) (lf 8389566517) (lf 7084252369413516525592)) (node (node (lf 11611234443) (lf 8707691956389057855526) (lf 11611234443) (lf 11611234443)) (lf 100344827939109294114897932) (lf 3326245) (lf 10469621788))) (node (node (node (lf 4765048839) (lf 7896125296833490157620) (lf 4765048839) (lf 4765048839)) (lf 93091568025198314593222676) (lf 6241755165) (lf 774708756306296856)) (node (node (lf 1728659) (lf 8707493781512778776584) (lf 1728659) (lf 1728659)) (lf 516147) (lf 7986798631) (lf 6346382602065745772560)) (node (node (lf 6510092313) (lf 8707601874500905631764) (lf 6510092313) (lf 6510092313)) (lf 126457260597442) (lf 16577781975) (lf 7084333434206809341976)) (node (node (lf 130304007577771) (lf 8707908134668730171440) (lf 130304007577771) (lf 130304007577771)) (lf 61028331806791) (lf 3473719) (lf 1008905279020367912))) (node (node (node (lf 11476770955) (lf 112162400469046) (lf 11476770955) (lf 11476770955)) (lf 9002857885867424759956) (lf 15101296848) (lf 112161125400616)) (node (node (lf 117110136348821) (lf 8707610875103090622472) (lf 117110136348821) (lf 117110136348821)) (lf 4094009373) (lf 15638249700) (lf 7084324422609508073488)) (node (node (lf 125356406513826) (lf 1153012775078117412) (lf 125356406513826) (lf 125356406513826)) (lf 7047028805) (lf 1153060609204256956) (lf 7896071238244798824472)) (node (node (lf 26941189349415) (lf 1153049060304551992) (lf 26941189349415) (lf 26941189349415)) (lf 14295916691) (lf 3162439) (lf 7084333445201925619756))) (node (node (node (lf 774704907479523466) (lf 9298113881832055013440) (lf 774704907479523466) (lf 774704907479523466)) (lf 12282388647) (lf 1892547) (lf 13087719478)) (node (node (lf 117659959230610) (lf 8560172030501967134728) (lf 117659959230610) (lf 117659959230610)) (lf 1581121) (lf 1135037413930598604) (lf 9298023783451228373008)) (node (node (lf 31338833174537) (lf 9002947946860493013028) (lf 31338833174537) (lf 31338833174537)) (lf 1044949476249747652) (lf 3482023) (lf 918820090991149084)) (node (node (lf 1071953480082866342) (lf 9076861061328427384936) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 5839151175) (lf 3178857) (lf 116559775957036)))) (node (node (node (node (lf 106663500726410) (lf 9298167915131978907694) (lf 106663500726410) (lf 106663500726410)) (lf 105564995944592) (lf 761883) (lf 3383707)) (node (node (lf 14026940557) (lf 16912449614) (lf 14026940557) (lf 14026940557)) (lf 4362543129) (lf 16443613413) (lf 6641512492847125954576)) (node (node (lf 103364630315148) (lf 9002803818478277361676) (lf 103364630315148) (lf 103364630315148)) (lf 97926681079912863791333380) (lf 134705544077493) (lf 85772107743256)) (node (node (lf 8633859947400709554314) (lf 1153049059096592422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 114912724033677) (lf 3326247) (lf 117658213859356))) (node (node (node (lf 79790579942186610048679940) (lf 7896161325630509187124) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 99517816152213) (lf 16980386013) (lf 1134996726496591896)) (node (node (lf 46732801155093) (lf 6125057697579801018376) (lf 46732801155093) (lf 46732801155093)) (lf 1548467) (lf 15638257863) (lf 7379400270195359711248)) (node (node (lf 1351843) (lf 8707691946493453205524) (lf 1351843) (lf 1351843)) (lf 4899528773) (lf 974905) (lf 6715425574329711493144)) (node (node (lf 97318390243469) (lf 1153055656837546032) (lf 97318390243469) (lf 97318390243469)) (lf 1712209) (lf 3473723) (lf 105558351282216))) (node (node (node (lf 24740957921293) (lf 117659958689846) (lf 24740957921293) (lf 24740957921293)) (lf 1499191) (lf 843877) (lf 138549404860456)) (node (node (lf 954862087519248530) (lf 8560081958509419560968) (lf 954862087519248530) (lf 954862087519248530)) (lf 12953559213) (lf 15638233288) (lf 7084333429808762830864)) (node (node (lf 88859811120685952352403462) (lf 9002803831672416895012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5436416009) (lf 17181884654) (lf 109961363914776)) (node (node (lf 91277957943850287122169894) (lf 9076897063737167347768) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7852433477) (lf 3342663) (lf 7379508371979579588652))) (node (node (node (lf 1187979) (lf 9298167925027583557696) (lf 1187979) (lf 1187979)) (lf 1515577) (lf 1925283) (lf 12886237248)) (node (node (lf 204821) (lf 8560226073697495678984) (lf 204821) (lf 204821)) (lf 141300197728441) (lf 1135037413527748780) (lf 9664315408)) (node (node (lf 26940786647049) (lf 9003056033251550101540) (lf 26940786647049) (lf 26940786647049)) (lf 1044949476249747592) (lf 3178761) (lf 7084360458003596869660)) (node (node (lf 26941189365777) (lf 9076897092324469669996) (lf 26941189365777) (lf 26941189365777)) (lf 16577650887) (lf 3285391) (lf 7896017207143898185774)))) (node (node (node (node (lf 4630585349) (lf 7822284277342989189172) (lf 4630585349) (lf 4630585349)) (lf 12148170899) (lf 1728715) (lf 810737552788455440)) (node (node (lf 114908697043081) (lf 138552693194836) (lf 114908697043081) (lf 114908697043081)) (lf 106115288719513) (lf 15369543845) (lf 7526956208386795044880)) (node (node (lf 1946361873) (lf 8707800028486463782924) (lf 1946361873) (lf 1946361873)) (lf 1026932878649893058) (lf 1103514964915290292) (lf 864774695634141208)) (node (node (lf 26941055082509) (lf 7674674293757002055728) (lf 26941055082509) (lf 26941055082509)) (lf 121509793800333) (lf 3359023) (lf 864785690750451752))) (node (node (node (lf 79791760605869320014209030) (lf 117659824472116) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 103916265447573) (lf 14832803997) (lf 900827138327379996)) (node (node (lf 86321931657363) (lf 8560027915313891016712) (lf 86321931657363) (lf 86321931657363)) (lf 1548349) (lf 16040911015) (lf 783705503087001616)) (node (node (lf 1351717) (lf 9076861015148939018260) (lf 1351717) (lf 1351717)) (lf 57729796874311) (lf 860217) (lf 98966247473176)) (node (node (lf 130304007577741) (lf 9002893914660080746552) (lf 130304007577741) (lf 130304007577741)) (lf 123709085556937) (lf 3408193) (lf 12885426216))) (node (node (node (lf 86321394720907) (lf 109964048269376) (lf 86321394720907) (lf 86321394720907)) (lf 11437512784544570728498) (lf 106994141370981130044981282) (lf 13087637548)) (node (node (lf 14429659283) (lf 7305739390291907379208) (lf 14429659283) (lf 14429659283)) (lf 12685058205) (lf 15906726059) (lf 8264952072126085890064)) (node (node (lf 1035927981531652258) (lf 8560118002699601379364) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 110514274869385) (lf 17249050849) (lf 7896161310237346398232)) (node (node (lf 11879702699) (lf 8560226106682844512324) (lf 11879702699) (lf 11879702699)) (lf 121510330671253) (lf 3244369) (lf 100067101294636))) (node (node (node (lf 1187857) (lf 116561655005256) (lf 1187857) (lf 1187857)) (lf 35737953558569) (lf 1876069) (lf 13691805772)) (node (node (lf 466969) (lf 1153049057083326472) (lf 466969) (lf 466969)) (lf 140750441906360) (lf 1990771) (lf 123154966773776)) (node (node (lf 57727112224777) (lf 1153051257985663012) (lf 57727112224777) (lf 57727112224777)) (lf 15772246155) (lf 3457297) (lf 7379562406379015110684)) (node (lf 35737416605737) (lf 5839167513) (lf 3309943) (lf 8264961095818015064110)))) (node (node (node (node (lf 4630683653) (lf 9298023803242437673012) (lf 4630683653) (lf 4630683653)) (lf 64325255864357) (lf 8389402717) (lf 10939924496)) (node (node (lf 1204243) (lf 828753594659684379) (lf 1204243) (lf 1204243)) (lf 864792845495992472) (lf 7047274535) (lf 8264825971336519286800)) (node (node (lf 6509797393) (lf 6125057704176870785044) (lf 6509797393) (lf 6509797393)) (lf 47834058006599) (lf 7986667575) (lf 7084324427007554584600)) (node (node (lf 90671650296583557193433100) (lf 1153022671488221232) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 8707854107422429315212) (lf 3506485) (lf 864786790262095912))) (node (node (node (lf 109961364504713) (lf 7822284278442500816950) (lf 109961364504713) (lf 109961364504713)) (lf 103915996881045) (lf 6376054863) (lf 13087506460)) (node (node (lf 117110136283283) (lf 6494001586253917896712) (lf 117110136283283) (lf 117110136283283)) (lf 8389140541) (lf 1908841) (lf 9664004112)) (node (node (lf 88255274414891845003001860) (lf 7674593222366639472676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 57729259986953) (lf 14020088513050675347516) (lf 7379562404179991855128)) (node (node (lf 8707709976289488486540) (lf 9076734934150581715000) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 123159329734800) (lf 3195205) (lf 14362001448))) (node (node (node (lf 112710479093899) (lf 963875879145553984) (lf 112710479093899) (lf 112710479093899)) (lf 12416639155) (lf 1876163) (lf 954870335466537012)) (node (node (lf 1499283) (lf 9002839845076273135624) (lf 1499283) (lf 1499283)) (lf 16980091037) (lf 1941613) (lf 7379562399781945344016)) (node (node (lf 57727112241189) (lf 7674737337554715590692) (lf 57727112241189) (lf 57727112241189)) (lf 128107132035269) (lf 141304157438144) (lf 9298122867041077215256)) (node (node (lf 16040468655) (lf 8707908146763358076998) (lf 16040468655) (lf 16040468655)) (lf 1098999269653364884) (lf 3318163) (lf 109962706092076))) (node (node (node (lf 3288473613) (lf 13690847308) (lf 3288473613) (lf 3288473613)) (lf 3825655833) (lf 7852630117) (lf 15033720928)) (node (node (lf 12416393353) (lf 6789140486433576091660) (lf 12416393353) (lf 12416393353)) (lf 581699) (lf 16577880275) (lf 6346382606463792283672)) (node (node (lf 57728185999369) (lf 9002803832771928522790) (lf 57728185999369) (lf 57728185999369)) (lf 59928551661581) (lf 3490077) (lf 109961632350236)) (node (lf 106114751783085) (lf 712729) (lf 3219847) (lf 8265060175009817395246))))) (node (node (node (node (node (lf 1335435) (lf 8265105211006091182126) (lf 1335435) (lf 1335435)) (lf 97318457409680) (lf 794649) (lf 3473789)) (node (node (lf 10035389090457605734408) (lf 138552156323916) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3825639449) (lf 16443580645) (lf 684626310882066448)) (node (node (lf 1946329101) (lf 6789194529629104635916) (lf 1946329101) (lf 1946329101)) (lf 1613893) (lf 7852433461) (lf 7379400274593406222360)) (node (node (lf 15772000427) (lf 9076626837863919976486) (lf 15772000427) (lf 15772000427)) (lf 114912724082829) (lf 3162407) (lf 8265096193911231774748))) (node (node (node (lf 1122313) (lf 8265060178308352278580) (lf 1122313) (lf 1122313)) (lf 101716973740197) (lf 8389369885) (lf 810737553325326360)) (node (node (lf 1220629) (lf 6493920521460625080328) (lf 1220629) (lf 1220629)) (lf 516139) (lf 6912794663) (lf 6420169578360718196752)) (node (node (lf 6510092305) (lf 9002758786880050085908) (lf 6510092305) (lf 6510092305)) (lf 1035945575462789314) (lf 1112522164304265398) (lf 7895990173451506008088)) (node (node (lf 95119232770189) (lf 1153049059767681072) (lf 95119232770189) (lf 95119232770189)) (lf 61028197556295) (lf 3359035) (lf 864791188308672552))) (node (node (node (lf 1400971) (lf 12214452278) (lf 1400971) (lf 1400971)) (lf 9002839869819446395028) (lf 17181712604) (lf 123156241842216)) (node (node (lf 810733705035423890) (lf 9002758780282980319240) (lf 810733705035423890) (lf 810733705035423890)) (lf 8389107757) (lf 128108541542600) (lf 7822194185559232315408)) (node (node (lf 30239724216359) (lf 6789194542823244169252) (lf 30239724216359) (lf 30239724216359)) (lf 4899512329) (lf 1153060609204125884) (lf 8265006119719660945432)) (node (node (lf 61026184060967) (lf 9003074058645175894072) (lf 61026184060967) (lf 61026184060967)) (lf 8929188018558074372242) (lf 3211591) (lf 8264925065921484406828))) (node (node (node (lf 918820095555379338) (lf 8265105220901695832128) (lf 918820095555379338) (lf 918820095555379338)) (lf 16577388723) (lf 1892515) (lf 900827140743299136)) (node (node (lf 1253401) (lf 7674737322161552801800) (lf 1253401) (lf 1253401)) (lf 4362543153) (lf 1135037413930598572) (lf 7822320286348798918672)) (node (node (lf 57728185999399) (lf 9076734923155465437220) (lf 57728185999399) (lf 57728185999399)) (lf 936859236700815496) (lf 3514795) (lf 1008892084880736284)) (node (node (lf 1450033) (lf 9076897090125446414440) (lf 1450033) (lf 1450033)) (lf 7986667591) (lf 3211625) (lf 8265105209906579554348)))) (node (node (node (node (lf 872488965) (lf 138550143057966) (lf 872488965) (lf 872488965)) (lf 1466419) (lf 104576584825608356753915930) (lf 89619861667856)) (node (node (lf 11879456905) (lf 8265105231896812109908) (lf 11879456905) (lf 11879456905)) (lf 3825541145) (lf 15906676933) (lf 6715299469142098378768)) (node (node (lf 120956816359564) (lf 7674674273965792755724) (lf 120956816359564) (lf 120956816359564)) (lf 97926681115941660810297348) (lf 1135041812513980628) (lf 9297861658262689251352)) (node (node (lf 1417261) (lf 9076861025044543668262) (lf 1417261) (lf 1417261)) (lf 130306960662733) (lf 3375405) (lf 123155772080156))) (node (node (node (lf 79791760533807327459983364) (lf 8265096207105371308084) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 134702322573477) (lf 15101304989) (lf 89620666974236)) (node (node (lf 46732801187861) (lf 6493992579054663139336) (lf 46732801187861) (lf 46732801187861)) (lf 1548459) (lf 15638257831) (lf 8264843985735028801552)) (node (node (lf 1368227) (lf 9002839851673342902292) (lf 1368227) (lf 1368227)) (lf 57729259987013) (lf 958569) (lf 7084360455804573614104)) (node (node (lf 130304007577765) (lf 7305793459875714990136) (lf 130304007577765) (lf 130304007577765)) (lf 53331750412365) (lf 3506491) (lf 954868679756480552))) (node (node (node (lf 42333143965709) (lf 123157516910646) (lf 42333143965709) (lf 42333143965709)) (lf 65424767508519) (lf 876645) (lf 810742501865848876)) (node (node (lf 954862087519273109) (lf 9002803816279254106120) (lf 954862087519273109) (lf 954862087519273109)) (lf 12953559197) (lf 7449976939) (lf 95667175669776)) (node (node (lf 100067236438178) (lf 1153018272636338212) (lf 100067236438178) (lf 100067236438178)) (lf 7047028745) (lf 2097398) (lf 7822338305145354944536)) (node (node (lf 11142328842871013457958) (lf 1153055657374416952) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 5704818709) (lf 3457357) (lf 7896017206044386557996))) (node (node (node (lf 1433745) (lf 138551351017536) (lf 1433745) (lf 1433745)) (lf 35737953558581) (lf 1990851) (lf 13087801408)) (node (node (lf 1677893641) (lf 8707800026287440527368) (lf 1677893641) (lf 1677893641)) (lf 141300197728433) (lf 1957999) (lf 8265096187314162008080)) (node (node (lf 57727649128485) (lf 1153049058962374692) (lf 57727649128485) (lf 57727649128485)) (lf 1044949476249731208) (lf 3211529) (lf 98966515908636)) (node (node (lf 35737416622121) (lf 1153055660864077932) (lf 35737416622121) (lf 35737416622121)) (lf 135254360342726) (lf 3342703) (lf 8264952088618760306734)))) (node (node (node (node (lf 2483134469) (lf 7896071253637961613364) (lf 2483134469) (lf 2483134469)) (lf 8929043885775664726162) (lf 14765670602) (lf 864780748316999696)) (node (node (lf 114910844559501) (lf 123159664394326) (lf 114910844559501) (lf 114910844559501)) (lf 106115288703129) (lf 1892455) (lf 684626313432203280)) (node (node (lf 4362313753) (lf 9002947933666353479692) (lf 4362313753) (lf 4362313753)) (lf 1026937276696404162) (lf 9298262528114529304756) (lf 918817891967893528)) (node (node (lf 59926672416805) (lf 8560118009296671146032) (lf 59926672416805) (lf 59926672416805)) (lf 130305886822541) (lf 3457327) (lf 900814488306286632))) (node (node (node (lf 79791760605869320014209028) (lf 123157382692916) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 101716973625493) (lf 16980353229) (lf 1008895937198424092)) (node (node (lf 117108257235091) (lf 8707601867903835865096) (lf 117108257235091) (lf 117108257235091)) (lf 4362575925) (lf 16577781959) (lf 864770297587630096)) (node (node (lf 29140078370853) (lf 1153055654958497812) (lf 29140078370853) (lf 29140078370853)) (lf 44535120453641) (lf 1693418338862825528) (lf 7084369463003828371480)) (node (node (lf 6936768500368374268044) (lf 7674737348549831868472) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 123709085556881) (lf 3440961) (lf 963880277192015912))) (node (node (node (lf 95117487743115) (lf 7896125303430559924288) (lf 95117487743115) (lf 95117487743115)) (lf 11437512781245968695334) (lf 1892581) (lf 1135001675037114412)) (node (node (lf 1499289) (lf 7674674271766769500168) (lf 1499289) (lf 1499289)) (lf 16980091061) (lf 16040943819) (lf 98965710602256)) (node (node (lf 26940786663461) (lf 8707691955289546227748) (lf 26940786663461) (lf 26940786663461)) (lf 128107132035271) (lf 17249050817) (lf 116558433779736)) (node (node (lf 131403519221931) (lf 9076861041537218084932) (lf 131403519221931) (lf 131403519221931)) (lf 134704470204565) (lf 3359067) (lf 7896071249239915102252))) (node (node (node (lf 1140957193) (lf 9298113886230101524552) (lf 1140957193) (lf 1140957193)) (lf 4362543159) (lf 7852597349) (lf 1597518)) (node (node (lf 3825410057) (lf 9003074032256896827400) (lf 3825410057) (lf 3825410057)) (lf 140750441906352) (lf 7986913395) (lf 9298167898639304491024)) (node (node (lf 31339370061833) (lf 1153055656032239652) (lf 31339370061833) (lf 31339370061833)) (lf 1053954476615417994) (lf 3195157) (lf 7896071240443822080028)) (node (lf 26941055115281) (lf 794711) (lf 3424633) (lf 7896071250339426730030)))) (node (node (node (node (lf 4630814725) (lf 7822320306140008218676) (lf 4630814725) (lf 4630814725)) (lf 64325255864341) (lf 6241820749) (lf 13087408144)) (node (node (lf 1220755) (lf 1108015258624950299) (lf 1220755) (lf 1220755)) (lf 101717040857240) (lf 7449927751) (lf 83572547584016)) (node (node (lf 6510092317) (lf 6493992585651732906004) (lf 6510092317) (lf 6510092317)) (lf 98531217785703672605851654) (lf 13798700558169410289718) (lf 7379472332187444281368)) (node (node (lf 90673421238059478307651596) (lf 7305793455477668479024) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 8707854109071898083468) (lf 3359031) (lf 1008901980485435432))) (node (node (node (lf 13422952585) (lf 8265006136212335362102) (lf 13422952585) (lf 13422952585)) (lf 134702859460773) (lf 1843297) (lf 1134996726765027356)) (node (node (lf 99516339658901) (lf 6789149491433807593480) (lf 99516339658901) (lf 99516339658901)) (lf 4094074925) (lf 7047028777) (lf 6420241635954756255760)) (node (node (lf 98967590576290) (lf 8560036937906308562980) (lf 98967590576290) (lf 98967590576290)) (lf 5436416069) (lf 14020088513050675216444) (lf 7527136356769936703512)) (node (node (lf 8707709974640019669132) (lf 8707908139066776682552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 123159329702032) (lf 3260741) (lf 15033172008))) (node (node (node (lf 95118293082253) (lf 12885540928) (lf 95118293082253) (lf 95118293082253)) (lf 12416639143) (lf 1876131) (lf 12080930868)) (node (node (lf 1761427) (lf 1153022668803866632) (lf 1761427) (lf 1761427)) (lf 4362592311) (lf 68726792233005) (lf 7822284257551779889168)) (node (node (lf 31339370061863) (lf 8560226089090658467876) (lf 31339370061863) (lf 31339370061863)) (lf 114912455598217) (lf 3350935) (lf 123155503644696)) (node (node (lf 11745452199) (lf 9076861042636729712710) (lf 11745452199) (lf 11745452199)) (lf 1098995421161226388) (lf 3514795) (lf 9298059827641410191404))) (node (node (node (lf 5435957261) (lf 116561923440716) (lf 5435957261) (lf 5435957261)) (lf 35737953542169) (lf 7315693637) (lf 15033983072)) (node (node (lf 101715094446217) (lf 7674584201973245181964) (lf 101715094446217) (lf 101715094446217)) (lf 1614019) (lf 16577880243) (lf 6420169582758764707864)) (node (node (lf 1400875) (lf 1153018272770555942) (lf 1400875) (lf 1400875)) (lf 100344827939109294114947140) (lf 3178789) (lf 9298059818845317169180)) (node (lf 97318524526737) (lf 794709) (lf 3375485) (lf 112161863598126))))) (node (node (node (node (node (lf 1335443) (lf 117659421818926) (lf 1335443) (lf 1335443)) (lf 864788446912544912) (lf 598041) (lf 3506557)) (node (node (lf 9731940489) (lf 14227767374) (lf 9731940489) (lf 9731940489)) (lf 35737953443865) (lf 15638241477) (lf 6346364587667236257808)) (node (node (lf 85837127663780156267462668) (lf 8560081960708442816524) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 46734412161093) (lf 68727329169461) (lf 7822122132363240767512)) (node (node (lf 15772016811) (lf 1153022670817132582) (lf 15772016811) (lf 15772016811)) (lf 112713566560397) (lf 3211559) (lf 116558702215196))) (node (node (node (lf 22541129293831) (lf 112162266251316) (lf 22541129293831) (lf 22541129293831)) (lf 101716973740181) (lf 15101305045) (lf 10939990040)) (node (node (lf 29139004497941) (lf 6789068426640514777096) (lf 29139004497941) (lf 29139004497941)) (lf 417835) (lf 16040927463) (lf 6641530507245635469328)) (node (node (lf 303139) (lf 6789194534027151147028) (lf 303139) (lf 303139)) (lf 126458200121538) (lf 974965) (lf 8264925054926368129048)) (node (node (lf 130303739125901) (lf 9003074054247129382960) (lf 130303739125901) (lf 130303739125901)) (lf 61029271330887) (lf 3391803) (lf 1008906378532012072))) (node (node (node (lf 1663115) (lf 116560447045686) (lf 1663115) (lf 1663115)) (lf 9002857884217955877012) (lf 140752589652176) (lf 1335336)) (node (node (lf 954848893111279762) (lf 1153012773199069192) (lf 954848893111279762) (lf 954848893111279762)) (lf 8389107741) (lf 128108541542600) (lf 94567664025616)) (node (node (lf 88859811084653856798556166) (lf 7674638258362913259556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 57729259970569) (lf 1153060608667254972) (lf 105563317338136)) (node (node (lf 61026049810471) (lf 9076861034940148318264) (lf 61026049810471) (lf 61026049810471)) (lf 1744981) (lf 3227975) (lf 95669054717996))) (node (node (node (lf 918828891648401546) (lf 117660629778496) (lf 918828891648401546) (lf 918828891648401546)) (lf 16577388711) (lf 1990891) (lf 1008911880586788928)) (node (node (lf 1677893641) (lf 8560181037701221892104) (lf 1677893641) (lf 1677893641)) (lf 11806208975238779568176) (lf 1067481769849749676) (lf 109960827043856)) (node (node (lf 57727112241161) (lf 1153035864822644772) (lf 57727112241161) (lf 57727112241161)) (lf 8560226109437932765320) (lf 3547567) (lf 7895981168451274506268)) (node (node (lf 26941189365801) (lf 1153055660595642472) (lf 26941189365801) (lf 26941189365801)) (lf 135804116164807) (lf 3309929) (lf 117659287601196)))) (node (node (node (node (lf 1409359877) (lf 7084369478396991160372) (lf 1409359877) (lf 1409359877)) (lf 3691421747) (lf 1810643) (lf 107212047712272)) (node (node (lf 14026940553) (lf 123159530176596) (lf 14026940553) (lf 14026940553)) (lf 106115288719541) (lf 16443547845) (lf 7084234350616960499728)) (node (node (lf 120958896808084) (lf 8707691942095406694412) (lf 120958896808084) (lf 120958896808084)) (lf 117111747322053) (lf 1135041812513980596) (lf 810731499300388888)) (node (node (lf 59926403964965) (lf 7231952435987167510576) (lf 59926403964965) (lf 59926403964965)) (lf 121510062301325) (lf 3457325) (lf 138548935098396))) (node (node (node (lf 79791760605864921497911300) (lf 116560312827956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 134702322573461) (lf 14832804045) (lf 774708756574732316)) (node (node (lf 83417800140907063963435012) (lf 6789140484234552836104) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1466539) (lf 16577847527) (lf 85771570872336)) (node (node (lf 1400995) (lf 9003056024455457079316) (lf 1400995) (lf 1400995)) (lf 40136939708425) (lf 7852597305) (lf 7379508360984463310872)) (node (node (lf 103915728511117) (lf 7674728341350577111096) (lf 103915728511117) (lf 103915728511117)) (lf 44535523155985) (lf 3350935) (lf 963875879145439272))) (node (node (node (lf 42334217707533) (lf 9298167919530025418806) (lf 42334217707533) (lf 42334217707533)) (lf 11437260579666835947558) (lf 942181) (lf 900814494413422636)) (node (node (lf 1253523) (lf 1153018270757289992) (lf 1253523) (lf 1253523)) (lf 16980123837) (lf 16040960235) (lf 9297942718657935556624)) (node (node (lf 126455515504802) (lf 7305739405685070168100) (lf 126455515504802) (lf 126455515504802)) (lf 114912455614661) (lf 2097390) (lf 112160387203096)) (node (node (lf 11142328850567662002218) (lf 7674737355146901635140) (lf 11142328850567662002218) (lf 11142328850567662002218)) (lf 64327135043605) (lf 3490125) (lf 8264952087519248678956))) (node (node (node (lf 1433739) (lf 112163608428616) (lf 1433739) (lf 1433739)) (lf 31339772813337) (lf 1990819) (lf 13423370312)) (node (node (lf 3825410057) (lf 9002947931467330224136) (lf 3825410057) (lf 3825410057)) (lf 141300197695665) (lf 1648378493627318318) (lf 116557896908816)) (node (node (lf 31338833158153) (lf 9003074047650059616292) (lf 31338833158153) (lf 31338833158153)) (lf 5302231115) (lf 3293449) (lf 8264961085922410414108)) (node (node (lf 26941189333009) (lf 1153056760375722092) (lf 26941189333009) (lf 26941189333009)) (lf 6510272597) (lf 3482023) (lf 98967723868206)))) (node (node (node (node (lf 4630618117) (lf 8265006135112823734324) (lf 4630618117) (lf 4630618117)) (lf 1482805) (lf 1810525) (lf 900827137522073616)) (node (node (lf 114910844559497) (lf 138552827412566) (lf 114910844559497) (lf 114910844559497)) (lf 864792845495992472) (lf 7449944167) (lf 7822104113566684741648)) (node (node (lf 6509797401) (lf 9003074034455920082956) (lf 6509797401) (lf 6509797401)) (lf 1026937276964839618) (lf 1135041811574325428) (lf 1008889885857480728)) (node (node (lf 59926672416781) (lf 8707691961886615994416) (lf 59926672416781) (lf 59926672416781)) (lf 8707800064226900869260) (lf 3391797) (lf 918828887084204072))) (node (node (node (lf 110511187435657) (lf 9298167918430513791028) (lf 110511187435657) (lf 110511187435657)) (lf 134702591025317) (lf 14832738461) (lf 1008913529384468508)) (node (node (lf 99516339626131) (lf 9002749773083725561864) (lf 99516339626131) (lf 99516339626131)) (lf 4362575917) (lf 16577781927) (lf 918813493921382416)) (node (node (lf 88253503491431971867082756) (lf 6494001601647080685604) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7047028807) (lf 1024123) (lf 8264961083723387158552)) (node (node (lf 8707709976289488486564) (lf 8560181064089500958776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 123709085524113) (lf 3522881) (lf 13422362664))) (node (node (node (lf 112709673787531) (lf 112163071557696) (lf 112709673787531) (lf 112709673787531)) (lf 11437512784544570728486) (lf 1925349) (lf 819754099167117364)) (node (node (lf 1761433) (lf 8560117987306438590472) (lf 1761433) (lf 1761433)) (lf 12684992669) (lf 16040943787) (lf 100065222246416)) (node (node (lf 31338833174565) (lf 1153022670682914852) (lf 31338833174565) (lf 31338833174565)) (lf 114912455614601) (lf 17248821441) (lf 8265105198911463276568)) (node (node (lf 11879702695) (lf 1153051260133146692) (lf 11879702695) (lf 11879702695)) (lf 1098999269653364932) (lf 3473755) (lf 8265006130714777223212))) (node (node (node (lf 26939175837705) (lf 123158724870216) (lf 26939175837705) (lf 26939175837705)) (lf 31339772715033) (lf 7047258181) (lf 14228414548)) (node (node (lf 10268876937) (lf 9076861008551869251592) (lf 10268876937) (lf 10268876937)) (lf 140750441873584) (lf 16577896691) (lf 138548129792016)) (node (node (lf 57728186064937) (lf 6789194543922755797030) (lf 57728186064937) (lf 57728186064937)) (lf 1679437) (lf 3277077) (lf 8265006121918684200988)) (node (lf 35737416605713) (lf 6510272537) (lf 3449251) (lf 105564793733166)))) (node (node (node (node (lf 2617319431) (lf 109963242962996) (lf 2617319431) (lf 2617319431)) (lf 93091568025198314593337380) (lf 8389369941) (lf 1134996725959720976)) (node (node (lf 12013707411) (lf 1108015258960576620) (lf 12013707411) (lf 12013707411)) (lf 105565532897432) (lf 7449927719) (lf 9297843639466133225488)) (node (node (lf 4362280977) (lf 7674584206371291693076) (lf 4362280977) (lf 4362280977)) (lf 98531217821732469624815622) (lf 16577880279) (lf 94568200896536)) (node (node (lf 97318390292645) (lf 8560172052492199690288) (lf 97318390292645) (lf 97318390292645)) (lf 44535523139655) (lf 3408183) (lf 11677319208))) (node (node (node (lf 13423018121) (lf 105565330604086) (lf 13423018121) (lf 13423018121)) (lf 134702322458773) (lf 794705) (lf 94568939094056)) (node (node (lf 117108525703317) (lf 7674593206973476683784) (lf 117108525703317) (lf 117108525703317)) (lf 4094074909) (lf 13282128667113555558440) (lf 6641602564839673528336)) (node (node (lf 1026919682631049378) (lf 8707610890496253411364) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 57729796874309) (lf 14020088513050138345532) (lf 864774696573861912)) (node (node (lf 8707709976289488437388) (lf 9003056044246666379320) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5839167571) (lf 3293509) (lf 1135030259721961512))) (node (node (node (lf 112710479126669) (lf 7896161332227578953792) (lf 112710479126669) (lf 112710479126669)) (lf 135802102669479) (lf 1925351) (lf 13087703092)) (node (node (lf 14429905043) (lf 7305793433487435923464) (lf 14429905043) (lf 14429905043)) (lf 4362592303) (lf 130307900154029) (lf 8265006115321614434320)) (node (node (lf 26940786663433) (lf 8707800041680603316260) (lf 26940786663433) (lf 26940786663433)) (lf 128106595131529) (lf 3416479) (lf 138548666662936)) (node (node (lf 16040452267) (lf 9076843033735778336848) (lf 16040452267) (lf 16040452267)) (lf 1098999269653250196) (lf 3162467) (lf 7896125292435443646508))) (node (node (node (lf 3288473609) (lf 8265105227498765598796) (lf 3288473609) (lf 3288473609)) (lf 4362543157) (lf 7852564549) (lf 16912769148)) (node (node (lf 101165338624136) (lf 8560027917512914272268) (lf 101165338624136) (lf 101165338624136)) (lf 1630403) (lf 2007157) (lf 6641530511643681980440)) (node (node (lf 3154485291) (lf 7674674288259443916838) (lf 3154485291) (lf 3154485291)) (lf 100344827885064449117683724) (lf 3195173) (lf 7896125283639350624284)) (node (lf 106114751783057) (lf 6510256153) (lf 3391869) (lf 1008901980485697582))))))
set_option maxRecDepth 524288 in
private def p16515 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ec2c1835112b20be4009830d08fe0f341e38963123e08e407c8a9095170be454543d389560bfc019802f01da004c553891f12b20d44243831506260c941e083d315bf0e1c20a4a8b80260c3423f83cd1516258c11c891e95af007c07a8033159f15b42fd85bb0ade176c2c4801f0a56259c4b28acf04960fac56b4acf8252052424f8ace95ab12ac0968ad512a2054412f896509562b762938a4f12c52b560968ad50ba12b5e25582ff064a14941a884f712b22b5c4b14adb92b22b661a8832294ef29dc2dd4ad7802611fa545c013061a11fc1e38963090a2a2a56ac52b04ce2592566cacd12b92b4e25684c295a304a42528148959b256c4af8acd12a22b4449d8a51895a2942568c95b15a22ac2279c4a909e52b46566895104c212a401080f109e600ca566c02101ea14ac298803312ce25944b185710ade12a427b85af0bb6172c2c48acb1276099c5664acf8a922582566c2fb0a4a15241f08961093a0c7a565c2fb025212940a4831f04962b261f0852489e7129409482fb0ada15c42b785fb0b5e176c2f085cb0b120c7c0a383e1038213ca558c95b0042259456385c30bf215ac55844f38a4a119c27984f108a613344b04ac785f612841f2831e958b178c25f4ac380622b062b885af0bd212fa55fc1af03420ac255eca210b892aee2d785ca95730bbc4b34ab78a4a12bc3a24ab594de178a559c26112c92ac60788032955f01cc007891f013a004c4ac82fd154e01fc4a38041001604c409782b1155b06bc54ac10915292aae0e2814688ff0be423f83cb06192aa61e6830c93fb0bf44fe4aa78022003447e4aa58bb615ba52fc087151909260938a5e848b0924155824495470ecc28b4aa186b62a7e24384c0827b04ac09e4a9d851a0a243964a03813a031228bc4270885144628b84590a2113ae001805b140513a6275845709d12a6e29b8421009e102426e819d0c0a163e2f7858e90c7140c282886295331d441d7874e952f05fc0e74a958082018a549c42d0885280650082b0952302740644a8f808201c2546c04100cd2a2e27b85129513046c3854a87814610520a9c4b702a52a162ab8448950704643854a8180e2060c02081bc8e130bf42138429062d16862fb85a081730bf42498a4901720c5a381c709024a048408d870294ff01040324a7d825e060c0054a73804229ca53dc4a5063b0bec18e49cb8a5a14cc4e54139802204e253cc211056115fe3e5856a8273049c19a8159003e04e4017857f14ef17ec2b64a75897e051c3e585e294e70bec18e802f0b8617e42b54a71894e130a2fac2df05cd15862b085f486170be41854a6f8bf2170a536c127027129ae2f284be94d3046408987468a7714dc29d4a678a6e0b0429d4a65894e1302114c22905610cfe17c8477067e0c2a383c1050e0d298e2788181056129860d182b094bf086423c801902751dde04e80c688130b1426e853e8707155c2a684af059e10ac2a384cf14b50dfe1bf840907051d162ab854e8e131ddc38481190e891dde089811f0eed297621a854694b715142a384f7091611c252cc12b092208dc0a14a5783f6284a52ac2ff07d612d419344c589121312529c47902712946096825d02a1293e24284c2949b12d44efc4f704c214924ddc21104d126e64ef89b90a5226ea4efc5330a56277a525c09d01c5292617e812b0015291e1e08414948b08b411e82b094870d442c145758bf615d2520c493062528fe2ed85be947b17ec2bf4a3b89ee14921aac3550b0712ac51c455d8aba160a190c2ff064128e617f8322946f12c425c81e2946b12dc2a84a33896e0542518c3b3088528be216857a945b0b5c4f94a2b8172002a05ac0b5001527ce21989f2945310bc1ec4a2781420ac2512c2ff064d288e17f84b9064d17ae441855710ad15de2f58576944317ec2dd45d1897205422b1c5630ba1287e21b8a1d859a04424ffc2cb13fd018621b80608bbf114c2ef85b8943310e450c4a1b8b7617ec2f24a1985b6044250bc503058214f2265c5990bee180a264c4c908aa132a50ac5650c0d284e16582f08e5f0afc3974a11852a27d2507c12f02620ac2500c0a1001527fe0c081ba8b2f1b9c0fb87da8abf0ed41d984290aa6155c42985970abd1f7629b89fe8e5f14dc21285030a791c7616e8a008b2f04643734569940a0b9a2afc8530e5e1dec03085690b2e157c169810f018617fe20188728b2f0aec15b87dc8ad31c743a58061141e043c169855f8dce21e442087db103e14dc16e8275041e07dc2818a0705ce16c42d985690abe16942cb85ff043e14f40c7840b0551283e03080a5017a1b9c43c88410fb6207c16e8275041e07dc28182e7044216cc506c6010b2d1df6180830308291c763be82b3056e1c72505c21114111df615d82b90ef928260c082d10561281e29b827f0a060b9c29d8a0593ee16ca397c8530dce047c06a874a8e0b0a2c13f872e8d570b4c05e810e8d231a4408a811f0d551a4634881190e09280e088810d05a60322500c20f04a527fe212853c93fb123c18a47cb8bf216122dbc5b105cd159e2b385b68e3b018438e82c10fb916562f785948e3b0184087871d017a1f2a2c9c60b0b2527ee04e800a93f30f041ed49f78c0217fa4fac2c905e1177e2fc85de80c301842bdc2d7022115962b2857a93e702fc08749f188ce117c06b80d50a49) (ReplayFast.packedGroup 6 0x113a16ac2d505610c9e2578ae882a704b4133815284bf22c412f802507c20c9c4ad83d387d611f2193c025069a0bec24c8021063e03c41e9425f804a22c41a6817904be169427984ef12760c9c2c285f90ad60f9448f8ae304c211f2277c12d09dd0c9e012849b05fe05e428e832688fb14a44b243e5801e03b4018425f804a22c41a681790976256c1b584990042169412f893b02521ed41f2896504c216fc48f800f01da00c42b8856f0b5e176c2f48589028e07144b084af08f916fe0128179069a1ed41f2896504c22b9212fc021004a12641a681790b7e247c00780ed00620f4c2b88ac70b5e25942f4825e8b7f03e412e8a4a8b4b009429989508a3b12e4258893b12c213d60948aaa89e7007c279812d127513ce00f893b09df09742e844d1892e12fa266c4f7091e2bea25bc4b715d5097e25b825f08fb28ec23e44a389a2105223ec96308ea12fa23dc00f15850f4e012833b02f2170c2fc856b07a5114653b8030889712ac1948a38864b0bfc1f58324804b009419484c912b90f7e19484c887bb182c2d282a887a701fc01941a1895206821c9c58b0b5e17b4277402d88ce13c2012c02511622574016832385fe12ac1ac8322847304b42e8414b87ba103c1ef402d92b60094458895d005a052c0728a51127613241af89590072129401180e505f603ac48f809d07260c7c2e285fb0b76021c47e801708fe258c11c8a03054203242198a1c8297257401288b1005a052c1cac0fb00710e4e1f083e51566038a0a5c95d004a22c44ad802d09920d7c4ac8037010e052c04689468297294449d84a5004623f400b82fb02960a7414f82c9072608e45728963063e2af423f439391fa247c08581050df21c040a2806d0df9052e0118261029625940e28ac712c217142fd85bb08fe258c2428a7082971294094824b04c2052c4b2858b15762b1a18ac2fd06290936219810c8467130c113c45709e106865798524805b2544295853112ca258c2548a4e804f12b41af8a9e804b25740168025157203c40128073004e01fc4a383d31276058c4a8807511fa010423e846308ca259c17781a10415009e4ad8395155e009a014c233044e0ac2013c0250896009c577893a804f0084039803108f601041c9402587260934014807307a624ec094815f128e00942558a4312b2009c4b284a3008201c44b281db12c2130c17c84850906258c4af84f508fe13342ef4027849a0094521895907a624ec0af894702c625440138a8b0b7e176c2c484ab025211440e081db12c2127c579814b04960fac2924451808201cc0384025849a0f4c49d815f128e058c4a88073004a01044b382ef08a2082c2318465034306bc0d08a00894313f41584451898613242438364849b093400f83d312750e4e03a88fc849b11444ad84a1072625941e9893b094604a407880310ade176c2c48149049a2b844a844a189560bfc0098ada88a32abc1c9896500420f4c49d8129094201cc03f894700ea23f4020847b0062039407780e712a2247c556809d09e611442e444f385f60c7c1f0807101c6074c12d82b088f704a42b784518bb616240a383e7838201c21e9caef07290e4e254803507a624ec00f845112b60e4c23d895101e22b84018439385fe12a40098aa712b2121c1a8832506260f9c1c98ade88f7007c07a8acf006111461e9893b003e257c254845101e22be401844518ade13cc2ed824b15cd0f4e09684a915910e5603f8946805b25741e9847315ba2b344b28451159624ec0af894702c6254400f8473089600944ad802d006a118c1ca444f83a6068c022818a805b259400f844f0896257c23d8963158e0f942e485c30bb617e42f9856b0a3a007c12585e1005a003c48f823915a703e414e4acd88e62b52565c47315a52ac627c82b088a311445768ab0957312ac23e4ab1956211f623984c288a3257c23e895905fa11442558ad888a3256c2288ab189522ac2228c02112be11ec4b184530ae216bc2e58ac712ca13dc228445381e200ca228c451089615c42b785af0bb6172c2c4831f15960f84566893a87a725741e9845309062ae456ec4ab09852ae62298add12ca120c012895b0042128401a8463095a24ec0b1815f12a2251c1cac4c906ca2b1c2e485c30bb617e42c4856b15e22ae414c829f01ca00b40078aa7123e0e54060831695e304a4125814b03822ae410181b3154e2bda56ec48315a90546096815088a7114c2558af115ba2592578ca4312b2004c578893b003e058c4a88a8b0b7617ec2b68af781e200b2578c4ab025a2b26133815088a7256c4af8af112a2294449d8ac908c2115425384a912c2133407884528bc3039457b445392ca1294094802105f62b1c2e285c30bf617e42f0856b08a600b427a8013001e258c4ac891f15f70f5411c8512959303c40108afd14a224ec2528aff00422bec17d85710b5e172c5798ac9063d2bfe078802104c22bf64b28ac70b8617e42b58afb805a2be60098959090e130a57bcab9053d2bd6020808900e12bce22c84c295e3058c0ba893b128e2bbe09684ad15af075c0a743d392ba0f4c56b8aed895600d624184c2806700cc000803495d7097c0a84ae9899e13c2573c58915a12b961f08ae381f2292a56bc95d07a6120c5588ad58952130a566c2670a490f4e4ae8acd15aa24ec00f8ad712a20f4c570c56d0bf6)) (q (ReplayFast.packedGroup 6 0x764f1801b12e214b44f5853314b2271a00dc019002e26a4099801d011e021c4f08919037200540c9802713ba0cc401d835f13c605b423c81270932006a01dc019011e278400e8087002e04cc0dc89a91232064c01389dd06620be43ca402786a6160c4f089e306921f6a00ec9d5003200740438918803b005c4d482f9003a120400c819314da160451f857706160de4011c08f13c100660d389dd06b206fc4f18971002e26a400c832906620cac01d89e113aa03dc24383151266097448c81b9049a064c03d81050d4500660d389dd06b206fc4f18971003212042fb4019837e278c4b88357003213ac25d89d5013a00744998361079900660df89e312e20d5c00b89a9042e00e407b80fb1266091400c8485027615f42c087cb147e0f344ea835f004e29944c689e90046129427a43cd879a147225dc35709d6275400e84bb06c317042ae813b007203dc07d83608bef13ac4ea44bb803a14741e383cd126603dc0644361938e0864499435986b2278c0dfc533037d0d661ab81a713ba005c4d4871d091200f44c6832906c227841c98a7113d10d5e00b89a905f225c41ca89c702ee05743da42f982da05540b489e3131a29444e341a7802e26a40d3803d072a0d644e3817713c5069e17f82f9131a22c4194835306b20d5c4ea89e313c211dc24d84bf034e179448c8a21008217dc25d8971126604ac4fd48fd8b06278a17cc4b9147213bc4e3835905f122c601d80fb138e160c17c47dd93c22754243825c89e70ca400b89a906a60d641ab89d513c627840b084f28f6b278c4c6871d895a12240a8814f0286282c0a0460b8926050a2dec1ab0281162e17789ee803728f45354017811a006c00b89d509d6278c01c80fb138e05944c681d70b15005e0468017037f0e544e3401780361c744b8801713c605944c681bf03ae11540a6814102860844269c1a90163067c1584017811a00e43da832906c212244f08141028606ac10b891906f2182c00b80e5079a134c05885bc8f6b023401e471d82e2055c4f1870195de26322bbc34313c60cf419589e106aa277200dc08d0e02278c275801b13a902c62bb81050161006e046803d0652006a275c35f00790be629989e280370234275870113c62bbc4c6803d06b20d844ee871d00820f9c2dc860b00360f3417c851d06ee120452f81ab12e11c764f0830512320e5c1bc807d0d6d1c0627580fb0bc51be629789ea8d3302f41698437021d17de00e8479097e17945108a3d061629b41bb818d14bd13ce24d85f7010e00e427985e5144212ec305c0f7126517de0d389188bc714cc4e345dd8a5a27aa2dfc4f313a9104624d816702510e7600f816707c90e5e1cb841107390e4e2528023038a0e8c1c944d3803617da1f3c4a500461f2c1f3812886671264199831d0b8e29bc2e485e30bb90fae04e83ea89670784259433f81b6002a0d3c5bf067d010e0d384d30085180622f84e28bf7135c021c043031517e620283f50eb117de1e682f88be711cc53845f184b6038a2f7c4b1144917b621383d88bd310141fa869884bf097c18e433f802e0cfa2eec3b1097e0ddc2ee45e1890e0c4a2efc2cd021d177623983128a8315044a9893902c225122edc437021917661ea89fc8baf0de418545bf943613ca241c48309810cfe1bc833e87270e4c2df45d5891a0c4a2e9c05300151746216810c8727172c1c981288a8315044a4815d127915060b28177126d07660ec84b38966053a204c2c51535097617e825c824f049c52943838a6e102218fc3830e890c2629b8540826f049c09b413b824e04ea083c101020d0be617c830885f709b438e414785f60c7a094c129028d173e29b8a168a7b14dc29e453f8a6e14fa25dc343097516b62ee85ac8b5f17742e745718b5e15c22e6c5ef0b9915ce2f785728b3317dc2cc45a78c02169a2e2c60b0b891676305859c8b9317c42e9440d8bae10322e2c5d5081916b62ec840c855316b415445a98b520aa22d5c5ab0551169e2d382a88b87008c56845bf804629ea124c1710491062e097818a829f04b40a7437586020dd20a1c12b028504fe095813e828304ac0a0414d825a0532188c2fd06210c5e17e8316842b04c410a43c586060f122ddc2c70fb90c4e17e8312864b12d4192444f825e113a1e9c2fd148109761c58312804b00944ad825d00460f4c49d45a5853a0b2414f458b825a03540a64585819e002a1f5c06b0015009601285330a5214b44a8896512c60fac52641bf825a2b5a0dcc1b9055a06fa275c08d0071113620682a9089a1762266c343099912ee00d84cc88fb12c451c444d8bba16b21c9c5af0b150976012895b04ba16941e9893b066e14a44b2896704c203ec012854912c20e4c4a382ef053d0e4e094849902c2071423e8147089a0e4a23ec129038a29d21e9c5a507a60092186c12d04ce28ca12fcab5097d097601288b1061a059c49d812d02f6254412f894704ba075c0a643d387a611f225bc43709d50f4e09684b6861b22c4012834d061a12ec1e98024899b0be423b8aa8861b169425d83e1116200944ad82fb0932008418f85c50b8617ec2fc85bb0ad614b44b183e5123e00942948965099a256423b80130062100c18644bb8b4a009425d85290a5a25944b18261147612d41b587b68adf0f3c28ec2f906190526094814889e711dc25f444f89a6) (ReplayFast.packedGroup 6 0x246401d801711ee179c552802a804f00cc55285e7003627a400089e3092e00ec25f847308ea14cc01340338036005448c803b002e23dc015c07508a5006611f8018804f271c4f5823702850076560802e8037005c47b8001069a278a00ac00113c6005c47b834d002e23dc00a89dd004e007c4c684ef002a277400b88f7004e007c4c684b9029200044f1801d12e211e400d89e9092e00ec4e38239029e12fc13181dd0bca179c1588a3d154a049c1248033031a24cc0398a94804f052400089e3003a25c423c801b13d2125c01d8017158623da00ec027126604ac00d801513ba0bfc00089e30076005c47b80410016020c075802b006215ac3e580dd003900ae00b802b11ed020e00a89dd05fe04ac020800b004e005c47b8073011226a4041802b803e00aa041c03b13d2005c47b893301ce00cc2b587cb034e00ae4c684b9144a037c11c4027825600544ee82ff05f1007600b88f700e228940e084b90039008600b808111ed006e00b88f7002627540088971001e24cc020809d149100564f4800113c6125c01d801711ee0c64010801500e6009c539801313aa006c4f0836b0665009e1d1808b13c10076208898c802b005c47b8041002a278400e80110026003c4b889d512660e2c05c8a7e803b27a400b88f7004200044f18497003a0c741d383a5028e00544f080490076227444f802b1266039c018856d144228f401389d5071629fc546818d05ae049c08789710866124c18b402b808200aa013c477004d00ae00b88f7004227a400089e3092e00ec07880310ad62a9404e85e707ce2634096800b05fa16fa00ec01513c2005c47b80210076172c2b8801b01e200c200dc00113c6005c47b80110026003c4b889d51266124c1c5831707aa177200ac01711ee00844f4800113c6125c01d83a3002a006c040831d08e611dc23a800f0b8e27544f589330b920f541d88377062d006e00b88f7004227a400089e3092e00ec1d1801514e611cc23c808312e216f44d44015892e0e8c12f4001802e23dc00d89a900fe0002006c481061629b41bb818d1519000600b88f70002277419c89e90002277424e801711ee008400d89a9007600544ea8487003a26340e28393025227842c4835b154a0974017800d1231007600a89d513d200044ee849d002e23dc00d803b0e3a25c40158011003a2782015c48706b6097448c89a912e206e40c98794802b27a400089dd093a005c47b8021003626a401d889d113e004c539802f074a0e9c1d1856d0ad6288451e87cb14de069c0a3898d0e3a25c42408015004f1474185841d077e0e042e6840c800300ec00b88f706aa27840158001003e26340eb834b006615b45218a2113aa009c1aa89e1002e23dc1a5812d05fe096418a891905f224ca015c44b13d200ec00d89a9002e23dc1258933001e03ac015856b0f96069c4c6856d1442290c4ea8027062b005c47b800f09020f32125c35513c2005c47b83150496004c52189d4862b005c1a588f68497006c4d489e906aa278417f803b002e23dc017856d0ad628843e581a7131a04b4125891905f301044fd424b8b060d444ea8259004d069e24f84f4826f03ac4994079891208d40a1401b899204dc4b882f90652005c47b801b12320034125803b13d201e4017856d144209640d389d484b312042eb4137802e23dc00d8919007627a41ef81af092a12ac4ee813704b2278217cc9e1002e23dc00d891904b301d401d80910d7506be24484c2834f0d444ee849d026f003403c801d874629ca00dc01711ee0074008801b12e100760a4824b0076005c47b8aef131a04dc2b58031065200740d3413793d2127c09b8095049600ec3e58129038208140d581af1501092e00b88f7003e1c020a4c01701e223da09bc9e1026e00ec04489c7002e23dc04080ef0d0a183c30680410b0904de2c58701002e23dc4f083df04b206ac4b88011031a00ec4f4801f093e0be400b88f7003e00442b6856b147a1f2c09b8149042e092a17cc081005d0966044820a8497092c14c41d7802e23dc52881bf81ea271a0d4c56f13d5069e2c189dc8163005c47b8335065e278455089d48077005c47b803b13c6059c0bd817902e626344e389a912e2075c0a6814f04b211540a18141046202c201dc01711ee00ec4d48aef131a05640b18971138e12240a18141033f06a40cf803f844a0ac201dc01711ee057c0b5898d004f1c744b8401d802e23dc1948335065e1f7200dc1ab037d005600a819314d900662488142802f006c4b8801d004e278c00b898d0472006425c814f1416069a00cc02713c6006c4b8803b0285005e00e84f3003a006c4b880170286115451c4017802e26a400e802713c600fc00c87b702ee05844e3898d052208e2013c3230039006600e8329003223f2011c0c113f1006600e801b12e20ca401f82ff0032005c1a1834913aa278424980930286050416883210376034c53e401d803a277400c80270662008a013c01b12e21c744c684890286009c00b89a9007e284407d89c705ca05743d441bf89120502013c019004e008a0d3c141007712442ee4027804e275400c8037003625c400b89a907560d8c38e8489131a050c0a082d10076271c0ae808712320e5c07983790e2900ee01389d5003200dc00d897114b208d44f5893302960f3c043810b123203ac383402786be))) (q (q (ReplayFast.packedGroup 6 0x151218ec43906390d5e15b81e906ad0d6605f824c817b0b4c05e435782fe06721aac3bf0b890d4e2af83b886a3157c2224335817e0f62199c42d0d550c8e02f8a18863b0b6c087431985b628641c88a5c821b017c08643158a06141443a43098aae0922183c55700310be620d85ce85870b3c2aa82f4855305fc0f5840884bf0b3c2a34259885a092e2ab844484930b2414a82f2847f15541794223857a04d41418222817b02f4085423d89f60f1211bc237142a041a11dc05f143d08e60ff8a10846f13742108308846b10841c141dd86de0e020ebc3b50852110a02ac0550015073e2ce81c58a360bea0dfc5690a7906be21581ae8367020c1be41af8aa611120d4c20f031b0b040c641a7891e0c4a0d2c42d021d01de16b8076832305644bc4077885a01da0c6c2210b32180c29e41498596155417a8a19087206cc2a34147859607ec17a414380ba286209dc14504a1006600c84488063116401841398772112209bc5010a062072094c2cb015903d62ca85a281db107c2e7401980320b2c10080ac8187132c11040af848e0abc0db40ad8aae0bd200cc5570031026e20f85010a79025628085ba803302c400c402d956e12bc01640338186043a00cc01905920edc1798295006500661da80190856156416785450a8e122c273846908d60c7a03fc42d0bbd01e610783dc803302bc1da83b70756155c04a807910e221ec3c180191052222c26e807f0162221a03fc30700fe026c1bf407f857a107402880ad020d01e604a8557015e01fc1da807910861e044138885041e0404161842504e214dc28180ed0b3616642b28603061203d408381910b520b8403687fc81eb02b4058887c81db0b0c10f81350f7101e604a80af00fe0eac1b78079057a03b442887710842137428180510702020c184407986de1db441c842300f103b61b78095015e0edc1d580ed0f1e01441db8879015e13243e08135097a022c09e88fe812b155c21682cd0222025417a40ed89ba108415e820f0aae09c428183090c0618142cc85cd04420e041be80a5009201442e8877b060e1e1c058c427088902be1db85570fb6111421384010fc5026e2e6857880ff02441db855700fd020e2d7860680ff0bdc1498445084e00ca03cc4dd0706014430285cd070101de02e8110807706d40c284e2806700cc3a584010ea900ce20385fe8063119c271402b851e27d2010c3b709910076244813e80331f8443d80510f05005e216811080230a4c179400f813e0852006c1cf0b2a16aa000c019002e23dc00084b3131a007c01d800f12e20044006802f154a179c2b68a3d1442007423e802113c60d444ea84810a3a00cc09d4021893611e425f400d8002007423e8019002e23dc0078971002212cc4c6801f007601cc01089e106aa0d3c4f189d5005607040ed84111352161c03b8a21147a003448c402b80e6005c47b8071008201d448c401d93ba00ac00084b3131a129400c801711ee003c4b88011003e00ec44e889f003a01cc017856d0ad628f43e58a6d0276170c09482bd041e0b840bf85a90b42009e1388252803b277400084b3131a005c47b800f12e2007c01d8031004e278c00e802b000212cc4c684a5003200ec03f8ac4804f000401580270032005c47b800f12e20044259898d0076227444f84a706b6275403c807f0b7211fc52789ea80ff0004259898d094a005c47b801f00761f2c09481c100fe01d44d48af5123101e62528011003e29cc017856d0ad6288451e87cb14de0c2c28e8a6d0276170c094814706de0efc1e482bd041e0b840bf843b089900c64ee802b000212cc4c684a50032005c47b800f12e2004400f803b113a227c4f0802114e600bc09c83a1073e15b42b58a3d0f9629bc09d85c30252051c15e820f05c205fc1f1843f05521ae42d68417088500ae007897108f2278c2f98000804f006401d87b68033000400b88f7065211f44ee833b13c6000425380b0801f000400b88f7001e0ca423e89dd0676278c25384c4801f003c499801913d6005c47b80010966263400f802713ba11f4015852d13c500ae01d801711ee0d4403c89d5138e004c07a845108fd003e01389dd000212c401589d5001e06bc4f1400f802e23dc00084b3131a007c01d800f07ca29dc266402b804e2774000847d09260d440a189e30a5a27ac11b85e2804f00040418027126600642ee402781da009c00084b3131a129400b88f7003e00ec00780310ada15ac2ba87cb025207040158217044a08c415884d7008a062c27881a508c629f448c809b020a02ba015c01711ee003c510802b028503b601380010966263400b88f7003e00ec4e380ed1266003c018856d144215d4015852f13d6052423b89d50286050410b822d047a04dc00b88f7001e292404d82b1015e06940828918829300ec00084b3131a12944e3801711ee009c00f80ed08f624ca09bc045148a050a076c0190df1009e00b88f7037e005c47b8027046a03b4499402781ca04dc095809d004e050c09e845b001629f402081bb0b160a82093c3a90ac6103206fc4610059020e04189e2817313e410a4083891229c2019c0010a0a29c424289ea805711cc249849103522752013c23b027a0b5c501401d89320cec00884790039006e26b818a802b0ba4158400193d200ec00089e30036009c4b8801508f2134200ac01b002a) (ReplayFast.packedGroup 6 0x1b7c08a86ac818f031c12480ca8af31bdc26e86e88aef0b34085447f85a2282423f449f893e058c0ab88b88adb086410d89348abf157c41a456b82ae22fa1e5c3cb13d9158e3a7871f00a21c2a2a1c543116a23640ab88c28a87150c0b78163127d150e4aa81591305025e04b82f687970f2c4eb44d9859e150a251c42713f106f616882af03790e7e1cf84a309c51296067847c886709b4173433588660cd21eac2cd05e506260c484d8865b234419688d2865f26c419789b682ef04ac0bb41bb85a229fc0dd41b7808a0ac20aec15d094905de09781b682eb10e450c804107a905760ba815d02c205dc45e415d82ea23040ae88d68a6707b40c840af85a202ba118c40507ea0ff43a9403f846200fa26bc71104ea1c4a253c4d70ac614cc0ad8173094d158e26b817b02ca129a299c8af02ce24e226bc4d70a66055c0b784a68a6726040ac88d689af254c49e816311650e0e21e83830e061aa408b868e894b12944bb897902f622ea252c4a51196059446444a582ce058c4ca43c987ea0ff442f438987120f2223bca0f08ee0ac21e4c4a50792135c3c944a58f861e6c0fa86ca871312941c4450d88c2115428644fd828a25fa246c405091904ee170813a89af079c0f586b4891b0ff43a04241848212321c4c3890d7a07cc35944a583ee07c40fc8790879307bc0f386c284af0b2c12b439d879215fc1ce4225886604420bec265056103d607a854d0a9e12bc0be8533044a19f425280d501ae033c29284fd09ae0b4c0ef82991335135e50782b109ae15f2252c17d01ea14cc434811f0eb905f6039817d0b010996132857882fb15342a784af01ea01cc16682f309de05f42bb819f094905f62a682cd05e609842a785790562006c55f8ad3021503d607a87030a9a153c067817d039a27c42be4489891201f404088a08953245403a88ee8913243403a88d4839b18d408c866682fb18dc08c866881eb12a416582f3028e0bd40f2826b0a9a153c28c84ed04c205f407a8249091103d62b1856b028a073407a80b8891312a42a682cb05e609842a781470af212220bec54d05960bcc130854f09da051c17a81e50ada1e9c3b2879d0b0609242c3810105c21efc3d1817d0a6e0b1c107800c8b0f12841eb45838a9a153c25782cb01ae0f5c4ef84fd14c2150a2c0c4ef041115f623e83a88af3028426244a9895215d643481190f19131627e8214895313142ba824900e6153c2bb84b305ee03ec1eb8459095204fc0c887bc8aef13bc10245758aea0b8c381457590d215342bb84f309de15d417b45778a9a01cc10282f705ea15d613085a48397051413c81cb0275063628380a5031915c615d826d01da15be50285f48adb1c5c08987648ad71da408987268ac71dbc08987368abf1ef409a87e88abb09fc41a4221856a088229dc2bb0a7d070e0e1824e8a670b3417a44eb913213ac3f4452f85b20ac21dec42f07360ef41cc452d800601c21dec30f077901e6170807883bf14b40ef88168a5b09fc138883c8a53083c10f441f8a0e107c055818c83bf09d4408401b83be006a152c54f0a9a07464f883a8839b074415281cc890b121426184610a1d12b625681508a3b115428744f98142085227ac4850a1d13ce17a84ef83b6153a275c4dd1105063e0c7853a89cf119c22f852489a30c3c51444cd83ea1ec20ccc997128a066448244cb88be1392262c7bd03ea1fa225fc42f148d006e022801a8923100c4464243806610dc34c84b708ea1022120c2410922090a25dc17f033512c60b88978894f22f4455817111810e8625383a0844b08944344191896225240c888ca896312c40b38173126d12e6467897d02b22532258c8ad02b622ea0bac17502f2057c4c044ab91e605b445c43b194e20ec224ec49d118d12a62618a710952152a252cae91501127e4c388c702de250a24ec8b902b623ca153c1c9054e093a122c0c10489126e3be8a5a8827103c209839a893304c423b4185830a0ac2128c2751335071e15381c704a1084e1098a08892f156c2a64083846a020c0ee4495951e02f2249c04500e11236286824283bb108426e81dc89130ac40c283a8890301241ab422788aa089a23fc2b1030a13c223ec06f001511ee54380e288f319f433d847088ef084c00544118182104223ac0b70015114616f845088a72a34088445185ba1fca226c45908aa1492225c00301c5072e15381ca887f01140c5441b83ee1fa220bc54d0752153a208c30f029508960fc87bc837b08940de43cf88660f3a0eec04f075e07720cec4dd033900ce1698032833b013c0ce440d8b5e1642204c2d3021d0f5e06b83d686fb0eb41be4383824a0e0a1cec34d07390f9e05085f0847f0b3c11f4033886600ca1f2c2bb140d0f8e29489ca87bf0b344f9409f845e027a1b0c43906c10d7e1af85e087af153c2a680d5095e14921eac06702210f3e0878111008228aa02fc05f06b10f362ad854e84af080417a42558576026a05cc2570546095204fc09f01710f2600f841087632b542a843a9895e13c21d3c425058e14fa185c48d06ba0c2a1d2c037098d0e8e35086b700a21ac21d0c4a90aa10e260f486c686170e24189402f861629dc017439f891a122c1eb43978b4216d21c9c4d508290e46219804708290e0e08e81230d050dfe06e800a86fb10640ee43798c62046c30a436185b6)) (q (ReplayFast.packedGroup 6 0x119422e84c2800b283c15982c9059a001407582eb020e04d431f864b043211ac22e846f0a1e03cc031413588d61174096812b02690866235845d025a04ac320813589ca150a075c13501d5055617e84e312f60564466413588de0f5a031c62f0b06018c31640eb865e0bda031c12d025604d417e4005941e001416682c90566119422e806305d6086407584c7006e0cba075ca0f05920b3400282b300c60bac10c815501d6195431f845d025a001c237850f0a06086c01b80c50a1224944948161125d086e31f864f097a279a075c0fb08ba11bc287812d000e04ac062830101d6188428a81350436252a075c0eb0c5a192c32280a7084a140c11b84470c8503ae09a80eb025a04ac48e891b02c22482180c38d022e0c04316438d8c420c0609a812d02560c020aac2c90c8211ac22e832f006e196425e84e5025a04ac4b4898902aa268a197c2eb065e169210ec0a70c71086610c8610843725ac0b089408433184c22e846f0256143c30681350ada25d2031c0630c2618341418106832725544cb8193121d018e0318107820e11ac22e812d025613944aa898302aa265a083c46b08ba11bc320864b0a1e140c27289c480c711ac22e812d0256018c0b4862d0c9618fc079c3a70c0e1594272864b084a190422e846f0256140c28789a712de0864083406388d6119422e846f09ca13d41d28007018a018c09580e90c4a086410e896e80c704ac03180f30c4901ee1c688c902b225da031c92b1262086c4914005941e0b24166800500e6018c22e846f0a1e16242c2807b0af2245a2c4c46b08ba13922c2c45d08de143c2bc89a68b07140c31e4581825e04c416582b08af31974281867e8adb187c28186128ad30b3c50744e382d6055446240f181d603c407988a682ef11ac22e806105ae138c0bb44f180da13c42a7454785b6283a2a0c64d0a06195228ac6250a0618aa284c64d0c46029c31744c18c82140c32544b185be0f92011c509004512962bc86c6894716b42c484998b52237a1d6c6f3075a1baa024c0c1094500be017884d0092126439c83590961126601784a4809300bc4268499107e198409181250e721b5c0298462805f0124425866107f61ce4067802f108e0d64020800a8093035c39c8499107e012408f86d6870307a42fa404980921ce42168443076e101c420404980ee1f4c017884713e60d6402f82db0092210c4288845084208d426e836f0c0a17341c083ab0a2d11de23b854c8933198424c84c110991266166842d09311306166866109820f3c42344c189820ffc39c44c1859a27cc258c84701ae0fbc42544a5880a213224dc5230a3e0f2a1a0c5570a9900be06b83f11095007e215854d08ee153a009c0130682007c0174499821e005c23ec041001111de2578547099e126a223c429076a111a004c00913f50f6e00483da88eb0024252447180121262236c00908ed11a60048474867f002419f446380121612121c0090485116e004847c879f00241e7437f80120dfa05ac00901690fae0048a2a80ab002402a43e780120faa1eac00914f90c7e004831e87970024238400b8012002a18ac6910e761b6c0898772826f0c5409b8820846f0b1c028823680af002402b800a871f00242e941fb83f61c4c13f870e83f70a1414587a0801307ec004838e877b0a3c4dd43958aaa153a1a3c49d02b205cc4c5432987ce0ac20b4c541065205a40b6815513010ca61a38157096107ee0fd83290aa10e3e1de867c871b24e44a2815f115d0d1e4bb815b13290c064a6896d02c2250a0fdc0090cfa0e541a3859103f61df42c1838f071a18ec08d830083f711a423181fa872b1644004846908c6160c278806d07750d8e16682f0865303541944347886e1df2197c54d04c20bda181c303065e235a083c193020d0cd62aa82f6865b13c42a8432988c611b406b8524821b10dc0864303865a0cec1a389ac85ff09e40a2898485fb252c4a0815f116d06fe15d81be81db0b042b480ec83f701b427840098b0200220c6c1fb13fd00261948395031a185c00486650232166a0c6c39500120bfc17e8363076606bc336861d0cea19cc340842105fa0c0c0418653023e0464314863b01aa0cd4199842d05ae198c33c865f0c92043c139820f03190e5617f82fd0b220edc1b14009872a116c004846d0aae11242d783d5088a0bcc215842709820b2c16480c70a2a1a0422d813f0b160bf41e58973139215b432d45af8aae168e21484448b1719cc26e8652872b0ca417f82fd072a0d8c337439585fe0bf42c580730b220e541b44591865219ba2c5c3290cde0edc30e44c188d2116c1c685a286531304194858b007b023c01e458b8b5e0ca42c585908b5f1304194803d067a0d0c195832908c6116c17f85af098e27622d7c08f0981164617f82fd0b2227441a489ce8b230cdc19889d289830bf417f84c10b2216b619c834d068a27422d4c32b066e238a260c45b08c60ca417f84c1065616a2260c45b08c60ca417e82ff11be0cdc26088e28b570d0c47345a98686130447345a38856138a2cdc633085a1df22cac44108291646194858b88c6116c2604589867a0cac47241b3884a06cc1d343bd880a18a2180c301077a0ff430c458785920bd22c1c2fd05fe0d8c2c0c46308b6130a1edc2cd079d069e1ec81a707b515fe3de84bd10ed15f638183830d36) (ReplayFast.packedGroup 6 0x4ea0eac145049d05d61ea82b080c7018c0a4c06f0259018e0318149040e035c18f869d01ba0184070843d03aa05d40a684630dd210f436686d7075a117435d42078242018c1e580d70ebe018c0a48061063e048406e80d705ae10f40ea8a8f0aee2a64231803905d608bc25485010ea9075616b8a8f018a15da0bac0dd07aa2a3c01485768293052406b806305ae05d4091812f07fa1a5a0bac2d70d1e04bc1ff86dc81e709bc079414980c6049406b82d7025e123204fc043013d018e06b8063013f1abc08b869c80c7035c021c11b02421c2a008c00303a2028c0a483610872097c24583df0d56144c27b831d059e004404f8a1d00860bd403181d50a95010e02182b08293000c378814903a217e407a8175063211220e8c0a30aaa000a0a4c0030292028a0cec23109221d5a0a3c30f06c9028e05181af0005028e44a80030de2049408d83cb0ee901a627d80a30789017e02f8757023e219202fc12502421d0a001c6f10006051c034800303ca04a402f40698de2000c03481478f7607d43f34069912a01a4378811b0f1501a6234830108ea017e00186f108de219a001c89700be000c2d781d1040e040c001846900be1bc42ab830909de051c058819d0a2201a423b890a83a3017c00184690e8a07441a042078006017c12c878a80bf11a4180805f0de2219c08c878a80bf11a400186f108fa081c433833301aa1194067847f07d6017c2e88511033a03dc4858075119911fe23f82fd0842220223fc7eb10460aa43e6447d885a2a3c2bd419d8a061404415400380060b8c23e819c8007000c23ec30108d1000e23e800308d21bc408c8789100a0b7c06a80cf109211fc3f282a910fe1a6402f8275106203b4446447f81aa212451682d9111a15c4418446585be119223ec003024a1bc20cec003112a1bc408d878b08ea11a4067819d08f30fac50f419d833a1bc21e4c32d042906761ef819d07fa20020cec88105521f9a001c4690de221943fa811b0eea11e43ea819d10aa01c4001805f079111e6378886502361dd42348a2d079111de23b804f009a1d9a23bc7df00961dfa0cec19d10b511d61658469019e035416c83d5151e0ac42bb800f098a0cb62308467065911a6234875888df07e43dd446b837a11fa234c469023e1bc2234c75908d21bc4089878a88d3116c12c886688cb0b743f8446380e212dc1dd445d84ee13f222dc5f911290f5e16783950aaa0f5c00d84a10a990bf628182fc888f010410c42d9817a01040e6401f85b2007a153c59d0b260b740f68145054d10d625a8a24883f14842a8440d8ab603d21f5c05b0015017e02f835902622a3a1f3c10d016702cc1ec43e5846a07a42b7433f81a20cfa1edc0cf07b301ac00543cf825609321e5ca1906fe0c721e1c42704950e96035812b02190d46214835108850e3e21682d7145e0dfc087438d83e217d21c5c429146108961648a7883930b840a281ef0391077613a827b04e21cb20bac2db02e906760f5817f03ba10340ce4005859e10d400240c5801603140648059044908760438038800b001410e4221800a08821bfc00508f90de6002849a803f001400f433f800a0e3a02bc00500ad00260028008863f00141ed4301800a11d2121c00508d10866002833e839b00142314135800a090a098c00508b504be00283ce825b00141bf40b5800a02d2095c00507d501560028054820f00141f340fd800a0c7a075c0050795002e002800a80c72ac42a2400581d6018c00282a101fa04bc53c80eb00c6001415082d3020d03f60758005053e018e03180eb81fa03aa031c0630c8e04ac09680fd026a04c407d8190826b19ac002c0fd000904c632381f3026103f607e81350602191a09ac08d026903f607e82ed141d03f607e866b039a151c10c41cd835e03f6335813508d6119422e846f039a11e407e8077068f01b410141cd887a04d42ad81cc865f127c4c3895702b22372180c46508ba04ac09684c302a9055e0ab898a8547270c4c3815b12ad05561a3849d1286059c4b641358c3605540f2845d08de19fc151866b024a046408f867b0c72189c216833301aa19742bc850f0cc204d416e80ed037e19dc2108359017e19c40a5838b08850a8e30d846f054619ec18086390226189c06a80d7156e0d02151c11b060218e2061c27f05760f9453382a301850c061668a0e85fb09fc0df426384c60ac2175c1b700e108de211823685670ce42d4426d805e1dc20e5c2e10395019e2258066833b0b140ce41c785c2071a110c2cf043b155423b839482ef0f0c1ec401f8aa6007a098c6510262194450782cb03ca05dc0834131825e04c4297421b876e110a10cc67b023a18e2002c58100090736235846509e1055630d854702a9057e136820f044105560d78569039a01cc0928378820f19ac07ec0fd020d04d613f82750cad03f606b86390232041c232846f01aa149407e861a820f189c08a863881fb11ac232806d065903ce107841e800f0edc28b4005825e04c400282cf0561001622e846f000a03ac50782c9059a0bac079850f000e15e43138935043a1972079c0eb01f60012003c00701fa0312002c00501e6041c164813508ba04b4237812b0a1e055431f89ab032a25d209ac12d0256150426084b9032a22e40af8942820f0bd4079c12f02620ac417580eb8c8e04ac096816900c7)))) (q (q (q (ReplayFast.packedGroup 6 0x1a2a02bc20f057a16cc02b8a0d0a51015e29b85b10b660f744fb818e803b20d402b81ff003a08ec10081430fd222642af88090f7a1e3415e84250a06173c30186050b32163c111810503cd015e434883500ae050c44c4057803a0d1c030855d068e07f400e805705be11443b480d5022a1c9a02bc2b503ca03b417385b10b3a03ac08a805681d7079417385b103fa01ac0e687270e2e09cc10c873680af024404681fd0ed21d943c2842f03aa1dbc06d839900ae03ac0d881a3035a0e84158826304b6129a01ac8d901ce24aa00ec167011a050c01a820100da13a427587bd024e00745778542824f058c0b7814f08aa04fa01ac143024e0f3401a81fd0742053c3de8497011a059c132854909a60cba093c03503fa049c0a981d90aa1049e0468167024e00d43de817101c2055c04884a70c16134c13285510bde0c0c1b3887682e307f4046814d094e134c05082650791059e0b382010451059e11482ef05d205962a6854f003605f20b1c16702c605940bd88c282c726240b188f082df0a1c0b9816f02e223c20b9c8d902e626f2143c95512d205ec45a428185020d841574281867a0d241a588e282cf26f446c8167130509f6475833711c900d609380e5006a050c27581570ab60a844e4415782ae09f43d84035806a08a609380e5054100d60f28143054e07f40d683650069055e1408287102d00d626d855b045200d40a78156854f050c27442298f7e1ec43d184b10f3907b643481ed10110676072819c828708a4153886905aa04540a140d181a2015216ac3db0eb90ade06983d882871e340a182288277169c2cf813a84fb09f43d1405780ae0d5a114c2b710d20f5c15b886900da0ca40708228833b0fec0ce42b780da0d5444183230f1a0adc08a875c856f1fa440482f105fa213413a82df056e035c2db884d10120bc416f87e90b26167454b84ed0aa21464273825305f610fc10682d510690bf61e580d505fa1d721ccc0df083d0d5e1cc837100150d561718377024e0f2c17ec1150f190bc60f487e8824f21a400f8127057301b4152c55b0549049e178806d1012050c3c6801f01aa213413a82b9024e16c42fa81ed83da1ef2178c01f00da20243f480d5109a09d422b812784e61ef200fc75d003e0bf43a781270d3a155c070835505e213cc27782c9053a0bda178c0dd0e8a0d04291818508d21ca20c2c2f1099e03840c2435581fa1d7a0c2c2cb07520612093c3c3024e1d3407e83f10005049e1e180fd0006096434e875f0a6e1c2c0808755077e10743a284ed0ea22a641b7843b024d0c3e16082c70dfd0bf600f83070eb9007e3a787470eba0bf41c783570eba0bf41c7806b0e161d44211836f003e1d2c1fc83f684ab0c3c2a8401f803e1d7c29b838f0e16040403583b70a2e1d5412a85fd06aa0fde096875886ab10ec1aa435795061a7217ec75d07ee0bf43a7869d0e3e020c3a842fd8eba0fdc03687470e520f9403687290e9e14e41ff82df0e9e1c7c26e84210c0a163c1ab82fd0ac5115e2d8838085fb0bf429d87330c0a0b4c2c78481002d0f961f2874687ef06bc3af434587961032157c9d3068a23aa123c5ad093100ee01d82af048d0f3e1e7873c872f014421e83f708b50dce1cb82fa8317062c2fd837286eb11ec187837306e9075610781d483cf079c25d443980d608620f8c1f10ded0ca61678395047e006c194437d820e042a0eac2e103a90dce273855084ef01442fc418385a229e40c1821883ab09dc0ea405d80ba08042bb8ae306c501461b9837d080a014422b875108c6020c21c83cb0ebd10e621e857d03b610e2231c40506fa1a7222bc0630e3d0f3e1e7873e88331a1c092871a879f1a3c041874883b70e540ed82c2830f0c3c0c3837486fb01b40284187830e078a110c1fb05022a72028c05108621d3c09086e880a310c402886cd02421ca2028c3cf08620144110806308d60f3c2188051063e0484117405180c60df402884630d12046c37e405180c6101422b805108710df610282c280a3106416284dd0a7e0aa430286830b9a01441be869484af0c7c202846e84530b3c2aa823f072a095c2a6832700360a7411484d888df0ff43aa446b8ebe1a74234c2a90e3d118e08b81210d49117636486c10d7e03cc36244578d0e046c37d44398e1a046c34f42218872088211ac6f7046a1b1a1ffc71f046a1d7a153c55504ad09ce13982a687cb07a438f437b92220dec4d94381856e0e021e7c3ff024a048c22480e1079610c41f2408b87820e4404583ce87cb018c344868d0d0e1a4c34f827507c911261ff8123023a1c2a1f2c2bb07c910c606e83d887ff10143a34373880a1d3a0c4c37303110eb60b9894c82f313140ba416b82f205ac4b641858a9a06142a743a985960bcc547846a848f122c12342f187521532151c0d701c20a74178418d94fe06320acc2a311aa05644bf42a382de15aa0abc2a302ae05940b88942845b08b4158415782ae25b21b2c4550c0100ee01d81b886c30d341a188e0804710c4011431d83e207e43cf431987a6121c25341858a3e0c6410a818506f10c6622a845908ae0854531430f89aa09be023837483bb0c3c0ee826e861f0774145827f0e5509be39a8285101d097e431881b0a02204a127c27b0f4908be1fe84050d2d03ae27084df01d5016602c812c840f0164005413b84f2) (ReplayFast.packedGroup 6 0xe3c3e8811f07021b5403687ee831300bc1e08427082a0374023800a826b04d406b8832826b04d40178189016107b6058882e8007000c0f6401d800600720a1c0030285007e001801e8473000c2bf42338006157a118c00309d508a600185ea8447000c3e242138006202a0f8c0031129077e001875c83b7000c38b41cf80061e9a0e5c0030f61070e0018764837f000c44441ad80061fea0d1c0030ffd065e0018882832b000c4474193800621da0c4c3db01ae000c41a81d100021db40c485571031062608c86d480cb0104043806482f70e44004404f82f61d84027876282f7012c026879682f3000c2ba416f80061ef20b2c1e5032606540cb88fa82c710b4204415f80da000c0a182a482a70f44209414f80061e32097c1af1071023e01b84c880f3053c097808f112e14dc13f82b50f16040439785fd0c1216742b380d500da212c2328807041e01e40e181ce811f000c097808f1132023c09783f11126145c1db83f910f1023e0a7812f0572054c39783f10bfa167406a808f038a211a047c0d50a2e01ac04780b5045d054e001878d02a60fc43c341538a2e0edc1fc877a829f20cc0018835026a145c1db83f9103d04d61f8882e825f000c0d78142824f15240c48378824b04941f189bf0a562792092c4ff0a4e0f8c29889c08247000c20d412180061f5c26686de823b000406b801081eb000c07a411b8006103202bc2dd00ad045e00187e881d7000c44c405785820b9c0df840b00ad0006180800080870dcc0e740018242000c0008043045200cc075404385b2000c02180010da605ec3e783f1055220b40e588248087000c00083cb092a20da017c003106900061f0811b0086045c00180430a72085c06a80cf0246047408882cd005e05e400d84eb09d20ac4262851b0001048e00186df07be0fc4376404380860f2c4064043808604861f0811b819e10b4547807106b2011c20a823d065a0f12021c11b0086000c15a82e3042e03541e5884f03be146c17d85a10b6a0e3208ec0030689010e00183cb10d60c7c021411b82360f2c367411b823603541e586d903e206b40e7411b823609641e586e28237000c1e586f4822f000c17185390ab603d437940eb87e2200a04fc0031099018e00186f280bf000c404404387e22242002c8690007000c04f80050086084c0984003800a068c002800300be018c09a80eb000a000c02f8063026a1b44090872c80c70014021800300c2018c16b83010446028c09783ef0e61017e091811d02361b42002c0050006017c1ed844880bf000c0028153070500161e5800480a31a740fb871e800b1014002805f024a0b5c0308051022d0496001844880bf000c1ed800500c6049a002c135029e017c002806d026a000c28182f904fe180c30485990ace04941c0871e824b0fd411c82330e4a043407080a502be1c8202fc135029e000c20c805f024a0be413f86090ace0e04344806f025a17a202fc003026a10641c1843d0d1e0f3c0b1837107ea04b402f4163886e000c20a83fd0e820f04093414f800610f43a4823b024a1a7c036823907ea10dc2ad875b0a9a153c20b83e90725001609a87470007000c0368004822f04bc1184003800a076c0a780030446045c09081110d5d000e002813503b60594166816f025e058c0014165826a2a2409a869c800b010c1238555059e085c1ca80050a9a08e4257823f05860594130826500c628ec297844f09b1091e2028247049a095c1fa82010086085c16582a30eb1095e0a78246849b091c1ed814f80c6053a123c13504ae04d4394824d008604d404f830f0a6e1c7c385817f02020fd43ac80e10e72091c397424d826a1d7a123c0790bf908ee386811d0e9108e61ed827684671bf408e8722845f0a6407f41cb87ce072a061c5030185073e15a81ce836306c40a6416f859a05ba088c2cd022108a602187ec844703941cb41e786fe03fa0f0c5051125076626e886c83ab02fc19f824c839f0b7421941cd8506087a09ac0d707b604d20e5c35906022a3a0d6c1cf0b6104d61fa80a307ae000a091c6a7024a1daa05ec3f110c1027e04f80bd035a0e0c0198123072e014420c80a307960f3c09283ef0d2d048e09a8382817b085c1808042813f085c021806d042e02f402182c900de027c0b781350486071c085802b00cd02f610b80bd008608e406b8539029d02f60e580bd0245072e14a8217008608e411f878f02361bda0e4c2470b5a0acc2d5416b839205ac25541c9934a0eb4467416d82da1e620e3c06f03a611b20d8c1e1146a05420d6c217034701b402141678486042a0b1c3ef0ea9010e0b1804302cd063e230851c82f303540678493056205e41e4417b85ae033c06a8a8f07aa05e408582b10aa2037c007416382c6010e02183db02f505f621a85ef0aa1006e21f801b13e215420bdc04301ae05ec0a9804282e3146c0b8417b84920fd40e84043808610c42fc4173834205f42a8404382e605ec2498071044a011c2258051097e010c117417d874208ca0bdc2c902de124c296822501c505ce1c1849305a604d42968a7900a2038a0b8c59d0b2607bc13c81cb038e07220b7c051022310dc2ef837f0221059e06b83f51065058e2028732817b02f40abc0530399054e1fa80d70145053e1fa8002827f04643c3412787ea028a091c699151a02f2075c123024a)) (q (ReplayFast.packedGroup 6 0x5bc0a2801d04f201dc08b817f05c20b240ff8063058a14dc06b801b029a07c4158889b0a36083409d400d8006055404f802701d6046c03a81c1001a0064154811702de09e40a280d7004a05340f8814f0a36013417f8903089a06ac03283b1094d003602f8003004e046c03a811702fe03ac16280f502aa027c17081c105da14dc0f280250036053c15880cf02021094025820d001a0f74276858d0bfa15440cd853d012a131409984ff048a065202fc0270236000c03a81c101d6055404f806102de053c13c8145058e109406b814d03e2146c0b8898507e217f422681950e5e14f41d8802f09fe26042088238804f03d403985550261000e013800300e604c2001c0270066050c001800502aa027c2ad82508007009c0368002804f055404f833506c603ac0a782c7004e00cc04d8a11005e083c39785030c061664085402780e603d401380d703a1009e1b1814f066a03ac508802f0e5e17f42ce8155013e0c0401382e100bd009e0aa809f0a36083c013415581c207c406a83fb03bd05260ef8113023e053c0128004826304c4019406780ce00ca09ac3fb03e104c608e8178825f0fec0514111946e28e2046c50303c101f603e808c821705bc11981cc81e705940cc40e380321e6426e87c0818b047c12f403b85a206e401d81b4813701dc5094099861a12cc2a8408d806e0edc04c408981120d2c1a4833111cd022613e834d0672276203bc077003a0f6c0fe820100d603cc044808d03b502260358077003a0b44044816701e607f410080e3011b023404d854f044e12cc538815481230a2c1274077812201dc1ed820100d6086414f407787b601dc062808d0a2e1ddc07840c587b60312079c47109a5038e0e58115038502de08a877901c61e2a00cc0f310ae02dc00f8197045209643c08113003200ca081c3c102920e4403840f3816e007c079811f006503ce0cb80f3076e040a079c19701e6145c43e4103816e007c203886e81e702dc201801e816f065c081802f0666044442b810b056e220407980b68223065c0818309005d042e0198197020600bc19987810232215a081c0d702160b8c10b8881022201e408180e28223042c019800102321e02085c0d7032e22041f8887d045202c2079c857032e109c3c08119088600cc1db82b710de0fe444040e3816e0fec1ed80e3074a007a071c3fb0e1502de1ed80b707f603160eb801e816f0b8c0a1819505720fcc0ef40a7820e01ac216810d06e9018e0a180ea8067018c01981af0ded00ce05386e1057614e408586d705ba09d407986e9018a00bc07186f10a360fc437780330d5e02dc34e80cf02220b9c0f281310bfa04bc1d34131814e1b8408586d705ba09d415d80f30dd2031401780e30de2146c05b869d019e044417384210b3a02e409884ff0a7a180c2b0853502c21aea098c0a70dc2042c36b82dd04ea0aec29c80f30dd2031401780e30de2146c1f886ef00c600cc35780b70d3a033c060811105ce079428b83ab02960c1409781b306de1baa097c4db094a0f540dd4111814e1b8416e85390b6216cc2ce89f704a608d410682d102e903163748421014e1b8403180c50b9e1bbc2fe84270b3a071417d86f10a320f0412a841481e7042c36b8063025e00bc06286ef15461b9c088806302161b5c097802f018a1bbc55186e701ae101c34e40c587e203cc06286f0825f04bc37783f101c61bc2097c0a70dc2018c55186e7025e02dc34e412f81ae04461fc86f08217035407081110d39029e0318557021600bc281812f0d3a0a1401286af014e109409881a90dad04c6085802f0a0604bc34e80250d5e029c031834104c20bcc16586c7046e168c374412f80c6035c37883f107861bba088c3fb0de1042e03183090d3a155c20180b10ddd038e03180e30dc2155c164854f068202b425784f301ba061410240e3816e031606b869c816f018c08a86af010f0b4c00b837f02c5020e2078442805b1d14016834080fb021c0f3407580be01d407a82ed03a60ac4050813080eb017c0ff806280cf155407a405988aa132a029c7c709ba1ff2012c05301ba0f64012825900c5009602980d700e600e402980e100ea0534166806700b2042c03980dd01ae044400f825905d60eec09780c50456009403e8159091209ec0e740758292014a033c053022201cc1e580d704b201d40e0823109d22a3c01c806680eb014c12c81110796020c096406780e60eec097806700ea244a041c06f035a084c1118083034501f612180450051019e451807d11d9014e02980110002062c033844b00e1019e0c582cd00ce295c0c08189026a081a033c0670316014c008800103a604d4071406783160b341b1818900ce067405b8130833b0674033c18b00a6004400085df086e019a0cec0530022000418f8a90806b00d407780e91151062e18f80530022000406d8479003e09640ce405d91ea03bc4e24053837e077402e806d00a60f640c5813483bb0b341be41bf859a0df4029821883132b8c0854135859a289a097c1bf075e065a054c0610af9026e10481430ab500be017812f026a1ccc04d83fb1065026e017809b03da0f1c04d81350e6614e40c4876d019a02a428885011269062607083c7013604d429c802f04b214440ee829b0a02273204dc1350e6600bc2ab881905760a2c0c4882f013618242b381150eda) (ReplayFast.packedGroup 6 0x6a013c4b50251006e51c83250251004e0a48037002604bc0988123003603b418884c913a5006e009804d01f6009c00d809701b600dc09884c901d6014200dc0370292009c1888013009a006c172806500a3014404d81390f5a217c13c80d91075006e06d801a804f024c01b8013009a05241ac8067004e02f4032807d00f202b409b8283102901f607d803701b601f400dc4c9003502f601b82e500ca0532056c06501861eba013c3c101ee02b2009c027006e00f2001c0130005002600480028167165400140ad829e000a04cc5ed00050256125800280fb01f400140838106000a048ca93000500b60168002811b2a1400140498092000a045c341000501fe03f8002810f0c240014081815a000a03dc709000501be213800280c31564001405d888a000a02dc441000501662168002804f000c0eb80370a2e016408180270992276202cc311139e046c26489d080a304e442c404d8006075c07d8037009a014428b89b50622040c4d6405181b626440498051135a0c2c1af83d3136e253c07981b902d9014601384c9136d013600181d7006e04bc091803d000603ec01b8517062226ba003c003009a035c02b840310c2001c025404d8006219c0268003084e02f2026c21b026d010600182d7034900d61b4808a803b0b841ce401782c600ca009c327068201da004c55705e50016001803500ba047401a8437000a043c00b805b0011001601a805d0072018421b8025055a0b6c169813d000a0fac0b28109088e14b406e8a87070e013414b8377022e023425681e3012213245388485028e11cc0098051003a0252009c99312ee01ec4c788c90102004a002c2d305b600d402e8061086e00942ed809d01922a4c1d9804d000a12dc037804700820e2425f8059090603ba002c2d3004a0a8401a805d004a0014012803500ba00e415682d315260ecc03881110132132409a815d03f501761d283e7021a12dc0044035806a000c08e80b302ae174201ac003010e00d2026c025009900d602e806d02b2000c09e801f004a0f2c27482a100d60264062821d06fe111c096803502e6056a062c1070ba101760ac8003085a04f400f802500720f2c10584e905420454229809901ce0424079805d071203a202ec025003210b4229810905560f2c274801f00de042c543841502560324288806904d20174062845c81cf13a410580e7006a058c2524165885a0fac1c2844701ba11ea09ac991119204d44ca40ef8642006a064c0c907a205ea074c07b01c6265a073c0e701de03a445240e79192039c4934159871e000a0a9c3b5000505161db800280a7014c3e44041808e01041cd414380060edc025405d86f60172099c08b0baa0482010c021000504860998131024223a2099c8f10266276a076c51700050386221800281b7056403680768187026c3d540a98096015a052c7d903b20062039c2670249015e00f80030852092c001801f00ae1c2c534807280af1d1c001801f0796021c030875f005e1c7c13f85030152014402b873901c2036c3ac83eb0bb602941f880c30eaa136c0a9817a81531d1c0018087005e09fc1e5875f003e018403683a50e521d5416f83e501d901ce0eb8032800b0014019401b828a009c0a1400581ea01cc0b2801b0152007c08f800482cb03d40b28163023e044c1c7877882cb1c640fc87468253143409240118786000a000c001002103d6180812900e60c7407a4129860204a40b287c703ea1e7a0b2c1eb03de1e62094c00303ca04a20b1c16303f207d43ec41638f3207dc3d941618766000a080c38b000501f603e810082bf0b24017415b894e038a0acc30700050556233843e829f109c0d3414d826e219a0a4c1d7000505164cf81231341050e098899c81eb1ecc07a8032827713a448088f91212241c0ad80e2804f0d0c01341398802009a09bc3f9004d04d619d802682670ce40134131866e009a097c331004d048e195802682430d34013411b8692009a08bca371449006e039801a822b0394110407985c601e2006c0d5001901a61f480688217011c0c3408381061342081c33d004d01de1018077041104061e98311048a142c18940fd8852000a028c0510e8d03d60fc81ef0fed03ae17289a4816303fc078801e814f0a041b68026813f10ac001409b8636009a04ac92d01ce236a048c091051a0a2413c87348123024426b408986d60224013408d86ce128c013408b8392009a025c407004f009c4298193060e155c025407581fa000a033c0b1000501962ab800280c70f041cf405f835e000a026c38f0415012e1a88138804f012c3a5802705c604bc013800305c6012c18a838f0b2e021c38283cb01c2040c14d8511026e082c4cc40278096000c036874b022a1dec04383cb071e207c43c87f9009a1f6c070802703d221042b88872809b000c21c80a680970f6c00180d705c60474051877b02320fc4372851706a602c2013c08b0a2d0076046802e8037048c0904003803600cc00181df00d604b409a401b8292000e00183db0066035c0f88001003600bc14a817880370f6c01980d703e200040bc801d003603aa00ec0d703e2055404f851b07b600040a782bf041e000c13585030e5e17f4301859d0b3215840b7821f0a6a056c05c401b87b6019a006c06d0299000e001800d02be00ca001c155013e000c03a800d0066))) (q (q (ReplayFast.packedGroup 5 0x44c006401f823e003200dc0070409005e08c800c802b09544f8826e801300340378059027e2182001c00700ca153c1648587002a0024175820515ea000c0de401580ca13ca000c00102261e3a000c1130f0e141c05582170a22000406680651269003601980078292003404683db003e01ac09680068027000402b400f8aa2153c034804701650006007800101f60024165801306020812007c00101f60132000c0d70002008414980168003019406b801b006a000417b8293010200b415681168003000400d80d70642036c044805107710006032824901aa019c06780190036003c0448161006a035c06d8001062e032c22c80ff09f20052010c08b089a01ec04a400f801e0ba4149829501ae289423084f90562006606d804503a601c2007c00f01ae006c512807500ce009a007c10101ae0bbc512845f08c2295407f809d05da0184511801b0032029c02d802104de10541e2800b016a003c0db402180360ef40c7812480330bbc06d801914aa006c1a789b88037022c06a80d70341005e07f809d0022019401280c68017021c0378053018200dc0a5850b00c6017c00d8021009e0b6406a817d076206c41b480fb001601b40208045002e0b44116803a802f005c0a08169004500de03780e100be0084060804f06ba0d6c07f80cf05220b640058301036229fc0228077007e00ec00b8191004700f409d401b81820084027806f00ba012407083c1006e034c011850b069e002c1f6801b024d01b618080768043019c01080d7026e0742027c16101050076212872f04e2083c28185fd0c0618140d4859d0ac215cc08280b904a614d400e80848097040402540298052033201ec04f0745006600c83ab011a01b41d580910f0600cc08c803c80db0ebc019406380de02ec0bb4007800a001a020ca7f0082297a010c02102920034076831080ab03f40704053801a0382010c4c9001a0154053400d82a600840a28053001a035c1904055802602a2029c14300ad001e05b800680a303f404a404d80ca0bda01ec01900660ebc42e40378782026200dc06f00c5003602f8013006a0f4c00680b1062617642ea84550242006c071831900e6054200dc0130162027406d80550371003600980350112003400d813301b60f4c26d81b904ba123c06d84db037203e406880af0531006e0328013006a019c188400d802600d41e980db09d20484071816b0036004c274812101c610c4009808900b613a4090803507a6036c01b8295014a01b400681910a6607cc0294037802613a40908079012a029200dc013006a0b6418880bf07be07541174013806e00f401b8013011e038404f80ed01f6) (ReplayFast.packedGroup 3 0x3403a802100fe0044000815f001a01d4012802900320ac405080070062000c10a40078052003400f802101e2009403f80e50036001c14e819f004d006e0108029001a01d403f8011000200bc0e3801a80530204006402580220094006802100ea01fc000802e804b003403a802105920a3c108802b044a071c0c1815504810086006806500420394012806701990096012800c804300340128067001a0b2417980e5001a0b2417a801900510046008800c803f0394019400d800a008400f877880030004006401d803a003201ac0f50019001e003818c8067001c01c402d800e028a013c0071501008e00380708043)) (q (ReplayFast.packedGroup 2 0x5c41f40058006001c00080cf005a0fc400480e10756005420a801300460014017800b001e037c1e240058022000c006805f000a005c41f801d10d900160018005002200343bc804304d9004e180800080230354000400d806a0002003c00300aa058400080d7026e00b2000c00100ad000e00980018096) (ReplayFast.packedGroup 0 0x180d70001000e0018005005a146c008800304da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16515 : (runProg 6 (evenMask 217) (s16515,get4 s16515 0) p16515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h56 h60 h64 h66 h79 h80 h84 h103 h108 h120 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s16515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5566,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1241,(R u60 (R u44 Z2256 44) 60),Z3875⟩,⟨⟨(R u16 Z371 16),(R (R Z5803 u56 56) u120 120),(R u16 Z371 16),(R u16 Z371 16)⟩,Z1427,(R u49 Z2532 49),(R (R Z4716 u56 56) u120 120)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6959,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u113 (R u65 Z1704 65) 113),(R u60 Z2958 60),Z4909⟩,⟨⟨(R u93 Z1070 93),Z7582,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1948,Z3495,(R (R Z5161 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5615,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1330,(R u45 Z2337 45),(R Z4058 u84 84)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z6720,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R (R Z1465 u84 84) u124 124),(R u49 Z2589 49),(R Z4752 u84 84)⟩,⟨⟨(R u16 Z795 16),Z7209,(R u16 Z795 16),(R u16 Z795 16)⟩,(R (R Z1813 u67 67) u103 103),(R u127 Z3038 127),Z4967⟩,⟨⟨Z1124,Z7654,Z1124,Z1124⟩,Z1982,Z3575,(R Z5341 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5668 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1354,Z2475,(R Z4262 u84 84)⟩,⟨⟨Z501,Z6812,Z501,Z501⟩,(R u29 Z1507 29),(R (R Z2675 u120 120) u124 124),Z4801⟩,⟨⟨(R (R Z932 u66 66) u84 84),Z7498,(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,Z1831,Z3183,Z5005⟩,⟨⟨Z1148,Z7721,Z1148,Z1148⟩,(R u109 Z2110 109),Z3641,(R (R (R Z5413 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z293,(R (R Z5734 u56 56) u120 120),Z293,Z293⟩,(R u75 Z1396 75),(R u113 Z2512 113),(R (R Z4498 u56 56) u120 120)⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z6840,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,(R u29 Z1564 29),Z2779,(R (R Z4855 u56 56) u120 120)⟩,⟨⟨Z996,Z7542,Z996,Z996⟩,Z1863,Z3333,(R Z5073 u84 84)⟩,⟨⟨(R u71 Z1193 71),Z7810,(R u71 Z1193 71),(R u71 Z1193 71)⟩,Z2189,Z3767,(R (R (R Z5484 u56 56) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5577 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1252 u84 84) u120 120),(R u45 Z2299 45),Z3879⟩,⟨⟨(R u71 Z382 71),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u71 Z382 71),(R u71 Z382 71)⟩,(R u60 Z1431 60),(R u113 Z2552 113),Z4737⟩,⟨⟨Z714,Z6977,Z714,Z714⟩,Z1734,Z2991,Z4916⟩,⟨⟨(R u93 Z1088 93),Z7618,(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1962,Z3505,Z5178⟩⟩,⟨⟨⟨Z153,(R (R (R Z5628 u56 56) u103 103) u120 120),Z153,Z153⟩,Z1337,(R u109 Z2357 109),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨Z472,Z6759,Z472,Z472⟩,(R u29 Z1483 29),(R u113 Z2603 113),Z4757⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7235,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1818,(R u60 (R u44 Z3060 44) 60),(R (R Z4975 u56 56) u120 120)⟩,⟨⟨Z1132,Z7680,Z1132,Z1132⟩,(R Z2001 u7 7),Z3593,(R Z5363 u84 84)⟩⟩,⟨⟨⟨Z247,Z5693,Z247,Z247⟩,Z1359,(R (R (R Z2486 u80 80) u108 108) u111 111),(R (R (R Z4300 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z509 u66 66),Z6818,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u93 Z1527 93),(R (R (R Z2679 u84 84) u120 120) u124 124),Z4811⟩,⟨⟨Z960,Z7506,Z960,Z960⟩,(R u44 Z1835 44),(R u127 Z3242 127),Z5010⟩,⟨⟨(R Z1169 u7 7),(R Z7726 u64 64),(R Z1169 u7 7),(R Z1169 u7 7)⟩,(R u44 Z2147 44),Z3649,Z5429⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z5743 u56 56) u120 120),(R Z299 u66 66),(R Z299 u66 66)⟩,(R Z1408 u95 95),(R u113 Z2516 113),Z4536⟩,⟨⟨(R u16 Z577 16),Z6851,(R u16 Z577 16),(R u16 Z577 16)⟩,Z1643,(R Z2784 u120 120),(R (R Z4872 u56 56) u120 120)⟩,⟨⟨Z1000,Z7552,Z1000,Z1000⟩,(R Z1868 u108 108),Z3341,Z5110⟩,⟨⟨Z1203,Z7844,Z1203,Z1203⟩,(R u75 Z2231 75),Z3800,(R (R Z5499 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5593,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u93 Z1281 93),(R u109 Z2315 109),Z3990⟩,⟨⟨(R u71 Z389 71),Z5845,(R u71 Z389 71),(R u71 Z389 71)⟩,Z1442,(R u113 Z2557 113),Z4741⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z6989,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R Z1760 u66 66),(R Z2995 u124 124),(R Z4940 u84 84)⟩,⟨⟨Z1105,Z7634,Z1105,Z1105⟩,Z1966,Z3533,(R Z5313 u84 84)⟩⟩,⟨⟨⟨Z165,Z5638,Z165,Z165⟩,Z1344,(R u109 Z2361 109),Z4146⟩,⟨⟨Z485,Z6798,Z485,Z485⟩,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R u113 Z2613 113),(R Z4784 u84 84)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7284,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u44 Z1823 44),(R u60 (R u44 Z3068 44) 60),Z4984⟩,⟨⟨Z1136,Z7691,Z1136,Z1136⟩,(R Z2053 u56 56),Z3614,(R Z5368 u84 84)⟩⟩,⟨⟨⟨Z267,(R (R Z5703 u56 56) u120 120),Z267,Z267⟩,Z1382,(R u49 Z2493 49),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R u75 Z541 75),Z6829,(R u75 Z541 75),(R u75 Z541 75)⟩,(R u93 Z1531 93),(R u113 Z2713 113),Z4827⟩,⟨⟨(R (R Z986 u67 67) u84 84),Z7514,(R (R Z986 u67 67) u84 84),(R (R Z986 u67 67) u84 84)⟩,Z1847,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R (R (R Z5032 u56 56) u103 103) u120 120)⟩,⟨⟨(R Z1173 u7 7),Z7735,(R Z1173 u7 7),(R Z1173 u7 7)⟩,Z2171,Z3684,(R (R Z5439 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R u71 (R Z349 u67 67) 71) u103 103),(R (R (R Z5764 u56 56) u103 103) u120 120),(R (R u71 (R Z349 u67 67) 71) u103 103),(R (R u71 (R Z349 u67 67) 71) u103 103)⟩,(R u60 Z1417 60),(R u113 Z2521 113),(R (R Z4606 u56 56) u120 120)⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z6869,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,(R (R Z1653 u80 80) u95 95),(R (R Z2836 u103 103) u120 120),(R (R Z4890 u56 56) u120 120)⟩,⟨⟨Z1004,Z7559,Z1004,Z1004⟩,(R u109 Z1906 109),Z3359,(R (R Z5134 u56 56) u120 120)⟩,⟨Z1209,(R u60 (R u44 Z2245 44) 60),Z3854,Z5526⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5604 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1321,(R u45 Z2331 45),Z4024⟩,⟨⟨(R Z405 u80 80),(R (R Z5864 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1461 u84 84) u124 124),(R u49 Z2578 49),Z4745⟩,⟨⟨(R u16 Z791 16),Z7029,(R u16 Z791 16),(R u16 Z791 16)⟩,Z1765,Z2999,(R (R (R Z4948 u56 56) u84 84) u120 120)⟩,⟨⟨Z1114,Z7640,Z1114,Z1114⟩,Z1974,Z3566,(R (R (R Z5323 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R (R Z5648 u56 56) u120 120),(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,Z1349,(R u109 Z2365 109),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨Z492,(R Z6805 u64 64),Z492,Z492⟩,(R u29 Z1503 29),(R u113 Z2617 113),(R Z4794 u84 84)⟩,⟨⟨Z906,Z7490,Z906,Z906⟩,(R u44 Z1827 44),Z3158,(R (R Z4998 u56 56) u120 120)⟩,⟨⟨Z1144,Z7706,Z1144,Z1144⟩,(R (R Z2079 u103 103) u120 120),Z3632,(R (R (R Z5386 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z281,(R Z5725 u103 103),Z281,Z281⟩,Z1388,(R u113 Z2508 113),Z4430⟩,⟨⟨(R u75 Z548 75),Z6834,(R u75 Z548 75),(R u75 Z548 75)⟩,(R u93 Z1535 93),(R Z2731 u125 125),Z4847⟩,⟨⟨Z992,Z7523,Z992,Z992⟩,Z1854,Z3306,(R (R Z5043 u56 56) u120 120)⟩,⟨⟨Z1181,Z7770,Z1181,Z1181⟩,(R Z2184 u108 108),Z3739,(R (R Z5460 u56 56) u120 120)⟩⟩,⟨⟨⟨Z366,(R (R Z5784 u56 56) u120 120),Z366,Z366⟩,(R u60 Z1422 60),(R u49 Z2526 49),(R (R Z4660 u56 56) u120 120)⟩,⟨⟨(R u75 Z594 75),Z6947,(R u75 Z594 75),(R u75 Z594 75)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2928 113),(R Z4905 u84 84)⟩,⟨⟨Z1008,Z7572,Z1008,Z1008⟩,Z1937,Z3455,(R (R Z5144 u56 56) u120 120)⟩,⟨Z1218,(R u60 (R u44 Z2250 44) 60),Z3866,(R (R Z5547 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5567,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1249 u84 84) u120 120),(R u60 (R u44 Z2258 44) 60),Z3876⟩,⟨⟨Z372,(R (R Z5807 u56 56) u120 120),Z372,Z372⟩,(R u60 Z1428 60),(R u113 Z2549 113),Z4733⟩,⟨⟨Z671,Z6960,Z671,Z671⟩,(R u113 (R u65 Z1705 65) 113),(R u60 Z2959 60),Z4910⟩,⟨⟨(R u93 Z1076 93),Z7583,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1950,Z3496,(R (R (R Z5168 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5619,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1333,(R u45 Z2338 45),Z4062⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z6726,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u29 Z1473 29),(R u49 Z2590 49),Z4753⟩,⟨⟨(R u16 Z796 16),Z7210,(R u16 Z796 16),(R u16 Z796 16)⟩,(R (R Z1814 u67 67) u103 103),(R u127 Z3042 127),Z4968⟩,⟨⟨Z1125,Z7673,Z1125,Z1125⟩,Z1983,Z3577,(R Z5347 u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5676 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1356,(R (R (R Z2483 u80 80) u108 108) u111 111),(R Z4278 u84 84)⟩,⟨⟨Z504,Z6813,Z504,Z504⟩,(R u29 Z1508 29),(R (R (R Z2676 u84 84) u120 120) u124 124),Z4802⟩,⟨⟨(R (R Z933 u66 66) u84 84),(R Z7500 u64 64),(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,(R u44 Z1832 44),(R Z3206 u125 125),Z5006⟩,⟨⟨Z1149,(R Z7722 u64 64),Z1149,Z1149⟩,(R u109 Z2116 109),Z3642,Z5420⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5736,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u75 Z1400 75),(R u113 Z2513 113),(R (R Z4500 u56 56) u120 120)⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z6842,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,Z1606,(R Z2781 u120 120),Z4857⟩,⟨⟨Z997,Z7543,Z997,Z997⟩,(R Z1865 u108 108),Z3335,(R Z5079 u84 84)⟩,⟨⟨(R Z1196 u95 95),Z7835,(R Z1196 u95 95),(R Z1196 u95 95)⟩,(R u44 Z2191 44),Z3793,(R (R Z5490 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5579,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R (R Z1253 u84 84) u120 120),(R u45 Z2301 45),Z3881⟩,⟨⟨(R u71 Z383 71),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u71 Z383 71),(R u71 Z383 71)⟩,(R u60 Z1432 60),(R u113 Z2553 113),Z4738⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z6979,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,Z1735,Z2992,(R (R Z4917 u56 56) u120 120)⟩,⟨⟨Z1091,(R Z7622 u64 64),Z1091,Z1091⟩,Z1963,Z3506,(R (R Z5179 u56 56) u120 120)⟩⟩,⟨⟨⟨Z162,Z5632,Z162,Z162⟩,Z1341,(R u109 Z2358 109),Z4114⟩,⟨⟨Z475,Z6793,Z475,Z475⟩,(R u93 Z1485 93),(R u113 Z2604 113),Z4758⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7243,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u44 Z1820 44),(R u60 (R u44 Z3062 44) 60),Z4979⟩,⟨⟨Z1133,(R Z7686 u64 64),Z1133,Z1133⟩,Z2030,Z3594,(R (R Z5365 u84 84) u103 103)⟩⟩,⟨⟨⟨Z261,(R (R Z5694 u56 56) u120 120),Z261,Z261⟩,Z1360,(R u49 Z2490 49),(R Z4306 u84 84)⟩,⟨⟨(R Z510 u66 66),Z6823,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u93 Z1528 93),(R (R (R Z2680 u84 84) u120 120) u124 124),Z4815⟩,⟨⟨Z962,Z7509,Z962,Z962⟩,(R u44 Z1836 44),(R u127 (R (R Z3259 u95 95) u125 125) 127),(R (R Z5017 u56 56) u120 120)⟩,⟨⟨Z1170,Z7730,Z1170,Z1170⟩,(R u44 Z2150 44),Z3651,Z5433⟩⟩,⟨⟨⟨(R u79 (R u71 Z328 71) 79),Z5745,(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,Z1413,(R u113 Z2517 113),(R (R Z4538 u56 56) u120 120)⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z6857,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,Z1645,(R Z2786 u120 120),(R (R (R Z4879 u56 56) u103 103) u120 120)⟩,⟨⟨Z1001,Z7554,Z1001,Z1001⟩,(R Z1869 u108 108),Z3351,Z5116⟩,⟨⟨Z1204,Z7846,Z1204,Z1204⟩,(R u75 Z2235 75),Z3823,Z5515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5601,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1286 93),(R u109 Z2322 109),Z3998⟩,⟨⟨Z392,(R (R Z5848 u56 56) u120 120),Z392,Z392⟩,Z1445,(R u113 Z2558 113),Z4742⟩,⟨⟨(R u16 Z788 16),Z7011,(R u16 Z788 16),(R u16 Z788 16)⟩,(R Z1761 u66 66),(R Z2996 u124 124),(R Z4941 u84 84)⟩,⟨⟨Z1107,Z7635,Z1107,Z1107⟩,Z1968,Z3536,(R Z5316 u84 84)⟩⟩,⟨⟨⟨Z166,(R (R Z5639 u56 56) u120 120),Z166,Z166⟩,Z1345,(R u109 Z2362 109),Z4152⟩,⟨⟨Z486,Z6800,Z486,Z486⟩,Z1500,(R u113 Z2614 113),(R Z4785 u84 84)⟩,⟨⟨Z883,Z7285,Z883,Z883⟩,Z1824,(R u60 (R u44 Z3072 44) 60),(R (R Z4987 u56 56) u120 120)⟩,⟨⟨Z1137,Z7694,Z1137,Z1137⟩,Z2067,Z3615,(R (R (R Z5369 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z275,(R (R Z5713 u56 56) u120 120),Z275,Z275⟩,(R Z1383 u11 11),(R u49 Z2505 49),(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R u75 Z542 75),Z6830,(R u75 Z542 75),(R u75 Z542 75)⟩,(R u93 Z1532 93),(R u113 Z2714 113),Z4833⟩,⟨⟨(R Z988 u67 67),Z7516,(R Z988 u67 67),(R Z988 u67 67)⟩,Z1848,(R u127 Z3293 127),Z5036⟩,⟨⟨(R u71 Z1177 71),Z7742,(R u71 Z1177 71),(R u71 Z1177 71)⟩,Z2180,Z3691,(R (R Z5450 u56 56) u120 120)⟩⟩,⟨⟨⟨Z353,(R (R Z5770 u56 56) u120 120),Z353,Z353⟩,Z1418,Z2522,(R (R Z4608 u56 56) u120 120)⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z6873 u64 64),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,(R (R Z1655 u80 80) u95 95),Z2893,(R (R Z4894 u56 56) u120 120)⟩,⟨⟨Z1005,(R Z7560 u64 64),Z1005,Z1005⟩,(R u109 Z1917 109),Z3395,Z5138⟩,⟨Z1212,(R u44 Z2246 44),Z3856,Z5527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5606,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1322,(R u45 Z2332 45),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨Z406,Z6405,Z406,Z406⟩,(R Z1462 u124 124),(R u49 Z2579 49),Z4746⟩,⟨⟨(R u16 Z792 16),Z7202,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1770,(R u60 Z3009 60),Z4955⟩,⟨⟨Z1116,(R Z7642 u64 64),Z1116,Z1116⟩,Z1975,Z3569,(R Z5329 u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5656,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1350,(R u45 Z2393 45),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨Z495,Z6806,Z495,Z495⟩,(R u29 Z1504 29),Z2628,(R (R (R Z4795 u56 56) u84 84) u120 120)⟩,⟨⟨Z907,Z7493,Z907,Z907⟩,Z1828,(R Z3180 u64 64),Z5002⟩,⟨⟨Z1145,Z7710,Z1145,Z1145⟩,(R (R Z2080 u103 103) u120 120),Z3633,(R (R (R Z5404 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z282,(R Z5726 u103 103),Z282,Z282⟩,(R u75 Z1389 75),(R u113 Z2509 113),Z4444⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z6836,(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,(R u93 Z1536 93),Z2734,Z4849⟩,⟨⟨Z993,Z7531,Z993,Z993⟩,Z1856,(R (R Z3316 u120 120) u124 124),Z5045⟩,⟨⟨(R u71 Z1184 71),Z7782,(R u71 Z1184 71),(R u71 Z1184 71)⟩,(R Z2185 u108 108),Z3756,(R (R Z5469 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u16 Z367 16),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u16 Z367 16),(R u16 Z367 16)⟩,(R u60 Z1423 60),(R u49 Z2527 49),(R (R Z4694 u56 56) u120 120)⟩,⟨⟨(R u75 Z599 75),Z6948,(R u75 Z599 75),(R u75 Z599 75)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2933 113),Z4906⟩,⟨⟨Z1009,Z7575,Z1009,Z1009⟩,Z1943,Z3456,(R (R Z5153 u56 56) u120 120)⟩,⟨Z1229,(R u60 (R u44 Z2252 44) 60),Z3868,Z5554⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z5572,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1250 u84 84) u120 120),(R u60 (R u44 Z2261 44) 60),Z3877⟩,⟨⟨(R Z376 u7 7),(R (R Z5812 u56 56) u120 120),(R Z376 u7 7),(R Z376 u7 7)⟩,(R u60 Z1429 60),(R u113 Z2550 113),(R Z4735 u84 84)⟩,⟨⟨(R u16 Z682 16),Z6971,(R u16 Z682 16),(R u16 Z682 16)⟩,Z1712,(R u60 Z2962 60),Z4911⟩,⟨⟨(R u93 Z1077 93),Z7586,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1954,Z3498,Z5173⟩⟩,⟨⟨⟨Z141,Z5620,Z141,Z141⟩,Z1335,(R u45 Z2339 45),Z4070⟩,⟨⟨Z459,Z6752,Z459,Z459⟩,(R u29 Z1474 29),(R u49 Z2591 49),Z4754⟩,⟨⟨(R u16 Z797 16),Z7224,(R u16 Z797 16),(R u16 Z797 16)⟩,(R Z1815 u67 67),(R Z3049 u124 124),Z4973⟩,⟨⟨Z1127,(R Z7677 u64 64),Z1127,Z1127⟩,Z1989,Z3589,(R Z5352 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1357,(R (R (R Z2484 u80 80) u108 108) u111 111),(R Z4294 u84 84)⟩,⟨⟨(R Z506 u66 66),Z6815,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u29 Z1509 29),(R (R Z2677 u84 84) u120 120),Z4806⟩,⟨⟨Z941,Z7501,Z941,Z941⟩,(R u44 Z1833 44),(R Z3207 u125 125),Z5007⟩,⟨⟨Z1155,Z7724,Z1155,Z1155⟩,Z2133,Z3644,Z5426⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5738,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u75 Z1402 75),(R u113 Z2514 113),Z4516⟩,⟨⟨Z565,Z6848,Z565,Z565⟩,(R u16 Z1623 16),(R Z2782 u120 120),Z4861⟩,⟨⟨Z998,Z7544,Z998,Z998⟩,(R Z1866 u108 108),Z3337,(R Z5083 u84 84)⟩,⟨⟨Z1201,Z7840,Z1201,Z1201⟩,(R u44 Z2197 44),Z3794,Z5494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5582 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1254,(R u45 Z2312 45),(R Z3986 u84 84)⟩,⟨⟨(R u71 Z385 71),Z5838,(R u71 Z385 71),(R u71 Z385 71)⟩,(R u60 Z1433 60),(R u113 Z2554 113),Z4739⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z6984,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z1736,(R Z2993 u124 124),Z4919⟩,⟨⟨Z1095,Z7625,Z1095,Z1095⟩,Z1964,Z3527,(R (R Z5183 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,Z5633,Z163,Z163⟩,Z1342,(R u109 Z2359 109),(R Z4126 u84 84)⟩,⟨⟨Z478,Z6794,Z478,Z478⟩,(R u93 Z1486 93),(R u113 Z2605 113),Z4763⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7245,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1821,(R u60 (R u44 Z3066 44) 60),Z4980⟩,⟨⟨Z1134,Z7688,Z1134,Z1134⟩,Z2032,Z3595,(R Z5366 u84 84)⟩⟩,⟨⟨⟨Z262,(R (R Z5698 u56 56) u120 120),Z262,Z262⟩,Z1369,(R u49 Z2491 49),Z4318⟩,⟨⟨(R Z511 u66 66),Z6826,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u93 Z1529 93),(R u49 Z2682 49),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R (R Z983 u67 67) u84 84),(R Z7511 u64 64),(R (R Z983 u67 67) u84 84),(R (R Z983 u67 67) u84 84)⟩,(R u44 Z1838 44),(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),Z5022⟩,⟨⟨(R Z1171 u7 7),(R Z7731 u64 64),(R Z1171 u7 7),(R Z1171 u7 7)⟩,(R u44 Z2151 44),Z3675,Z5437⟩⟩,⟨⟨⟨(R u79 (R u71 Z334 71) 79),(R (R Z5748 u56 56) u120 120),(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,Z1414,(R u113 Z2518 113),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨(R u44 Z580 44),Z6858,(R u44 Z580 44),(R u44 Z580 44)⟩,Z1647,Z2787,Z4884⟩,⟨⟨Z1002,(R Z7556 u64 64),Z1002,Z1002⟩,(R Z1870 u108 108),Z3352,(R (R Z5123 u56 56) u120 120)⟩,⟨⟨Z1206,(R Z7847 u64 64),Z1206,Z1206⟩,(R (R Z2236 u108 108) u111 111),Z3825,Z5516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5602,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1304,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z4006⟩,⟨⟨Z395,(R (R Z5853 u56 56) u120 120),Z395,Z395⟩,Z1451,Z2575,(R Z4743 u103 103)⟩,⟨⟨(R u16 Z789 16),Z7013,(R u16 Z789 16),(R u16 Z789 16)⟩,(R Z1762 u66 66),Z2997,(R Z4943 u84 84)⟩,⟨⟨Z1108,Z7637,Z1108,Z1108⟩,Z1969,Z3540,(R Z5317 u84 84)⟩⟩,⟨⟨⟨Z167,(R (R Z5643 u56 56) u120 120),Z167,Z167⟩,Z1347,(R u109 Z2363 109),Z4170⟩,⟨⟨Z489,Z6801,Z489,Z489⟩,(R u29 Z1501 29),(R u113 Z2615 113),(R Z4788 u84 84)⟩,⟨⟨Z894,(R Z7291 u64 64),Z894,Z894⟩,Z1825,(R (R u60 Z3074 60) u64 64),Z4991⟩,⟨⟨Z1142,Z7697,Z1142,Z1142⟩,Z2071,Z3616,(R Z5376 u84 84)⟩⟩,⟨⟨⟨Z276,Z5719,Z276,Z276⟩,(R Z1384 u11 11),(R u113 Z2506 113),Z4362⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z6831,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,(R u93 Z1533 93),(R u113 Z2719 113),(R (R Z4834 u56 56) u120 120)⟩,⟨⟨Z990,Z7517,Z990,Z990⟩,Z1850,(R u127 Z3294 127),(R (R Z5038 u56 56) u120 120)⟩,⟨⟨Z1178,Z7761,Z1178,Z1178⟩,Z2182,Z3733,Z5458⟩⟩,⟨⟨⟨(R u16 Z364 16),Z5772,(R u16 Z364 16),(R u16 Z364 16)⟩,(R u60 Z1420 60),(R u49 Z2524 49),(R (R (R Z4636 u56 56) u103 103) u120 120)⟩,⟨⟨(R u44 Z585 44),Z6875,(R u44 Z585 44),(R u44 Z585 44)⟩,(R (R Z1656 u80 80) u95 95),(R u49 Z2895 49),Z4896⟩,⟨⟨Z1006,(R Z7565 u64 64),Z1006,Z1006⟩,(R Z1920 u103 103),Z3413,Z5142⟩,⟨Z1213,(R u60 (R u44 Z2248 44) 60),Z3860,Z5536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5610,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1323,(R u45 Z2334 45),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z6681,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R (R Z1463 u84 84) u124 124),(R u49 Z2587 49),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨(R u16 Z793 16),Z7203,(R u16 Z793 16),(R u16 Z793 16)⟩,Z1788,(R Z3025 u63 63),Z4956⟩,⟨⟨Z1119,Z7643,Z1119,Z1119⟩,Z1976,Z3572,(R Z5335 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z5658,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,Z1351,Z2435,Z4182⟩,⟨⟨Z497,Z6807,Z497,Z497⟩,(R u29 Z1505 29),(R u60 Z2648 60),Z4799⟩,⟨⟨(R (R Z930 u66 66) u84 84),Z7495,(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,(R u44 Z1829 44),(R Z3181 u64 64),Z5003⟩,⟨⟨Z1146,Z7718,Z1146,Z1146⟩,(R (R Z2081 u103 103) u120 120),Z3637,(R (R (R Z5408 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5728 u56 56) u103 103) u120 120),Z287,Z287⟩,(R u75 Z1394 75),(R u113 Z2510 113),(R (R Z4454 u56 56) u120 120)⟩,⟨⟨(R u79 (R u75 Z551 75) 79),(R Z6838 u64 64),(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,(R u29 Z1554 29),Z2754,Z4852⟩,⟨⟨Z994,Z7540,Z994,Z994⟩,Z1857,Z3328,(R (R Z5047 u56 56) u120 120)⟩,⟨⟨(R u71 Z1186 71),Z7789,(R u71 Z1186 71),(R u71 Z1186 71)⟩,(R Z2186 u108 108),Z3763,Z5471⟩⟩,⟨⟨⟨(R u16 Z368 16),(R (R Z5798 u56 56) u120 120),(R u16 Z368 16),(R u16 Z368 16)⟩,Z1425,(R u49 Z2528 49),(R (R Z4696 u56 56) u120 120)⟩,⟨⟨Z605,Z6951,Z605,Z605⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2934 113),Z4907⟩,⟨⟨Z1042,(R Z7577 u64 64),Z1042,Z1042⟩,Z1945,Z3488,Z5155⟩,⟨Z1230,(R u60 (R u44 Z2254 44) 60),Z3873,(R (R Z5555 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5573 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1251 u120 120),(R u60 (R u44 Z2262 44) 60),Z3878⟩,⟨⟨(R u71 Z380 71),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u71 Z380 71),(R u71 Z380 71)⟩,Z1430,(R u113 Z2551 113),Z4736⟩,⟨⟨Z696,Z6976,Z696,Z696⟩,Z1723,Z2965,Z4914⟩,⟨⟨(R u93 Z1083 93),(R Z7587 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1957,Z3500,(R (R Z5174 u56 56) u120 120)⟩⟩,⟨⟨⟨Z147,(R (R Z5621 u56 56) u120 120),Z147,Z147⟩,Z1336,(R u109 Z2356 109),(R (R Z4106 u56 56) u120 120)⟩,⟨⟨Z471,Z6753,Z471,Z471⟩,(R u29 Z1477 29),(R u113 Z2602 113),Z4755⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7227,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R Z1817 u67 67) u103 103),(R u60 (R u44 Z3055 44) 60),Z4974⟩,⟨⟨Z1131,Z7679,Z1131,Z1131⟩,Z1994,Z3591,(R Z5358 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5689 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1358,(R (R Z2485 u80 80) u111 111),(R (R (R Z4298 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z507 u66 66),(R Z6817 u64 64),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u29 Z1510 29),(R (R Z2678 u84 84) u124 124),(R (R Z4809 u56 56) u120 120)⟩,⟨⟨Z959,Z7504,Z959,Z959⟩,Z1834,(R Z3208 u125 125),(R (R Z5008 u56 56) u120 120)⟩,⟨⟨Z1161,Z7725,Z1161,Z1161⟩,Z2136,Z3645,(R (R Z5427 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z5739 u56 56) u120 120),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u75 Z1406 75),(R u113 Z2515 113),Z4534⟩,⟨⟨(R u16 Z576 16),Z6850,(R u16 Z576 16),(R u16 Z576 16)⟩,(R Z1628 u64 64),(R Z2783 u120 120),(R (R Z4864 u56 56) u120 120)⟩,⟨⟨Z999,(R Z7545 u64 64),Z999,Z999⟩,Z1867,Z3339,Z5096⟩,⟨⟨Z1202,(R Z7841 u64 64),Z1202,Z1202⟩,Z2229,Z3799,(R (R Z5495 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5587,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u29 Z1255 29),(R u109 Z2314 109),(R Z3988 u84 84)⟩,⟨⟨(R u71 Z386 71),(R (R Z5843 u56 56) u120 120),(R u71 Z386 71),(R u71 Z386 71)⟩,Z1440,(R u113 Z2556 113),Z4740⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z6987,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,Z1749,(R Z2994 u124 124),(R Z4939 u84 84)⟩,⟨⟨Z1102,Z7633,Z1102,Z1102⟩,Z1965,Z3531,(R (R Z5188 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,(R (R Z5634 u56 56) u120 120),Z164,Z164⟩,Z1343,(R u109 Z2360 109),Z4130⟩,⟨⟨Z480,Z6795,Z480,Z480⟩,(R u93 Z1493 93),(R u113 Z2612 113),(R (R Z4764 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7280,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1822,(R u60 Z3067 60),Z4981⟩,⟨⟨Z1135,Z7689,Z1135,Z1135⟩,Z2034,Z3613,(R Z5367 u84 84)⟩⟩,⟨⟨⟨Z263,Z5700,Z263,Z263⟩,(R Z1381 u11 11),(R u49 Z2492 49),Z4330⟩,⟨⟨(R u79 (R u75 Z539 75) 79),(R Z6828 u64 64),(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,(R u93 Z1530 93),(R u113 Z2708 113),Z4824⟩,⟨⟨(R (R Z985 u67 67) u84 84),Z7513,(R (R Z985 u67 67) u84 84),(R (R Z985 u67 67) u84 84)⟩,Z1845,(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R (R Z5025 u56 56) u120 120)⟩,⟨⟨(R Z1172 u7 7),Z7733,(R Z1172 u7 7),(R Z1172 u7 7)⟩,Z2156,Z3677,Z5438⟩⟩,⟨⟨⟨(R u79 (R u71 Z340 71) 79),(R (R Z5757 u56 56) u120 120),(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,Z1416,(R u113 Z2519 113),(R (R Z4576 u56 56) u120 120)⟩,⟨⟨(R u16 Z582 16),Z6860,(R u16 Z582 16),(R u16 Z582 16)⟩,Z1650,(R (R Z2809 u56 56) u63 63),(R (R Z4885 u56 56) u120 120)⟩,⟨⟨Z1003,Z7558,Z1003,Z1003⟩,(R u45 Z1873 45),Z3357,Z5133⟩,⟨⟨Z1207,(R Z7848 u64 64),Z1207,Z1207⟩,(R u44 Z2243 44),Z3830,(R (R Z5517 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5603,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1307,Z2329,Z4012⟩,⟨⟨Z398,(R (R Z5858 u56 56) u120 120),Z398,Z398⟩,(R Z1460 u84 84),(R u49 Z2576 49),Z4744⟩,⟨⟨(R u16 Z790 16),Z7028,(R u16 Z790 16),(R u16 Z790 16)⟩,(R Z1763 u66 66),(R Z2998 u124 124),(R Z4947 u84 84)⟩,⟨⟨Z1111,Z7638,Z1111,Z1111⟩,Z1973,Z3564,(R Z5318 u84 84)⟩⟩,⟨⟨⟨Z185,Z5645,Z185,Z185⟩,Z1348,(R u109 Z2364 109),Z4172⟩,⟨⟨Z491,Z6803,Z491,Z491⟩,(R u29 Z1502 29),(R u113 Z2616 113),(R Z4790 u84 84)⟩,⟨⟨Z904,Z7489,Z904,Z904⟩,(R u44 Z1826 44),(R u45 (R u29 Z3115 29) 45),Z4997⟩,⟨⟨Z1143,Z7699,Z1143,Z1143⟩,Z2074,Z3619,(R (R (R Z5378 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z277,(R (R Z5721 u56 56) u120 120),Z277,Z277⟩,(R Z1385 u11 11),(R u113 Z2507 113),Z4422⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z6833,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,(R u93 Z1534 93),(R u113 Z2720 113),(R (R Z4845 u56 56) u120 120)⟩,⟨⟨Z991,(R Z7521 u64 64),Z991,Z991⟩,Z1851,(R u127 Z3300 127),Z5042⟩,⟨⟨(R u71 Z1180 71),(R Z7762 u64 64),(R u71 Z1180 71),(R u71 Z1180 71)⟩,(R Z2183 u108 108),Z3738,Z5459⟩⟩,⟨⟨⟨Z365,(R (R Z5779 u56 56) u120 120),Z365,Z365⟩,Z1421,(R u49 Z2525 49),(R (R Z4658 u56 56) u120 120)⟩,⟨⟨(R u75 Z593 75),Z6876,(R u75 Z593 75),(R u75 Z593 75)⟩,(R (R Z1657 u80 80) u95 95),(R u113 Z2921 113),(R (R Z4899 u56 56) u120 120)⟩,⟨⟨Z1007,Z7567,Z1007,Z1007⟩,Z1924,Z3417,Z5143⟩,⟨Z1215,(R u44 Z2249 44),Z3861,(R (R Z5538 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z5613 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1329,(R u45 Z2335 45),Z4042⟩,⟨⟨(R u65 Z440 65),Z6683,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1464 u84 84) u124 124),(R u49 Z2588 49),Z4749⟩,⟨⟨(R u16 Z794 16),Z7207,(R u16 Z794 16),(R u16 Z794 16)⟩,Z1789,(R u127 Z3037 127),(R (R Z4962 u56 56) u120 120)⟩,⟨⟨Z1122,Z7646,Z1122,Z1122⟩,Z1978,Z3574,(R (R (R Z5336 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),(R (R Z5659 u56 56) u120 120),(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,Z1353,(R u44 (R u16 Z2453 16) 44),(R Z4254 u84 84)⟩,⟨⟨Z498,Z6810,Z498,Z498⟩,(R u29 Z1506 29),(R Z2651 u56 56),Z4800⟩,⟨⟨(R Z931 u84 84),Z7496,(R Z931 u84 84),(R Z931 u84 84)⟩,Z1830,(R Z3182 u64 64),(R Z5004 u103 103)⟩,⟨⟨Z1147,Z7720,Z1147,Z1147⟩,(R u45 Z2084 45),Z3639,(R Z5410 u84 84)⟩⟩,⟨⟨⟨Z288,Z5732,Z288,Z288⟩,Z1395,(R u113 Z2511 113),(R (R Z4456 u56 56) u120 120)⟩,⟨⟨(R u75 Z554 75),Z6839,(R u75 Z554 75),(R u75 Z554 75)⟩,(R u29 Z1555 29),Z2770,Z4854⟩,⟨⟨Z995,Z7541,Z995,Z995⟩,Z1860,Z3331,(R (R Z5052 u56 56) u120 120)⟩,⟨⟨(R u71 Z1190 71),Z7806,(R u71 Z1190 71),(R u71 Z1190 71)⟩,(R Z2188 u108 108),Z3765,Z5475⟩⟩,⟨⟨⟨(R u16 Z370 16),Z5802,(R u16 Z370 16),(R u16 Z370 16)⟩,(R u60 Z1426 60),(R u49 Z2530 49),(R (R Z4714 u56 56) u120 120)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6953,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u113 (R u65 Z1701 65) 113),Z2946,Z4908⟩,⟨⟨(R u29 Z1044 29),Z7580,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1947,Z3489,Z5159⟩,⟨Z1235,(R u44 Z2255 44),Z3874,(R Z5561 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16515 ok16515)
