import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s26597 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 120958896808084) (lf 6641602572536254922782) (lf 120958896808084) (lf 120958896808084)) (node (lf 12685058205) (lf 1769560) (lf 12685058205) (lf 12685058205)) (lf 7852597349)) (node (node (lf 79791760533807327459983364) (lf 13087506460) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241189) (lf 7084369473998944649260) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 129756868477016) (lf 57729259986953) (lf 57729259986953)) (lf 62129722662989)) (node (node (lf 25840603766799) (lf 13691543628) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 123158187999296) (lf 131403384938639) (lf 131403384938639)) (lf 1843345) (lf 16577880279)) (node (node (lf 47832447000599) (lf 8264925054926368129048) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 9003074032256896827400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510288969) (lf 3490079))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 8855247890182446678046) (lf 417827) (lf 417827)) (node (lf 1564855) (lf 129755526299716) (lf 1564855) (lf 1564855)) (lf 9003074085041038983332)) (node (node (lf 7379382255801213173892) (lf 774711505823563816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 98967723868206) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564270277) (lf 9002902928456405270596) (lf 14564270277) (lf 14564270277)) (lf 62129856897071)) (node (node (lf 11745222791) (lf 5829873768000938803216) (lf 11745222791) (lf 11745222791)) (node (lf 16308920467) (lf 78074452492296) (lf 16308920467) (lf 16308920467)) (lf 14564352149) (lf 1693418338862825528)) (node (node (lf 100615985488019) (lf 112160387203096) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638497305) (lf 1163278) (lf 31339638497305) (lf 31339638497305)) (lf 778315) (lf 3522861))) (node (node (node (lf 13221601413) (lf 878287698908119056) (lf 13221601413) (lf 13221601413)) (node (lf 99517145063557) (lf 117658348077086) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 101166076067876) (lf 614467) (lf 614467)) (lf 16577781927)) (node (node (lf 42333143965709) (lf 918829992434565166) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772000427) (lf 7379517383576880857140) (lf 15772000427) (lf 15772000427)) (lf 1663115) (lf 16040911023)) (node (node (lf 14161191059) (lf 95667175669776) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 8560027915313891016712) (lf 134702591025301) (lf 134702591025301)) (lf 1761367) (lf 3293443)) (node (node (lf 48929945346069) (lf 6641602571436743295004) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288604825) (lf 101165002326036) (lf 106115288604825) (lf 106115288604825)) (lf 6510338135) (lf 3440961))) (node (node (node (lf 10134560903) (lf 900803493190197272) (lf 10134560903) (lf 10134560903)) (node (lf 100617059377319) (lf 100066832859176) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 118759604551736) (lf 1630279) (lf 1630279)) (lf 1080992019110461608)) (node (node (lf 112710479126669) (lf 1008906383028650038) (lf 112710479126669) (lf 112710479126669)) (node (lf 846771849111306380) (lf 8265006136212335362102) (lf 846771849111306380) (lf 846771849111306380)) (lf 1958091) (lf 16443662515)) (node (node (lf 10537312403) (lf 6346391613663047041048) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 8560117987306438590472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 135804116164807) (lf 3522833)) (node (node (lf 119309428007049) (lf 105563585773596) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548459) (lf 8707691947592964833302) (lf 1548459) (lf 1548459)) (lf 1925349) (lf 3490125)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 1288063580368977934) (lf 7527046288075924013086) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592311) (lf 1998964) (lf 4362592311) (lf 4362592311)) (lf 7852564517)) (node (node (lf 92919001325703) (lf 819744752982736926) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833158153) (lf 109962706092076) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745161) (lf 129757942218856) (lf 57730333745161) (lf 57730333745161)) (lf 132507057873069)) (node (node (lf 87420906365067) (lf 14362001475) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664260750) (lf 117661166649416) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 15101173905) (lf 16577650871)) (node (node (lf 47830836371463) (lf 7379508360984463310872) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772813353) (lf 101164465455116) (lf 31339772813353) (lf 31339772813353)) (lf 14564384969) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3277173) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 100066161770526) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 135253218738246) (lf 1581121) (lf 1581121)) (lf 7449927751)) (node (node (lf 7379454317793767399556) (lf 810742494416699427) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 828755251310133384) (lf 8855256906177794457646) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15638143177) (lf 9003074065242245660740) (lf 15638143177) (lf 15638143177)) (lf 1648378493627318318)) (node (node (lf 9346855575561) (lf 8264843985735028801552) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 7305586267904576503816) (lf 31339638464533) (lf 31339638464533)) (lf 14832836805) (lf 2023663)) (node (node (lf 118208171532423) (lf 131951596797976) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543145) (lf 101164599672846) (lf 4362543145) (lf 4362543145)) (lf 1810635) (lf 3391797))) (node (node (node (lf 7231862348606289805445) (lf 10939924496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 6641611585233067819048) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 129753378816036) (lf 1663171) (lf 1663171)) (lf 7047274537)) (node (node (lf 42334217805837) (lf 1008901984982138926) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 7379562419573154644020) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 59928551661581) (lf 62129856946281)) (node (node (lf 1220629) (lf 98965710602256) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 7305658325498614562824) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 65426781003847) (lf 3514795)) (node (node (lf 48929945329673) (lf 7084333436405832597532) (lf 48929945329673) (lf 48929945329673)) (node (lf 833265998702641304) (lf 1228822) (lf 833265998702641304) (lf 833265998702641304)) (lf 1585320401457348696) (lf 3547567))) (node (node (node (lf 11208351879) (lf 10201096216) (lf 11208351879) (lf 11208351879)) (node (lf 127005875314855) (lf 8265042157312772997160) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736550504384708614) (lf 118760409858116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1080992018976014504)) (node (node (lf 112711552966797) (lf 963875884313002048) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 8265060179407863906358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1958031) (lf 1108019665060905138)) (node (node (lf 10537345173) (lf 6420223625954293252120) (lf 10537345173) (lf 10537345173)) (node (lf 135802102669479) (lf 8707745983091911983112) (lf 135802102669479) (lf 135802102669479)) (lf 1108004270019068102) (lf 3424537)) (node (node (lf 7969822186296669536392) (lf 112160655638556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104466222563498) (lf 1343524) (lf 104466222563498) (lf 104466222563498)) (lf 1925351) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777367054) (lf 7379481342685233922078) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228309023) (lf 118759604551736) (lf 4228309023) (lf 4228309023)) (lf 15638241477)) (node (node (lf 92919001325701) (lf 918841536971112478) (lf 92919001325701) (lf 92919001325701)) (node (lf 10920724715757726105608) (lf 117659287601196) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490512069) (lf 7969885253729721565240) (lf 13490512069) (lf 13490512069)) (lf 130307497500845)) (node (node (lf 96216999387271) (lf 15033172035) (lf 96216999387271) (lf 96216999387271)) (node (lf 3691421747) (lf 117661435084876) (lf 3691421747) (lf 3691421747)) (lf 1728595) (lf 7986815065)) (node (node (lf 100615582834835) (lf 7379517368183718068248) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558553) (lf 8707610877302113878028) (lf 35737953558553) (lf 35737953558553)) (lf 119311441666201) (lf 3260711))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 55528088969221) (lf 8265006123018195828766) (lf 55528088969221) (lf 55528088969221)) (node (lf 175926223028284) (lf 134154915053656) (lf 175926223028284) (lf 175926223028284)) (lf 6912794663)) (node (node (lf 11476787339) (lf 11543085091) (lf 11476787339) (lf 11476787339)) (node (lf 1044936279962468488) (lf 8265006131814288850990) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262138234951729288) (lf 9076770970644182138950) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175194343)) (node (node (lf 79724190736521) (lf 6641584550441164013584) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 101164197019656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16443482309) (lf 1974465)) (node (node (lf 7895918115861830975622) (lf 7379409283991684235292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974313) (lf 129751902421006) (lf 101717107974313) (lf 101717107974313)) (lf 6510321741) (lf 3424567))) (node (node (node (lf 4764803079) (lf 734173610880778264) (lf 4764803079) (lf 4764803079)) (node (lf 8412526037914533249156) (lf 95668786282536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758963909) (lf 107763280150566) (lf 13758963909) (lf 13758963909)) (lf 62129453998121)) (node (node (lf 112709673787531) (lf 864790095440904244) (lf 112709673787531) (lf 112709673787531)) (node (lf 11068532865973856059428) (lf 7527172400960118521908) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 12249124504285601103884) (lf 16175194345)) (node (node (lf 29139004497941) (lf 109960827043856) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 108860778528776) (lf 1499191) (lf 1499191)) (lf 103366625961301253300994070) (lf 3211529)) (node (node (lf 10330573028832560988168) (lf 8264952078723155656732) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499763) (lf 118757322850326) (lf 499763) (lf 499763)) (lf 193520556818520) (lf 3211591))) (node (node (node (lf 1122313) (lf 783715955829489692) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 8855446054063609479208) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430036103) (lf 135253084520516) (lf 14430036103) (lf 14430036103)) (lf 15906726091)) (node (node (lf 7527046286980976582794) (lf 12885450816) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61026049777679) (lf 123157516910646) (lf 61026049777679) (lf 61026049777679)) (lf 1679561) (lf 1675403390463279156)) (node (node (lf 99516339626117) (lf 7379454317788934766616) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 8707754990291166740488) (lf 135801968418967) (lf 135801968418967)) (lf 1108003719927611542) (lf 3440925)) (node (node (lf 1279055281468375052) (lf 6420223629252828135454) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362575901) (lf 134151425392676) (lf 4362575901) (lf 4362575901)) (lf 1990891) (lf 3539291)))) (node (node (node (node (lf 1335435) (lf 3342703) (lf 1335435) (lf 1335435)) (node (lf 12751986830) (lf 7084360459103108497438) (lf 12751986830) (lf 12751986830)) (node (lf 12953575583) (lf 134152767569976) (lf 12953575583) (lf 12953575583)) (lf 15906676901)) (node (node (lf 110511187435657) (lf 1080971123556745246) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716168335525) (lf 7084360467899201519662) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512009) (lf 9076770962947600744504) (lf 13490512009) (lf 13490512009)) (lf 1067481769849749676)) (node (node (lf 11745239183) (lf 16107724912) (lf 11745239183) (lf 11745239183)) (node (lf 12148170899) (lf 131955757547606) (lf 12148170899) (lf 12148170899)) (lf 1728659) (lf 7852597305)) (node (node (lf 118208171548823) (lf 105563317338136) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 7305739392490930634764) (lf 3825655833) (lf 3825655833)) (lf 778333) (lf 3375405))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 109961766567966) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559225) (lf 134156257230956) (lf 12953559225) (lf 12953559225)) (lf 15638257831)) (node (node (lf 24740957888523) (lf 810743601377476654) (lf 24740957888523) (lf 24740957888523)) (node (lf 3154468875) (lf 117659421818926) (lf 3154468875) (lf 3154468875)) (lf 1679563) (lf 16175194287)) (node (node (lf 79724123619464) (lf 6715389541134645952528) (lf 79724123619464) (lf 79724123619464)) (node (lf 103916265447573) (lf 127552476479496) (lf 103916265447573) (lf 103916265447573)) (lf 1098999269854691476) (lf 3187075)) (node (node (lf 7896026205551422750854) (lf 86871887822876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107875993) (lf 118757188632596) (lf 101717107875993) (lf 101717107875993)) (lf 15101304989) (lf 3391803))) (node (node (node (lf 2617434119) (lf 810737553325326360) (lf 2617434119) (lf 2617434119)) (node (lf 56628540203047) (lf 98967321215016) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369609413) (lf 129753513033766) (lf 15369609413) (lf 15369609413)) (lf 132506789388457)) (node (node (lf 86321394720901) (lf 13087703092) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119232770189) (lf 123157382692916) (lf 95119232770189) (lf 95119232770189)) (lf 15906611405) (lf 1974509)) (node (node (lf 86321931657363) (lf 123154966773776) (lf 86321931657363) (lf 86321931657363)) (node (lf 93694038668630720082395158) (lf 130851011411976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 119311441748167) (lf 3375377)) (node (node (lf 119307280507017) (lf 7527091322972686172188) (lf 119307280507017) (lf 119307280507017)) (node (lf 417835) (lf 7305658333195195957270) (lf 417835) (lf 417835)) (lf 1843417) (lf 3457353))) (node (node (node (lf 40133852274697) (lf 900809546141335580) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 6715425585324827770924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 130855172161606) (lf 57729259987013) (lf 57729259987013)) (lf 1071986469458493610)) (node (node (lf 17043571204107) (lf 13423108168) (lf 17043571204107) (lf 17043571204107)) (node (lf 11142328850567594819598) (lf 109964048269376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1843401) (lf 2023543)) (node (node (lf 6641530511650192507012) (lf 94568200896536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 8707836055084459556872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332287348761) (lf 3359007)) (node (node (lf 103914386137229) (lf 8264898036627138740254) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 127554489745446) (lf 12953559221) (lf 12953559221)) (lf 1990819) (lf 3440993))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 120958896808076) (lf 6715389548831227346974) (lf 120958896808076) (lf 120958896808076)) (node (lf 12684992669) (lf 1900648) (lf 12684992669) (lf 12684992669)) (lf 7047258181)) (node (node (lf 79791760605864921497911300) (lf 774708756708950046) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 100067101294636) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745221) (lf 130856380121176) (lf 57730333745221) (lf 57730333745221)) (lf 62129722466349)) (node (node (lf 25840603750411) (lf 13690830915) (lf 25840603750411) (lf 25840603750411)) (node (lf 855780147877691534) (lf 131954281152576) (lf 855780147877691534) (lf 855780147877691534)) (lf 1974417) (lf 16577880247)) (node (node (lf 30238650327059) (lf 95667712540696) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 81373255860236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510288921) (lf 3522847))) (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 98966650126366) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 118760544075846) (lf 12819226783) (lf 12819226783)) (lf 7449944167)) (node (node (lf 7379454313395251101828) (lf 11275624488) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 7084369475098456277038) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638012101) (lf 8560262135479863541828) (lf 15638012101) (lf 15638012101)) (lf 1648379043718709350)) (node (node (lf 11745353871) (lf 6346382602065745772560) (lf 11745353871) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 81372987424776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16443400389) (lf 1693418338862694456)) (node (node (lf 118208171532435) (lf 8265105198911463276568) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639465) (lf 101164599672846) (lf 3825639465) (lf 3825639465)) (lf 680011) (lf 3359023))) (node (node (node (lf 11074183301) (lf 963849490866397200) (lf 11074183301) (lf 11074183301)) (node (lf 125906229469349) (lf 123155906297886) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 108862657576996) (lf 680003) (lf 680003)) (lf 15503777959)) (node (node (lf 42334217707533) (lf 963865988708352046) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452171) (lf 7527091336166825705524) (lf 11745452171) (lf 11745452171)) (lf 15772246155) (lf 16040911023)) (node (node (lf 12013723795) (lf 6715425569931664982032) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 8707601867903835865096) (lf 134702322458773) (lf 134702322458773)) (lf 65426915254343) (lf 3326211)) (node (node (lf 48929945346057) (lf 7527046286976412385308) (lf 48929945346057) (lf 48929945346057)) (node (lf 7084382990303170461848) (lf 118757188632596) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 6510338079) (lf 3473729))) (node (node (node (lf 11208302727) (lf 918817891968114712) (lf 11208302727) (lf 11208302727)) (node (lf 96218610196615) (lf 105564391079976) (lf 96218610196615) (lf 96218610196615)) (node (lf 56630687899719) (lf 127555697705016) (lf 56630687899719) (lf 56630687899719)) (lf 8855486620552901755048)) (node (node (lf 95118293049477) (lf 12215148598) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674276) (lf 105565330604086) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1663119) (lf 16577880275)) (node (node (lf 12147925139) (lf 7379409281792660979736) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669491) (lf 7305793433487435923464) (lf 135802102669491) (lf 135802102669491)) (lf 118211661586583) (lf 3277077)) (node (node (lf 828746454143238280) (lf 7527172387765978988572) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 9076626829067826954262) (lf 1564851) (lf 1564851)) (lf 1990885) (lf 3539277)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 1288081172555022350) (lf 8264916051025648255006) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362592303) (lf 2015350) (lf 4362592303) (lf 4362592303)) (lf 6778560549)) (node (node (lf 110511187370119) (lf 864780749256523806) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999397) (lf 7896125292435443646508) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532535098123534404) (lf 135255500439656) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 130307900154029)) (node (node (lf 96216999387275) (lf 14362894422) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664227982) (lf 8855446071655795523656) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16174915729) (lf 1112522164304265398)) (node (node (lf 47832447049751) (lf 8264952076524132401176) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813337) (lf 118756651761676) (lf 31339772813337) (lf 31339772813337)) (lf 14564384921) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 7379562407478526738462) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 127557845188696) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449927719)) (node (node (lf 1006739467) (lf 810742501865848876) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962468516) (lf 100067235512366) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14564270217) (lf 8560262136579375169606) (lf 14564270217) (lf 14564270217)) (lf 16175194347)) (node (node (lf 149534722342924) (lf 85771570872336) (lf 149534722342924) (lf 149534722342924)) (node (lf 64325255864357) (lf 90169080578056) (lf 64325255864357) (lf 64325255864357)) (lf 16443482329) (lf 2023615)) (node (node (lf 118209782210711) (lf 6346391615862070296604) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543129) (lf 107761669537806) (lf 4362543129) (lf 4362543129)) (lf 1728715) (lf 3424565))) (node (node (node (lf 1006706695) (lf 9664225296) (lf 1006706695) (lf 1006706695)) (node (lf 6641602578041397330052) (lf 6715398561528040243240) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 8560118002699601379364) (lf 1728707) (lf 1728707)) (lf 7584161893)) (node (node (lf 81000834017446539126980612) (lf 11678277678) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 7527136372163099492404) (lf 1417261) (lf 1417261)) (lf 12249052438445024641036) (lf 202317723713644)) (node (node (lf 15944596496403) (lf 7084369458605781860368) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002839869819446395028) (lf 8560036922513145774088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 47834326425623) (lf 3547567)) (node (node (lf 48932092846101) (lf 95667980976156) (lf 48932092846101) (lf 48932092846101)) (node (lf 864792845495894168) (lf 101165136543766) (lf 864792845495894168) (lf 864792845495894168)) (lf 1585320401457348696) (lf 3178821))) (node (node (node (lf 11208417415) (lf 13087473688) (lf 11208417415) (lf 11208417415)) (node (lf 127004935774343) (lf 109962437656616) (lf 127004935774343) (lf 127004935774343)) (node (lf 14430052551) (lf 127556503011396) (lf 14430052551) (lf 14430052551)) (lf 7449976939)) (node (node (lf 6346382602072256233604) (lf 963875879145463872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763625100) (lf 112162400469046) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 16040681671) (lf 2007157)) (node (node (lf 99516071190661) (lf 6641584554839210524696) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 9002893888271801679880) (lf 135802102669463) (lf 135802102669463)) (lf 972895731106496662) (lf 3522841)) (node (node (lf 972878684850667656) (lf 117658213859356) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548349) (lf 101166076067876) (lf 1548349) (lf 1548349)) (lf 1990887) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 1335431) (lf 1335431)) (node (lf 104464276177038) (lf 8264925058224903012382) (lf 104464276177038) (lf 104464276177038)) (node (lf 4228243487) (lf 127555697705016) (lf 4228243487) (lf 4228243487)) (lf 15638241445)) (node (node (lf 110511187370117) (lf 963859941058854942) (lf 110511187370117) (lf 110511187370117)) (node (lf 10920940896786378440740) (lf 123156845821996) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128106595147973) (lf 9076689898154307928120) (lf 128106595147973) (lf 128106595147973)) (lf 1080994218402152652)) (node (node (lf 9731956871) (lf 15033983072) (lf 9731956871) (lf 9731956871)) (node (lf 3691405331) (lf 123158993305676) (lf 3691405331) (lf 3691405331)) (lf 7718232147) (lf 7986815033)) (node (node (lf 118207768879251) (lf 8264961083723387158552) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543159) (lf 107761535320076) (lf 4362543159) (lf 4362543159)) (lf 15101272217) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 8855301933377975222302) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223028280) (lf 135254426697816) (lf 175926223028280) (lf 175926223028280)) (lf 16040927463)) (node (node (lf 909820592747806859) (lf 11544059948) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1044936279962452104) (lf 105564793733166) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663051) (lf 9076843028238220197958) (lf 1663051) (lf 1663051)) (lf 132507192058031)) (node (node (lf 9731956877) (lf 7379454313390888255504) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 107761266884616) (lf 101716973740197) (lf 101716973740197)) (lf 14832672917) (lf 1843393)) (node (node (lf 7896026205551489900690) (lf 7526983236581629083676) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107974297) (lf 82473304375316) (lf 101717107974297) (lf 101717107974297)) (lf 6510321693) (lf 3506487))) (node (node (node (lf 1543626759) (lf 756694357796782104) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 6715425583125804515368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369576645) (lf 108862791794726) (lf 15369576645) (lf 15369576645)) (lf 7047028777)) (node (node (lf 95118293049483) (lf 12080021539) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068532857727317475340) (lf 109963242962996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 13758980237) (lf 16175194345)) (node (node (lf 29139004465157) (lf 8265060158517142978576) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508519) (lf 118756383326216) (lf 65424767508519) (lf 65424767508519)) (lf 103367511432038939215151126) (lf 3293449)) (node (node (lf 84122774184073) (lf 8855247889082935050268) (lf 84122774184073) (lf 84122774184073)) (node (lf 499755) (lf 127553416003606) (lf 499755) (lf 499755)) (lf 193520556802136) (lf 3227975))) (node (node (node (lf 40134925950983) (lf 810737553593761820) (lf 40134925950983) (lf 40134925950983)) (node (lf 8486322024707362447522) (lf 123156577386536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8486466154191170060422) (lf 118760544075846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726059)) (node (node (lf 7527046286980775231620) (lf 13087801408) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11142112669538808283150) (lf 131953610063926) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1843405) (lf 16443662517)) (node (node (lf 10537312389) (lf 8264898033328603856920) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 9002902895471056437256) (lf 105015642742935) (lf 105015642742935)) (lf 1777753) (lf 3473693)) (node (node (lf 1279072873654419468) (lf 6641584558137745408030) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4094074925) (lf 1359910) (lf 4094074925) (lf 4094074925)) (lf 1925315) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 7379508364282998194206) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 108864805060676) (lf 1581247) (lf 1581247)) (lf 16443547845)) (node (node (lf 110512261177481) (lf 10940039198) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335497) (lf 7379508373079091216430) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906183) (lf 7969885260326791331908) (lf 128107668906183) (lf 128107668906183)) (lf 1080994217999302828)) (node (node (lf 10671480971) (lf 6198790635077291409424) (lf 10671480971) (lf 10671480971)) (node (lf 16308936883) (lf 131956428636256) (lf 16308936883) (lf 16308936883)) (lf 16309215443) (lf 7852466233)) (node (node (lf 100615582834823) (lf 7896107267041817853976) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542185) (lf 8781478918390379118604) (lf 35737953542185) (lf 35737953542185)) (lf 761939) (lf 3391789))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 99517413531813) (lf 7896125284738862252062) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 91270471270436) (lf 106115624304824) (lf 106115624304824)) (lf 16040911047)) (node (node (lf 42333143932939) (lf 878301994572759086) (lf 42333143932939) (lf 42333143932939)) (node (lf 7181033515) (lf 123156980039726) (lf 7181033515) (lf 7181033515)) (lf 15772262603) (lf 1958123)) (node (node (lf 1543675923) (lf 7084324422609508073488) (lf 1543675923) (lf 1543675923)) (node (lf 134702859493557) (lf 129751499767816) (lf 134702859493557) (lf 134702859493557)) (lf 1098997070428668052) (lf 3195139)) (node (node (lf 1253401) (lf 6641584557038233780252) (lf 1253401) (lf 1253401)) (node (lf 106115288703145) (lf 129752305074196) (lf 106115288703145) (lf 106115288703145)) (lf 1810637) (lf 3350935))) (node (node (node (lf 4764917767) (lf 819744752580083736) (lf 4764917767) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 7084369471799921393704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931077) (lf 8560118003799113007142) (lf 13758931077) (lf 13758931077)) (lf 128108474212521)) (node (node (lf 95117487743109) (lf 864791194952532022) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125925) (lf 131953475846196) (lf 130303739125925) (lf 130303739125925)) (lf 130305886822541) (lf 1974505)) (node (node (lf 99516071190675) (lf 131951059927056) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 134149546344456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 135804250415315) (lf 3408145)) (node (node (lf 119309428007063) (lf 8264961085922410414108) (lf 119309428007063) (lf 119309428007063)) (node (lf 1414164371881738282) (lf 118757322850326) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 876647) (lf 3539273))) (node (node (node (lf 40134926016521) (lf 963859940924637212) (lf 40134926016521) (lf 40134926016521)) (node (lf 1384489) (lf 7084360466799689891884) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 134153707094086) (lf 40136939708425) (lf 40136939708425)) (lf 1941613)) (node (node (lf 25839664226315) (lf 13422362691) (lf 25839664226315) (lf 25839664226315)) (node (lf 96218744414351) (lf 112163071557696) (lf 96218744414351) (lf 96218744414351)) (lf 1974473) (lf 7986896951)) (node (node (lf 1237015) (lf 7084333434206809341976) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9002983960264349253640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 5973401673) (lf 3408159)) (node (node (lf 121506572181645) (lf 8855193846986918133790) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559213) (lf 1507384) (lf 12953559213) (lf 12953559213)) (lf 8929278100447367282850) (lf 3473761))))) (node (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 990895282651824268) (lf 7084324430306089467934) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 864795044384964764) (lf 1933420) (lf 864795044384964764) (lf 864795044384964764)) (lf 7047258149)) (node (node (lf 79791760605869319544422404) (lf 878297595452440606) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 7527136367765052981292) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166948361) (lf 134154915053656) (lf 48933166948361) (lf 48933166948361)) (lf 59930162339885)) (node (node (lf 25840603750407) (lf 13691805772) (lf 25840603750407) (lf 25840603750407)) (node (lf 1071961176664260774) (lf 112163608428616) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 15101173961) (lf 16577781975)) (node (node (lf 47830836371475) (lf 6715425574329711493144) (lf 47830836371475) (lf 47830836371475)) (node (lf 1515577) (lf 90169349013516) (lf 1515577) (lf 1515577)) (lf 5973286937) (lf 3178789))) (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 8264961087021922041886) (lf 1368227) (lf 1368227)) (node (lf 1564847) (lf 127556637229126) (lf 1564847) (lf 1564847)) (lf 7047274567)) (node (node (lf 7379454317793297612932) (lf 13087604776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 7379517380278345973806) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490495625) (lf 8707836088069808390212) (lf 13490495625) (lf 13490495625)) (lf 1648379043718709294)) (node (node (lf 6420178585566483398790) (lf 6641530507245635469328) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 82472499068936) (lf 1482805) (lf 1482805)) (lf 14161584277) (lf 1693418338057388088)) (node (node (lf 118209782145171) (lf 117657945423896) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639449) (lf 118756785979406) (lf 3825639449) (lf 3825639449)) (lf 1558297154291384394) (lf 3408175))) (node (node (node (lf 13221666949) (lf 963877532305375248) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 131951999451166) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 118758262374436) (lf 1614019) (lf 1614019)) (lf 1908841)) (node (node (lf 24740957888517) (lf 963865983540813870) (lf 24740957888517) (lf 24740957888517)) (node (lf 15772016811) (lf 8264961099116549947444) (lf 15772016811) (lf 15772016811)) (lf 1679437) (lf 1958063)) (node (node (lf 14161207443) (lf 7084360451406527102992) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 91268592222216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 48934106488855) (lf 3449251)) (node (node (lf 48932092846103) (lf 94568469331996) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845495992488) (lf 8707691946493453205524) (lf 864792845495992488) (lf 864792845495992488)) (lf 6376054815) (lf 3506497))) (node (node (node (lf 13355786375) (lf 10200834072) (lf 13355786375) (lf 13355786375)) (node (lf 127005338443943) (lf 7527172394363048755240) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736542807803314182) (lf 135252279214136) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1049465172316979368)) (node (node (lf 112710479093893) (lf 12214362166) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 109963377180726) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1958087) (lf 16577880243)) (node (node (lf 86321931657349) (lf 8264852997332330070040) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802505339063) (lf 7969876220142187741192) (lf 135802505339063) (lf 135802505339063)) (lf 135804116164759) (lf 3162391)) (node (node (lf 972861642219094152) (lf 109961632350236) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564843) (lf 8707836062781040951318) (lf 1564843) (lf 1564843)) (lf 1876163) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 1597573) (lf 1597573)) (node (lf 1288081174635470870) (lf 8855211861385427648542) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592287) (lf 107764488110136) (lf 4362592287) (lf 4362592287)) (lf 15906709733)) (node (node (lf 110512261111943) (lf 900809546275553310) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112224777) (lf 8265060173910305767468) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098123534344) (lf 130857722298476) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 132507057823917)) (node (node (lf 9731956875) (lf 15033172003) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 123158724870216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 15101141137) (lf 7986913385)) (node (node (lf 84023517546404981246148614) (lf 98966247473176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 129751768203276) (lf 3825655861) (lf 3825655861)) (lf 123709622509769) (lf 3211559))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 29140078370853) (lf 7527136360068471586846) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 129756868477016) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986798663)) (node (node (lf 9597722763) (lf 864785697394393132) (lf 9597722763) (lf 9597722763)) (node (lf 1044928033423917192) (lf 7379562416274619760686) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15638012041) (lf 8707836089169320017990) (lf 15638012041) (lf 15638012041)) (lf 132507192090799)) (node (node (lf 149534722342920) (lf 7084261372214724771856) (lf 149534722342920) (lf 149534722342920)) (node (lf 64325255864341) (lf 91268592222216) (lf 64325255864341) (lf 64325255864341)) (lf 14832836757) (lf 16510730430)) (node (node (lf 118209782145159) (lf 6641539521041959993372) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825541145) (lf 108861181181966) (lf 3825541145) (lf 3825541145)) (lf 14765670602) (lf 3359031))) (node (node (node (lf 1543577607) (lf 13087408144) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113757855906) (lf 7084333443002902364200) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 8707745998485074772004) (lf 1613893) (lf 1613893)) (lf 7584161865)) (node (node (lf 86321394720907) (lf 11677491246) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 8265006135112823734324) (lf 59926403915789) (lf 59926403915789)) (lf 12249124496039062568972) (lf 202317723713640)) (node (node (lf 29139004465171) (lf 100065222246416) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 101164197019656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 65426780905495) (lf 3383707)) (node (node (lf 48932092846089) (lf 6715425576528734748700) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845361676440) (lf 107762206408726) (lf 864792845361676440) (lf 864792845361676440)) (lf 1585320401457348696) (lf 3195205))) (node (node (node (lf 13355901063) (lf 734173611149213724) (lf 13355901063) (lf 13355901063)) (node (lf 100617059360903) (lf 112161460944936) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 129755526299716) (lf 118210990497927) (lf 118210990497927)) (lf 13355938164705535279146)) (node (node (lf 7526974222789667537028) (lf 12885426211) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 25841409253391) (lf 8265105215404137693238) (lf 25841409253391) (lf 25841409253391)) (lf 16040648847) (lf 7852679221)) (node (node (lf 10268876933) (lf 6715371531134182948888) (lf 10268876933) (lf 10268876933)) (node (lf 100617327796375) (lf 7969885227341442498568) (lf 100617327796375) (lf 100617327796375)) (lf 1108004270019068054) (lf 3375389)) (node (node (lf 972878684850651272) (lf 123155772080156) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575925) (lf 118758262374436) (lf 4362575925) (lf 4362575925)) (lf 1892547) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 10671538318) (lf 95668115193886) (lf 10671538318) (lf 10671538318)) (node (lf 12953575607) (lf 129754720993336) (lf 12953575607) (lf 12953575607)) (lf 16443613413)) (node (node (lf 110512261111941) (lf 963877533244899358) (lf 110512261111941) (lf 110512261111941)) (node (lf 10920940896786378440712) (lf 131952938975276) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 110514274869385) (lf 8560262128882793775160) (lf 110514274869385) (lf 110514274869385)) (lf 1080994218402152620)) (node (node (lf 96217938927759) (lf 16107462768) (lf 96217938927759) (lf 96217938927759)) (node (lf 7717969971) (lf 131955086458956) (lf 7717969971) (lf 7717969971)) (lf 1761491) (lf 7986683961)) (node (node (lf 87421443301511) (lf 100065759117336) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772715033) (lf 108861046964236) (lf 31339772715033) (lf 31339772715033)) (lf 14564270233) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 105563719991326) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 175926223011896) (lf 129757942218856) (lf 175926223011896) (lf 175926223011896)) (lf 16577798375)) (node (node (lf 1155085) (lf 11543273516) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 109962840309806) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 9003074066341757288518) (lf 7181279307) (lf 7181279307)) (lf 1974511)) (node (node (lf 9731956873) (lf 92368640737296) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740181) (lf 108860778528776) (lf 101716973740181) (lf 101716973740181)) (lf 1098999269854691524) (lf 16107962560)) (node (node (lf 7896026202252887867526) (lf 7895918118056491204636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719529) (lf 1212436) (lf 106115288719529) (lf 106115288719529)) (lf 6241755165) (lf 3522871))) (node (node (node (lf 2617368583) (lf 774708756306296856) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 7084360464600666636328) (lf 1368103) (lf 1368103)) (node (lf 13490495621) (lf 118758396592166) (lf 13490495621) (lf 13490495621)) (lf 108807456308923179341512744)) (node (node (lf 112710479093899) (lf 12080930868) (lf 112710479093899) (lf 112710479093899)) (node (lf 11068532865973856059404) (lf 112162266251316) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 15906480325) (lf 16175177961)) (node (node (lf 10182728842672787832836) (lf 112159850332176) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 30239992635415) (lf 127552476479496) (lf 30239992635415) (lf 30239992635415)) (lf 103367511405016791359471638) (lf 3178765)) (node (node (lf 101715094462613) (lf 98966515908636) (lf 101715094462613) (lf 101715094462613)) (node (lf 516147) (lf 129752439291926) (lf 516147) (lf 516147)) (lf 15101305049) (lf 3293511))) (node (node (node (lf 22541129293829) (lf 819744752848519196) (lf 22541129293829) (lf 22541129293829)) (node (lf 8486285992611741450374) (lf 131952670539816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 127556637229126) (lf 1646665) (lf 1646665)) (lf 16040943787)) (node (node (lf 7527046286980976582788) (lf 963880277192015939) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11142328850567594852390) (lf 7527172407557188288576) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1974477) (lf 16443547829)) (node (node (lf 12147990677) (lf 92369177608216) (lf 12147990677) (lf 12147990677)) (node (lf 135802505322663) (lf 9076689871766028861448) (lf 135802505322663) (lf 135802505322663)) (lf 53332287348809) (lf 3490077)) (node (node (lf 1279072875734867988) (lf 7084306415907579953182) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4094074909) (lf 101166210285606) (lf 4094074909) (lf 4094074909)) (lf 1925283) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 7527082316872943042590) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 118760409858116) (lf 12819292335) (lf 12819292335)) (lf 16443547813)) (node (node (lf 110512261243017) (lf 10603749406) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 7896017207143898185774) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125705) (lf 8560181070686570725444) (lf 119310502125705) (lf 119310502125705)) (lf 1957999)) (node (node (lf 11745222795) (lf 7379382255796850196496) (lf 11745222795) (lf 11745222795)) (node (lf 12282388627) (lf 76974940848136) (lf 12282388627) (lf 12282388627)) (lf 14430134419) (lf 7047159865)) (node (node (lf 118207768879239) (lf 109961363914776) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 8707836057283482812428) (lf 35737953542169) (lf 35737953542169)) (lf 761931) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 95119098552453) (lf 112160789856286) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 6789149506826970382372) (lf 565315) (lf 565315)) (lf 16040911015)) (node (node (lf 42332338626565) (lf 864786796906020910) (lf 42332338626565) (lf 42332338626565)) (node (lf 11745468587) (lf 131953073193006) (lf 11745468587) (lf 11745468587)) (lf 13758980235) (lf 16040943791)) (node (node (lf 10134659219) (lf 94567664025616) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 6125057697579801018376) (lf 101716973625493) (lf 101716973625493)) (lf 1098999269451923604) (lf 3219847)) (node (node (lf 13745439023113) (lf 7379454319987958022172) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 134150351650836) (lf 106115288703129) (lf 106115288703129)) (lf 1810589) (lf 3375425))) (node (node (node (lf 4765048839) (lf 819738699561877528) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 7379517376979811090472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369543813) (lf 107764488110136) (lf 15369543813) (lf 15369543813)) (lf 132506789159081)) (node (node (lf 112709673787525) (lf 878307492667850806) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304812884133) (lf 7379562420672666271798) (lf 130304812884133) (lf 130304812884133)) (lf 8707854107422429315212) (lf 13651122103080490516530)) (node (node (lf 10268876947) (lf 85772107743256) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 135249057988616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 135804250415303) (lf 3457297)) (node (node (lf 101715094446217) (lf 100066027552796) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564861) (lf 7305739397988488773654) (lf 1564861) (lf 1564861)) (lf 106994141370981130044981282) (lf 3391821))) (node (node (node (lf 40134926082057) (lf 10940022812) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 8264952087519248678956) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745223) (lf 135253218738246) (lf 57730333745223) (lf 57730333745223)) (lf 62129722712141)) (node (node (lf 17043571204103) (lf 13423370312) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403384971431) (lf 8265105220901695832128) (lf 131403384971431) (lf 131403384971431)) (lf 1646737) (lf 7986798647)) (node (node (lf 30238650343447) (lf 7379481339386699038744) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 9076770936559321677832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 48934106505241) (lf 3440927)) (node (node (lf 103364630315148) (lf 92369580261406) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953559197) (lf 1605700) (lf 12953559197) (lf 12953559197)) (lf 1876069) (lf 3490145))))) (node (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 7379472335485979164702) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1949806) (lf 1564735) (lf 1564735)) (lf 7315693605)) (node (node (lf 84122371432583) (lf 810737553727979550) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241161) (lf 105564659515436) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 135254426697816) (lf 57729259970569) (lf 57729259970569)) (lf 13429734148749317144620)) (node (node (lf 9961448974183116652550) (lf 14362632278) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1071952929991475342) (lf 8265105225299742343240) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 13758963857) (lf 16577781943)) (node (node (lf 30238650327047) (lf 7084360455804573614104) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953558581) (lf 1146892) (lf 35737953558581) (lf 35737953558581)) (lf 15101272279) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3178869) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 8855256897381701435422) (lf 1400995) (lf 1400995)) (node (lf 1564831) (lf 129755660517446) (lf 1564831) (lf 1564831)) (lf 7047274535)) (node (node (lf 7379454317793767399558) (lf 783720904101576748) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160329) (lf 8264961095818015064110) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 9002983993249698086980) (lf 128106595131529) (lf 128106595131529)) (lf 1648379043718676526)) (node (node (lf 1187857) (lf 6715317483540607893520) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 6124994647185017716744) (lf 64324987412517) (lf 64324987412517)) (lf 16443400341) (lf 1693417238545760312)) (node (node (lf 100615985488007) (lf 123155503644696) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953443865) (lf 134149948997646) (lf 35737953443865) (lf 35737953443865)) (lf 1810643) (lf 3506479))) (node (node (node (lf 13221798021) (lf 9663963152) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 94569274638376) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 127554355527716) (lf 1630403) (lf 1630403)) (lf 7584161895)) (node (node (lf 42333143932933) (lf 963877534318641198) (lf 42333143932933) (lf 42333143932933)) (node (lf 15771984011) (lf 100067638165556) (lf 15771984011) (lf 15771984011)) (lf 59928551710789) (lf 1974385)) (node (node (lf 945853788350218387) (lf 8855247882485865283600) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857885867424759972) (lf 6789149491433807593480) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 65426915254295) (lf 3482023)) (node (node (lf 31337759285257) (lf 6641611578635998052380) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992472) (lf 9003074038853966594068) (lf 864792845495992472) (lf 864792845495992472)) (lf 1843297) (lf 3522881))) (node (node (node (lf 10134610055) (lf 10939990040) (lf 10134610055) (lf 10134610055)) (node (lf 100616656707719) (lf 7896107275837910876200) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217821732469624815622) (lf 108864805060676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1080992019110232232)) (node (node (lf 112711552835717) (lf 13087719478) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674252) (lf 7896125297933001785398) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1630351) (lf 16309182643)) (node (node (lf 99516339658901) (lf 86871619387416) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 8560172030501967134728) (lf 101717107859607) (lf 101717107859607)) (lf 135804116066455) (lf 3375385)) (node (node (lf 972878684850667668) (lf 8265060165114212745244) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466539) (lf 91270471270436) (lf 1466539) (lf 1466539)) (lf 1876131) (lf 3408215)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 1288081174635470862) (lf 94568603549726) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4228309039) (lf 108863999754296) (lf 4228309039) (lf 4228309039)) (lf 16443580645)) (node (node (lf 84122371432581) (lf 918823944785068062) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999369) (lf 112161729380396) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101532535098123517960) (lf 134156257230956) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 132507057627309)) (node (node (lf 87420906365063) (lf 15033720928) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 131954818023496) (lf 1466419) (lf 1466419)) (lf 1080987069563076752) (lf 7986913369)) (node (node (lf 87421443301523) (lf 7084369463003828371480) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558569) (lf 134149814779916) (lf 35737953558569) (lf 35737953558569)) (lf 123709622509721) (lf 3227943))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 24741763391493) (lf 7896071241543333707806) (lf 24741763391493) (lf 24741763391493)) (node (lf 1441187619047702584) (lf 130856380121176) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986798631)) (node (node (lf 13624254603) (lf 963864889196724268) (lf 13624254603) (lf 13624254603)) (node (lf 8560118005452542083208) (lf 7527136368864564609070) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906121) (lf 9002983994349209714758) (lf 128107668906121) (lf 128107668906121)) (lf 16175194343)) (node (node (lf 149534722326536) (lf 86871082516496) (lf 149534722326536) (lf 149534722326536)) (node (lf 64324987297813) (lf 1114120) (lf 64324987297813) (lf 64324987297813)) (lf 16443449541) (lf 1974497)) (node (node (lf 6715326495144419672198) (lf 7084261378811794538524) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719541) (lf 118756785979406) (lf 106115288719541) (lf 106115288719541)) (lf 1810525) (lf 3408183))) (node (node (node (lf 2617319431) (lf 878287699444989976) (lf 2617319431) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 8264925063722461151272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 8707755005684329529380) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7584161833)) (node (node (lf 95117487743115) (lf 13087653934) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068316684945203691532) (lf 105565196386356) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 12249124504285601153036) (lf 202317723697256)) (node (node (lf 15944596496389) (lf 105562780467216) (lf 15944596496389) (lf 15944596496389)) (node (lf 9002857885867424645268) (lf 107761266884616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 103367511432038939215151174) (lf 3178761)) (node (node (lf 10330573028832560988180) (lf 7379508363183486566428) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516157) (lf 108861718052886) (lf 516157) (lf 516157)) (lf 193520556818524) (lf 3162439))) (node (node (node (lf 13356032135) (lf 756694358065217564) (lf 13356032135) (lf 13356032135)) (node (lf 127005875364007) (lf 117659019165736) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909063) (lf 134153572876356) (lf 15503909063) (lf 15503909063)) (lf 16040960235)) (node (node (lf 7527046280383705464964) (lf 12886237248) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049810471) (lf 117659958689846) (lf 61026049810471) (lf 61026049810471)) (lf 130855441318030) (lf 7852564533)) (node (node (lf 12147957909) (lf 7084306412609045069848) (lf 12147957909) (lf 12147957909)) (node (lf 135801968418983) (lf 8560181037701221892104) (lf 135801968418983) (lf 135801968418983)) (lf 1108004270018969750) (lf 3391773)) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 127554355527716) (lf 4362575917) (lf 4362575917)) (lf 1892515) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3309935) (lf 1204363) (lf 1204363)) (node (lf 12751986838) (lf 6715425577628246376478) (lf 12751986838) (lf 12751986838)) (node (lf 12953575599) (lf 130854232637496) (lf 12953575599) (lf 12953575599)) (lf 15906676933)) (node (node (lf 92919001391241) (lf 1008895937332641822) (lf 92919001391241) (lf 92919001391241)) (node (lf 10920940896786378424328) (lf 6715425586424339398702) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14564270279) (lf 8707836081472738623544) (lf 14564270279) (lf 14564270279)) (lf 1080994218401956012)) (node (node (lf 10671497359) (lf 16107044931) (lf 10671497359) (lf 10671497359)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (lf 1990867) (lf 7852597337)) (node (node (lf 100615985504407) (lf 8265006119719660945432) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655849) (lf 118756651761676) (lf 3825655849) (lf 3825655849)) (lf 1008925627905540248) (lf 3457321))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 7527172388865490616350) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575609) (lf 134155988795496) (lf 12953575609) (lf 12953575609)) (lf 15638257863)) (node (node (lf 42332338626571) (lf 13087637548) (lf 42332338626571) (lf 42332338626571)) (node (lf 3154485291) (lf 112161863598126) (lf 3154485291) (lf 3154485291)) (node (lf 5167996939) (lf 9076843038133824847960) (lf 5167996939) (lf 5167996939)) (lf 16175194287)) (node (node (lf 9731940489) (lf 6641602564839673528336) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447589) (lf 118756383326216) (lf 103916265447589) (lf 103916265447589)) (lf 990910679371776148) (lf 3162371)) (node (node (lf 7896026205551489900678) (lf 8855148809891132719132) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719513) (lf 101165002326036) (lf 106115288719513) (lf 106115288719513)) (lf 1843421) (lf 3359035))) (node (node (node (lf 4764852231) (lf 878297595049787416) (lf 4764852231) (lf 4764852231)) (node (lf 30239724216359) (lf 7527082322370501181480) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907571875973) (lf 127554489745446) (lf 125907571875973) (lf 125907571875973)) (lf 132506789404841)) (node (node (lf 112711552835723) (lf 12080144436) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068532865973856010252) (lf 117659824472116) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 13758931085) (lf 16175177961)) (node (node (lf 10182836929063844724740) (lf 117657408552976) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65424633159703) (lf 129751499767816) (lf 65424633159703) (lf 65424633159703)) (lf 103367511432038939215052822) (lf 3244303)) (node (node (lf 101715094462601) (lf 7084369465202851627036) (lf 101715094462601) (lf 101715094462601)) (node (lf 516139) (lf 135249997512726) (lf 516139) (lf 516139)) (lf 1843421) (lf 3342663))) (node (node (node (lf 22541666230281) (lf 864780749122306076) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486322021408760414342) (lf 95669054717996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166964805) (lf 129755660517446) (lf 48933166964805) (lf 48933166964805)) (lf 15772246187)) (node (node (lf 1171471) (lf 963880284506996808) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594852366) (lf 7896107289032050409536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1679505) (lf 134706416615604)) (node (node (lf 12147925125) (lf 8264916047727113371672) (lf 12147925125) (lf 12147925125)) (node (lf 135801968320663) (lf 8560262102494514708488) (lf 135801968320663) (lf 135801968320663)) (lf 6510288983) (lf 3522845)) (node (node (lf 1279072875734867980) (lf 7379454321087469649950) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4094009373) (lf 118758396592166) (lf 4094009373) (lf 4094009373)) (lf 1990851) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 8264952079822667284510) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 127556503011396) (lf 12819292319) (lf 12819292319)) (lf 15369543845)) (node (node (lf 6198790635083801870468) (lf 13087522846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 8855247898978539700270) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 8707755023276515573828) (lf 128106595147913) (lf 128106595147913)) (lf 62129856929839)) (node (node (lf 10671480967) (lf 83572547584016) (lf 10671480967) (lf 10671480967)) (node (lf 16308953267) (lf 76974940848136) (lf 16308953267) (lf 16308953267)) (lf 16443449555) (lf 1693418338862825560)) (node (node (lf 118209782161559) (lf 7896125281440327368728) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543157) (lf 90169483231246) (lf 4362543157) (lf 4362543157)) (lf 778323) (lf 3506477))) (node (node (node (lf 11074117765) (lf 684626312694005776) (lf 11074117765) (lf 11074117765)) (node (lf 125905692598437) (lf 8265105202209998159902) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 8560036937906308562980) (lf 581699) (lf 581699)) (lf 16577781959)) (node (node (lf 24740957921293) (lf 900815593925050414) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234443) (lf 7084369478396991160372) (lf 11611234443) (lf 11611234443)) (lf 1925323) (lf 1958119)) (node (node (lf 12013707411) (lf 7084333429808762830864) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 6789140484234552836104) (lf 134702591025317) (lf 134702591025317)) (lf 1098999269854576788) (lf 3260675)) (node (node (lf 31337759301653) (lf 92369446043676) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716973658265) (lf 8707601874500905631764) (lf 101716973658265) (lf 101716973658265)) (lf 14832738461) (lf 3408193))) (node (node (node (lf 9597689991) (lf 864774695835664408) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 8264961092519480180776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 108863999754296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1080992019110461640)) (node (node (lf 95118293082253) (lf 963870386754863158) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 7527136373262611120182) (lf 130303739076749) (lf 130303739076749)) (lf 1663175) (lf 16577896691)) (node (node (lf 99516339626131) (lf 6198817661073102192664) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104703966975552176150) (lf 7969822176946659196936) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 135804250415255) (lf 3490065)) (node (node (lf 119307280490633) (lf 8265006121918684200988) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548467) (lf 7969822184643240591382) (lf 1548467) (lf 1548467)) (lf 1892581) (lf 3457357))) (node (node (node (lf 79790579942186610048679940) (lf 10469531676) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 98967589650476) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 127557845188696) (lf 48933166964745) (lf 48933166964745)) (lf 59930564993069)) (node (node (lf 25839664226311) (lf 963882476215304259) (lf 25839664226311) (lf 25839664226311)) (node (lf 131403384971407) (lf 117660629778496) (lf 131403384971407) (lf 131403384971407)) (lf 1974497) (lf 7986667575)) (node (node (lf 47830836387863) (lf 7895990173451506008088) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 9076842994153359736840) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 5973401625) (lf 3473695)) (node (node (lf 120956816359564) (lf 6420241643651337650206) (lf 120956816359564) (lf 120956816359564)) (node (lf 12685058221) (lf 1622086) (lf 12685058221) (lf 12685058221)) (lf 7315726437) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p26597 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x352e11283771a9537c62d585709bc708946f1453399fa10aa292c5330a4937be10e82f104b5113e21e844e84bb087412e4d9f80d608941bb8d9e9bdb18942324deb823a00826f1c6411bc537a633885ac9bcf1b146b745218a4216b26f2c44700da159c2394dd38b7614e2693c21d0c560bc4335825d1a4e1aa2415c4b90b59204e41588129a4f1e543dd88188f6f20f43db83da892718dc24947d38abe08640d941df83be00dc050475788363342316c05d0c5a376a29fc2251a4d02960e980a48a7714ec2d3853e8c5b18b43ca410788ca041c3ab87d29ad3183c3e5c6350cc11d962538de4831b00c409d844f031a1f2c41b8764907316ac2b444db888a010426d47cf86720cd41f44353843a0d4a26dc4db08bd124e30884928937374c3e74375888e18d424d8d6886df0dbc1ba83e8900b20e440285dc84ef089413b4de58c2219921a9c62f06a5124e249865e9bc70da413b4ddf887a377a6f0c76f0ef5377e014844e9bbb0874317835704b9376e10e863104b918b63dd87d71051119e21f862d0a86119a6ecc04503d1375e21382169bab14542b84dd3906e1d3c0424dd18b1635aa36fc6df0c3617ea3a9c7f30ea5373e0ec806101490e0631f806508e50dfe1bf83e30701373601a81311b45372e30786649b93106c6874dc7836a06cc004811701411d5e41587569b8b002400281ae9b8700140d8434f854e12bc053434b869e0f7c1a54dc188d615a2693c06f1a4d36fe0b485bd0a7136f625186110cbd36ee56783ed07de29fa0e6c035013e003c07741b7836e2edc0e48c10836f071c0e68bb8836706dc00881b29b73088c01f824a8d3710342e1859c87130e841c4839b131d1a5e09e81788bc31a6c2f086968f3b207c3ce47a18f921e826dbc61f04a536d62de81fe8a4b14942d64db3815a03aa6d8c6df0ded36be36f861b0ded36b608d80209b5706840a1834d078d0d961b2836307d109e620f842304f136a620e8378846f04f40d8402d843600b416682369b4f16f41014da5815a04926d1c0ad01dd33e667c85ac9b3b05846ce4da1844a367e32082789063105c69b47b190621ec26cec5bd0401366e17182eb057e03b2697c4231a5d1c7605680ec8e2b1c7438a4d99844e0afc010408380a2020a1a9c35304b9365e20b843a9b2b145c3744d93802617ea414c63108cb10fc2324815902a20a26c8c31707d1363e112863d0bf5020e21f846501061f3c41b874e9b1b0af418146e38bf61b8c2d64d8b8b8e1cd26c4c6330cc1361e205842c905f0fc421747458e8a20ba6c2c64f04ae315a6c1c8370f9d36065f48c0305022fca6bfc21b046d35f603080a09af7147c2d64d79868214da6bbc2bd07d103d615e80b1024903c6078800701e9338e20f8ce28b3b16742e64d75882205f41064d738b8235c62e7859d886213463fe87ff0f891336266859d09a1322e2a98c658fd21df2054c3e50cf1029e0548005014d1cf63a8873b80061cf439d476990621da238acc7f18c61c54645471d8e3a31843898c868e3b1c743888c649adf10943964d6d80a2012c6984d6b8a2a15b26b4c55d08e5359e29185310b590bee05882fb0249359631f86df1ac70dac3854d61863e0fa26afc31706f5357628a85ac9ab716ec2d64d5989be158c2d64d578c3e011c22f478790721e1a6aac6df0e15354e1c3896a9aa304fc1f44d4f847a008269fc4e709ca0c223a5c7830b9e1d2c40047799a7e1de26a6c2790c7a19043964d4b8c8209da6a4c22504f1351e0a181ae9a8b04f40d74d438b7233226a0c403197d34fe41e87f49a7b05cc0b080209a7705740b680209a7317c437b4d37857a0c2265fc5bd197d34d62dd85369a670f046894d319742139c5ff4d2f82460862696c2250c8609e2695c5150a7934a6589872f16291d8e40a8762901f20ac40747cd90721f32693c64304ed1f9641e87e49a4b1dbc3fb479b90761e6a3f4c7450fd1348e2df83fd040534861fd8d06999716fc66547ab8f5620c43b84d1f8c9e08b46234d1d8cde1a5268dc2bd0609346631a865e9a2f0af4348823f05c51c5e30786f70bd6197a334c6690e2e1c64608466998261c6c61546678cce177c3344d15983230c438e8c36903b01dc59747478e8e2072689c3fb087534461e0843a9a1f0ef46674d0d87ce0c32685c0e504053426113822907d1341e15e82e69a0b03dc1864d038c9e1b32386c70f0e1a30aa680c40919cd33fe3a3875d025533f63df876f90761dba3afc7c502561d263a4875e99f708ec1ff82e099f3051410b47a990761ea267bc449089616b267ac31719e133ce1f889e499e30af41ff83e899df05240e7498987560e7c4c44ced8802059c100474d8e9a1f942a94ceb881610245524ce984ae2fca673c31106b933960b781ec99c7065c10b4ce18f0a1e2e41b878a900704045d047c78e961f1a39cc7391006177266fc089033607aa3d1c83d0f45337609e802099b7145429c4cd9881a10c466bc20f19ab1ef4669c83d0ef11e063ff878099a30eec667c3f9087533361ff82e2999703a4664c4030405331e205877587e210c405f87c503ee1d243ba4cc5817e07dc661c12b19831dbc41d875a997f05a410044358be217a410b8199032e1c2a219c435079e10ca65ec5b307e207d265dc5c3081a08322e9c09d03d917462e985990ba132e61c884090865) (q (ReplayFast.packedGroup 6 0x7da797c6170c2a14d2796c42f1e571ec43e04f298b6639ba0d4c1a30352008277dc5150b1214da1a1c3431df53c9e16183089e4b01dc0974f23883e06ac10b4f21883e065c1094f1f8332085a78ec41f034e084a78dc5b31e093c662d98f051a4a173278bc5b31e0a3c5669285ce9e2717440958f118ec22002787c07b025d3c362d5856c9e17083c16bc7790b990b4e16b83d305a53c262c58eea9e0f03dc2774df19be213ba782c3f7017e07da781c4b909b93c0613083069dff0fbc75c4efd81c23bd277dc61d04a53be623884ee86171b14183c30b07ca0c1a77bc0b51deb05a46da4ef39b3e078a767c4011d9d3bc635c83089ddf025c1594eed84c20dfa769c7091da52b061cf839315813bae0b485369dd306740f54ee78c26094a772c5b919d93b8e32082729dc3106c21d4edf8a3a051a76ec4171a213b6e01b80a29db30ff465f4ed780d209c276acde5101a0dea769c19f06f93b4626080b29d9f059c0fe4ecd882e343a722c2b71c893b2e131826d0791391e3728e469d9301ac1384ec78c320932762c25705e53b0e26785a10b913b0637c87249d7f0f841ee83df04c20c14394837a9d7b1be43964ebb81c2348a75cc2b705a93ade37f835c9d4713047514eb582de078a759c26d1b513ac63a087ec9d5f1a3434485fa9c2b105470a4ead905a1c92755c3b508753a962e488338fc220ca743c40301be07f40ac8165010e025c6cc8e8681b7036c7524ea9857a0464362842506113a9e11d83449d4b033c0104ea3821a02ca750c23b05513a7e18b83489d3b1eb437f87c89d37193c3924e998b72350c100803d01a605640104e978f621df274ac61b08bd3a4e31e82729d2316e41004e8f8d6e1094182806906113a262018e889d1b1ae41824e8b8f8e20d2744c5b91cb13a1e06f81fd05ce0b840b28e858c320942741c64f0d9d3a060b383489cff08ec1a34e7d8a2a15aa73dc25706b539e61f183489cef05bc1a44e758bc6393a739c7e10b9139862118e609ce315dc2e84e6f82a207d2736c5150a6939ae21d83e505c539a62d084ce9ccf05d41004e6583020d72731c3110f6d397672e84ca9cc3045410c4e5f8c7209ca72ec7df0ee5396e30e824c9cb3037c1014e578c2e39561708e5385821a4a728c0451a15393e2f886929c9b10541d78cce9c97010c1254bd984c20c0a5a4c61304992ca62dc8202964f1d743bf405b97b22ca402e805b164d2ca65ec8b4900b22ca25ecc04d009e01445ec4ca98c1e18446544cdd80ce3372724c63104b5391e09f8322889f00a4227483b80d220ea722c7b70f320b52369c6d31b79390e20a8d0e9c830b241f446758cea0b222acc4df0ab216b271fc6110946135e02084d68d4f0cac71f46a58c1e197a2edc6a50bb61a9a71fc609047112ee25d86789c7b0c5c1be4e3b827a085a227c085089e1d4271cc64304e938de0ec8d7c806300c419482389c6b15042344e338c3a0942718c3ff1a0d38be0c981469c5b00cc305844e9c5714640a34c418c663102714c27704ea094467a824e9c4f0f941734e2580761294051461f8c3e093a711c06103ae027a710c0390495387e3c3838d047138763c38238893f019424f80a29c3700ec25380a29c331cd421b872c90770c0441d4e178042068409245218a5a148270ac3b70875384e2e6873f0fed384618b83449c1f190413a4e0d858a17ea705c5e90d25382620c82189c0f10841f44e058ede32f2701c5b70a6d38066c188289bff058c0a34dfd807637ee308845e9bf30c5c1a34dc787fa08026d5c41f04253106368865e907b20f46204d4d8b7e07fa693c45f0c3614e268ac4bd0165113e3e6844e933715dc2c1899a8c7718ec2394c3b987620a2685c61708bd34060668020998b16e40ff4c3b8fae1e5412d483d988e0a1461d483b8c7a09d241bc60f0a7520962138218903f107c10c480d8c8611ca404c63708e506360e0818c900f04f46d54523892a148a3ffc0551a4d1ff60338dc68fe70fdc66247f1844a3532334c6691a29135e22284d68dbf111436f47ef8b7e342a11ac21b046908ce10d82328473086c11c47c9870e340212fc21d04bd096e10e825a88d310fc23447b58f921ed23c1c7c90f051dde3e487768ed71f243b547618f921d823f0c7ff0ff91eee3ff87e08e871eec3a147418fe61d023eac7f30fa91f7e40f87de8fb3207c3ec4797903e1e5a3aec81f0eb91b7641d86dc8e7f20ec39f43db90760f6a3eec83b0fb919b641e866c8f7320f43dc47ad907a1eb239bc8370e6d1b7641286dc8cdb203433645dd901217723f6c8070bb916963f885a48f731fb42d2473f8fde16921edc7b907b5000e39f80028e6f1cdc00147418e82000a3a1c74300050d3e0f0834e9bb701746ed4381888e0e0213cc22504f136de1118db6805b181c016482980ba20a26fbc4171a250bee03482fa8593089c1644275844a09d2139c22504e5094e111825284a3088c128424d84460932127c223049d09c6112827088e7111c239432384520c8a125c2230495117e222845e9a9701ac6a54de58c7e3792696c06f1a59355e2228d5689af135c22f4df5804217b413a4d658a2a15a2298c18f00410bae2b38d6485cb0b941f082ea8a4700ec223861b08be14c4291882a893b1274223855d070137ce337869289b7185c26d4cf5883a33d23cac7bb0f29) (ReplayFast.packedGroup 6 0x4154539829100e201ec5868ffb148604047d78209162e05ec7fc4ffb9ff62fca7b5c7ad19a62aec489890f061e0f8c18d906914863ebc58b86b50e5a1be43828e7b1d5e3dac539506986320f8c767821901c636b2833d0091ec941962e28cd8a0c7379c7f18641060941861208344a0bf109436083050c823ee282ec6f91bcd414e3278c02a07f33a47fdc4271d263fec7dc427584ea1cd2661c0c119850bde15d869f05ed09d681f83b304e940fe81f838508661efc3b789ed07e23d9436384f51a5109d681f89ed04ea0fc48038a43081a10c43df876f20a509d64f683f1062e09d482dcabb15263b4c20582b7162e10c43de8cd30f463ebc52181971eda085412a80f705e509d64f683f1062e2aec769840b162e10c43de8cd31f5e290c35a8274a0b31eb44f68abb14860fc4177835582020d5281fd03f15e1415e1f88f64a0ab29cc12b8abaa0a73d9427a8b12a0a31a7437c8fb8a09f293c08089f89bc70af435c8e8f084a378c6f3504d83b6085a6f1cde31a35412e2d385ab09b941267938020a08f08ac1a55045875210ca821c2291fd541061378d1aa07f0e4c5fd4fed8d8a3fb281ec2c107d10d5666987a306aa1eda81dc3e307ba0d2281ccfe5025914c60ca8530a06f017c0514fe79b5a0862074c0e91fcd409e2138fa684eb0ffc18b8fb90e0e409c13a503599fe1dfa819c2151b5b047c6d6503182f63742817c18b0b8a40b62158cd50419406e3d687a304ae0e3c80d45238a4614da6dfc58b0a2a36fa177c3d905de0d6a815c413041d37ae0908deaa0530c64678502784764072812c6b71fd9408e18b840102ce3a041a2861d1fc235ba7fcc59103d13ebe08084131f5d09d67b681971ff209d2810cba31dae2fd280fc79d0ee540760b78344a03739ec1ec82f295d3276c7b28ae89b4736940028da2a03316f467b501787fe108418b816707d20d1416c81fca02b01ac13a501382be05c40104e299f2a38a2808ccd50411403e1d58393132540361f38304a0171bac391500999fa10c2803c1971f09401666a8430a0070ea41d58972a003102c2068a129fff05bc1a54ffd875626027fdcd9f0fe23fe603482149fef1fc403482189c1b108439649a387ce0f8470649659346062c4b24ff587ce0f841a34f3988923ce27f9c21719f206d2576c99315da05fc51246e986361ba27f8c7470f853fbe07b812c9fdb10940918d369c6312fc33c4e29857a0ffc68d83091c620b8c11280ad00d208ec1228e2919e217b47f5c31900413fa61ff8cf11a120c6c2fd435585e60d541044fe78b7e08127d9c7071f653f963a487c49fc70c147ed83089fc3109438387031c193f661008fd9040538366848e0d07d13f7e18783e706b609541864fd188163f427eec0691bc53f6e03482769fb300f40774fd799fa10ca7eaced719d13f4e3e384329fa310245534fcf884a34da7e6c5e30bbe1c2a7e5c3e91a120b042fd4fc980d61fc21b0c3ff084a1adc15e8d1b1d1e0b8c1b0872c9f8f017c10a4fc5965e2fcc7e1c06304e13f061ec82f49f7f02c41644fbd88a2165429d4fbb86660fa27dcc4270e593ede0ba82049f6b1b042fd4fb38e0617ea7c5c5bd1f1512ee16084ba9f630dac10b4eeb8b2a3baa7d7c5c5041d3eb635a872c9f5710341074fa9880603a41734fa781ee08627d2c10102fa08227d1c41f07d13ade0bd8eb68c3f100430f4fa183163e7e2e2820c9f3b0ffc0ba80e904093e6e228853a85d30f9c17446b185ee1e8c3de46ab8d561ac42fd4f99880208027cbc23b05653e561ff82471ea70af417146b388d615ba356c6ad0d6617ea743cf831d0d3cf614d8f3c88cb01442324ed388423b4a784c5151e113cce2e28f329d0310047404e6f87ea39ba73fc3ff1cfd266e2c0899a9ccf0fdc7984e5980ca3d4a724c05d1c9132a63068ca89bfb100c72c461f8b7a399a1eac61907a9011e023861e894f129c6fe480d80de20326dbc0471b6d3e4e20c8f1e9e6316d47984f918b6a10bc67e8f309f1f16cc1fa85830b9a34947944f8d9aae136c1704f8b8402080c0568d3c9f1305cc1024da984c236a27c3c3ef08553d962da8f649f0b108c09182128ac318fc2b084729d33100c74c4f8381be3b3a7c0c2650d66346a7bfc5c10b6617327bec3ab086536ae0d58daa9917322c1064f7b871e10ca7bcc20f164e04b27bbc401197d3dd62e2817f04193dce2bc85d09ee3045c10c4bd9883a2f627b7c4d10b9d3db60cb841f06f13dae1f383df04760b8a7b4c0691b413d9e3a5820e9ecb03040fb4f638b62173a1eac03f05be094a1b0c2991bc50d7e1b083d506bd09e613c82169ea712647a94f618b7612e46ae4b078b0a160c2bf8b069877017461d4d7f8066182c6bf4d93802a364a61dc631187500c630580309ebf1c242b84f5d89aa355a7a5c60d1e953d6e03685689eb3010c29d4f578e120e0a79ec1d71e7a388a7aacce11afd119623d84649ea704dc01a80a29ea30fc42d9869a9e9f33542174e3980de38e27a6c79d0f853d2e36a86609e930efc1544f478c72198269ccd390d290d0e02183429e8b1d4403f4f438b1611ca083c057020d363e3378d8e9e831e4c3ea84689e7f00ec01b85368a5f14bc1a646d38c661b4a40bc7d5102d3cf61b38dc49e77170c7854f39888e13ba79bc4fd0cbd3cd6206842e9e6705fc1054f318192))) (q (q (ReplayFast.packedGroup 6 0x1fbc2df80d50402057c19a83e9059217cc2f4802104e63f9c1b041cd86820eec1de8235024e073433a505986820eec1de8235024e3e5433acff9165d02c605886749ff33fe44d34f959f2a00d400780ea846308c4823505593020282732c6ff1cc9413e28e85ac82e310040b890609fcf33dc7f3504787de10c281fc77d20471da40e750218c922c5a80dc3450c3a0d22807c5e118093e8e18b8fa28683187c1a04ff980ee29ca403c2ab0566018c6a4451fa03e0b521a0c9ed068210a403a8807134d0d065808341046a0fe455d8a93168e0fdc15b8ff90a3e403a80bc067035d403e1fb876d0f3207c480782ce9ff30fdc1a38349045605247fc81f0a01f05248234ffb80be027a28fc30f062e2bc420787b686830d0428f89a7100e2c0267fcda5000a36ca28fc07516010d064f683411b923fec4d380bf1f4e244c1fb83f90832342467f87731e0a399c0f885af1626052425c8f610b5a2c5c28f85190afe08640db8b8b1b5a00d459b4fa788323e9a801c64d0d9d3ff61d681d08683372455d841b14863fec4f682b70826040405f8ffd19a61e8c1a0820905e605ec12a8a4e9ffb1d640954ffb846a2a4a39ec73d01093fe680f82ce9fef1064687428b8516315a5a5cfbf07d12d1e54980bf13d92cf65a38b3d05162d2a5fccbf916622fd41438c129d7b18cc75e4fe98fba1d74267812b09663c1a645c5c519153f86235856a9fa30a045fa46c38d8609dc1814eb383363aca7e3c0c103e53f1635c8306954f3abc71885fa94bf1b146f386411fc5293e18b8378944b01e42c281d09427145429b498180c23f1a1b0c98106c2297c02f8ba1209e04046748a24930301840338a4e86c32a9c4c083611425297e7e2897314be0d844fc4a4f949e3f148278ba09f8b33a440e89929f6f085c03382189f4b027c7ca803703f93e765f98ba105e2301a527ca4f103a26027cac035013d3e066d682129ed716a42774f4d897213ba79ec061035d36266c486611d7b18d43964eb1806a0282714c0070249378e34e8ebc97cf19343664b2d9b8a018404f4b2b96560a241418be696572cb413e8b2a97f32fe4142828316712fe65fc828f165930be6168c2f0d9230aa678c6350e16178c33048118f5a1db2117c217045e0862189c31305d701840da4235846a2c0440883bd07760ebc4d38a7300ee33c420b82ea99e308d45808811077a269c1d78af119e2290c0be83bb14e601dc0938de3165e3cf45e44de39bc61b1468d4cf19bc60af411a8b0110220ef41dd8a73134e01dc1ff81271c522cbc6788063013e0ccc740c03505c138a66f182bd02460c0a6f1c235160220441de83bb075e29cc4d3807705d70bac7e24811902208d47268b009aab0fa403380f4902320446aa8a43046a2c046fb8af114e62aec1758101072e40826aac23516020ffc20c843a95d3018c70749db80c609da408c2350eae2c02407c0631b41201e1d58bfa846b10a411a48058cf61b3a3fec5bf1f391e266e28e228d1b1a347ca46fd81c60b82343c17d06b91a160bd82168caf16f47db464988421c247d6460980d637c211ac61f0469159e2048391085d0d860be8bc8846b08d42b38735024e0af421286b706c2378c7c083090d1e1a343448cfb1fd2003438e4567846a01d467a900f17f50d562138ff68683269c55d8a431f4a2bc2189c319027a0d12175d05515e10ba61f3834c846b1cd403a83ff06261ef43df8cd30f461dbc1aa823b05d6400435a8341076208d41f282e30d1e0ba44d38abb1f4a290a11ac3b1070a301c11d8be904f61b1c16583250e5a1be42b38c050cd6181c11a8789101e1a1a2b3d0010d1e41641744341a0022fec80784210c910bae11d8be904f60ffc1658325084e085c10c80670d0a0ec47fb8bf30d6a3ee4603862b0ace0bac1a08bff176a017401782330f0a360c700846908ea15043fe8d550cae0ab22b3cbe91812201c30481b5046a15043c28d830ace2ffc02e84688d0b109c10c80f717f6403c7fe831708160fa415a82f304aa1b6c155435580ea0c4c801835520022fec1e584210d6a192639687090c9119fe384872c8c931ef466989a7162e3dd4521435580ea0d541e5841f042e0dac7d6435580ea400c5fd431388660eac4d342f98f7a10ca174c9db07e22ba2162c3ff05d20d1213ac23b05c908be0c78dac80eb09d403a822f062e100420e83e902ce0ecc1a28e810c3a244c7f0837b05fa408a117c07504ea0ecc18b901715260fbc82d407584ea01d4117873485730b14718422f82ce1004578890d1222109435b8409072610cc3de87bf0f861f043d6879b0eba1d1415c8a9307de34bc5218de709ea1be458980c3025603dc07e80f91fbe0fa415a82d5059e19fc342822b068a0d341df86eb14e61c84117864905020d6c18983151d610ae635b84251226243c6788e291a360c6c75786411bcd0a4625f86bb0cf101d639a807504e908c67a68efe80eb2aec57883931fa2100421987bd0f5a01d454983ef056e0d5452186b50462109c10c872d07d2046c21a82c884630c3c1f18f1f042e3adc58b407595e20e4c55d84330f861e5c3de87a319a6244448686c71fa23dac7fc83bf20aa29cc7fd8a430202082417982f92036060c0c382bb05721bf437d86a310221cec402807504620a427fdc3bf207d3fe655d8af102ce10041a2822b0476) (ReplayFast.packedGroup 6 0x30f429f4cd787e20fbc4e24c5b902e1a8a625c0650072028a61fc779041930f6324880c85af170c16b820c96c3030c05f89b29683103466b4b3f807240da19bc3371f752cf618b8e06851b28b449689af01823c4a142cf1312650a0e1418285167e0a041468b3c850b0a0c147828516792cfe59f828718790a0e1418b4104fa0a2459e4b4198b609fc5b04283989630fc1418b40a237160c2c08970a233157c10b51178d6a192421084730e0e1cb217cccd305f10ba6309860f1b360b94171803d05d11c666048bfb0e32300a88ac27d17d122f608088bca22716c451e51118a2a357426f856aa21f355c19f853aa21b16c457d510b88023fae6848feb07d129367ce8c03149a194c55648198a7e0c1c40c8f9d1565441e883904514a1441e8228935020227f240cc433220e10348239045148d176e1788c8284b72e846038f9d17e62fec2ed80550c5620643ca825b071e097a551c6530e4d27d62e887fb10021d743e38aa3221627d2551caa31e7527d649689f5145601ec096510b9e16442688384329e9308ec7a44aa39e16104c2088aa29ecf170c2068f66a20f0ea44fe51058b0228aa1adc40906b5440e2098f3a91bb3c2c20888dca203102c8238a0e9cf7103c73d4a2f8aee28ba87fc05f0a0643f627d80a09e17170c2068f0aa1f716ac27750f98fc2174287bc5830e4940e681c843294cf15dc2c08a66a1eb066411785f70bda1c2a176c41305d943ce7338cfd208d43c608b88249ddb03243418eeca1df0b9c0218e84a1db01ac2b550eb8afe05fc81f8f74a1d316f46fe435988323dc2176ccd30f5a1edc10482ed06b1439e6dc8e4b03f92bb672383e892cb2594576468788221a1a30ec61d0ded3c262de8f0885f70bec1b75017876a0eec1914d93a16e364c2fd4e2980be38a40504a3fa1b2405a4b2ca3f12c9439630682aa8dfb08f437e50e381c605940fe437186d60f1a0a1c37102853cb62048f2ca1c32e1c59781291741437e0eb821685d741dc17550dd8072027a86dc5911fc1436600b801102491b8e67b86e29b27364c00d8124a1af0c8c1f450d585560aa404e865e8287050c869c6e506453a5e2088e969f83095c1cb8fc11cf53f0e1388fc300d6078a868cf1f07ba32fa863c5bf02ca431a074c40301d1433e33d908a87b7100c1ed4f898b7a100c0718f88a19b106410b4f7982023de2865c22d17d1432607b906ea18f03940ff477d8b7a3572343c77d0f621a1a7d4c68f1f511a1e188838b0d0d077e25581de900f177c30c880686630e2c19843db82d203a2193c79b07b60c9c1684cf996262a4c3418b1a8fdf34242df87ef097233e47f350c58d8a4292855c23d2155430e66a907ea183040483250bf83b2085a796c3871e5942f61cf8fd6a1771ad47dc50b985c219bc30c8692a16f00640098124a16b108485686bb0e591a8635086470d993cc60608f30a16701c40f250b18d3a2f9a857c38b06b9398e2078e628dc31b8437b47ab8f5639ba856c5fb1f661afc39650ab81ce0b82373c6e70a3a0c8a854c38720fd4036854900d159942a61cf838d15c1429e25582b0a14b098420e8d1a86430c841f450a3802e002407650a1802e03b27c2c17b1f09427e1f884309d571054755506787e2419a84ec39d0a6639ba84dc223044a0aaa84cc4e90425425e11e80e705c9344620c8d10a12b1c246f3502782fe073a3afc75f08651bbe0a88bb48ddb0e7c7c3467f884219fa2eec6ed0dde1772806c39315893cc6813812a9ddb3ae480f8f3086c309845ec830707ce0d826d4c20b02f63bb46d487292019424e2069046a047408c3b85091873e10ba17fc5190a2e0c8a058c2ff0161423e0a681530e8534e630a8d38a11b067c3848dd0a1170af4683908985c600fc3098250a10f116411a50858c1e19842f586f6a107184c1724f2d9e5a1f22840c6110a753f167c28d4b1f8941fe204842ea0fb00dc0bc4fa188223e8283dc5df0ded41e63b781f49d2f062c2e2835d1d2e083283bc0090022027a83ac4990ad53f467e88c12a0e700fc01e8344a0e3379c37c835ca0df13bc235850ea0db0fbc16a506b8ce213ba810c34900860d1a3c4c00f000a03ba0afc01b001a03aa03ac15f1a5e01d211ac5bb09ba16ac29e4075846a2a4c5218789160201d41f789a720d61cd420683ab08561ef46698f75204141ae3c48b0100ea269c521840d046a2a4c1f7815f15e20e440be842b0f7a334c3d6820901ee379c36286f906be095418347899c9a1e2233ac67500720d123c4ca4315e241ac1de83bb134e1e24539506b82be333e20b8cce8f13049c0be807717921e2459750699b8a35f2830c17b0415416e2cd8552a0b3048c7c286c51bce3fe67a684f11bc93f160918fc4947f06040be8a3e964f2c9c1044fb58be217a43854fa58b12145441ac4511a691ed63da8834849309241a54f958c821c2a1b0c72906c12d1e113822506091b0e25f8d5c8ceb0d1480d824e86c30bf41bd43418f42208a0d3c6bd1f6906860d381a100410cd619a806b06050cd6361830884e718f413b415f846a0d04093815f07620ecc18b84211ff22cbc1398abb08020fa47d2800f00c6017c16486bb1f3909ce0938f9504e5057e30f823502be09ce5a38b86839b16ec6ae415f8c3e08d40af8735024e13d4078415f88360d041dd83bd07f208d46849059039a)) (q (ReplayFast.packedGroup 6 0xd1a120ccd5208d02a61fb8f90811310048218349068e088c80940698a0602a435a86411e7213d403484fb04820efc0b780910112090c27785ab0b52130436d909b00420c640ec85370a721bd422f424380d202a41208089012205bc1df86b50c8213ec79c827b0d8e090c36c86db0bfe1274499903b0e59090e0b785ab0b521304142858b03b20f2c23942418d6a190405484fb1e721b1c2e388250db6090427785ab0b5212fc36c82430142018440b8c012222266a121c00b02ee00ec29b853d0b2e1bd437986490bf63714382857084831ad40348641015213ec36d882500ca445c0508dc502ee00e436c8241084a0c2418383e707c20a6c1a2424184f61b1c6968ba10bfe301c6028bf3179212743ff8357181502a630f86b50c8213d41468f3900d21cc427d86db01520efc0b78c3d05620acc12082430476355c12d84ef0b5616a425f84c10a6e14f42b986f30bf60994135826906aa1fc420385231f7628d212dc16f0d6a3ce4037880d1c0e14541478425209102a636d86d909f61ad432084f500d2187c2e380a909de11bc12d83ff1f9e08ec1718d9b05660f94002862284b701a435a864109ea13ec36d85c70db202a4277846f044a130425f85a90b56187c79c80f10c4210946f38f010612099413183e707c214bc010816306321f4c12d85368a5f05dc40c852f04b5188635a864109ea01a427d86db0b8e1b6405484ef08de16ac36388171802266c73e852b9b3e15a2291c22500421fc418c840702f60b5a237c5a90b560ac4156833d0a5502a627d86b51e7213d426f80a9044a01bc4068e070c8614542128de71e4e0c246f287010632268c01086f50c4102a61588523055a165c1118243067e14542ae846f0dd21cb405485fa8a5f05dc120852f1031237620982d68e33109c4de82168c83140c32046558a320a3a320c4f513ea01a430f873109f61b6436d84e709c619041df87188c8315cc320828d01ee1ad436385c70b2e192428a88dd15ee38a432a4af78a2a10946f38b470572157c3808705063217ec4998deb0c43090c22e862091bb227c46e8f3a8cab03dc51f85711ed21952320c6b50b8e109c7dc8123023e35ec57b83bf056209e63208d9f04f135ee2138fb9217e2bda6a5c2bd05c130f61118dec95ef44642cb4a4d818226aa105c5c30e96082a4fac6c70d6a01a436c86db04f617fa291c523055926f62138fb91e3e338c88f90f4903305dc12080488a47148c15847b98b022c22034c50300d1037606e80208a970c5c29fc42106f114ae6ab87b8879717bc0108319863237fa147c3191c5d096e36f853880d3187c39886b50d8e26f403484f5051a13ec36c86db04b6029c147857303b217443fa83cb09de12cc2a543cb814e07840b784df189635ea147c4fb014e05bc35a84f5051e13bc2d585a90a7214dc37a803b08bd0a3e27d86b50d8e14fc6258af684b713ec35a84f5051a1b1c1478573079620640b78c3d03c6096c2958de71a960c1a295c5d110021f1c4fa8fc30a55096e210872d1a960c1c12d8a4c987b206435a84ef096615cc2e887f509ea0a3436381db0a951ee619f853c8a9730f45e48bff0b82152c3dc48198d6a171c36388178b2e150461e43cb8ae6174440087c709f61ad429f8307079638344fa852b860e441c52643cb8ae6174440087c709f61ad42e385970c9215642ae83cb103214ac296872d07fe39e2147c6b50d8e0a3c40b8c00851f13ec35a84f50d8e14fc1478ce50a462bde6c085ff8bfe3002291c33d221d0a3e6008c03165e2fcc143911a850b148c29c406980d215cc4de861f0e6213d427d86d90db6139c271828502420a3c57b8b3f014e07846bdc93306950a3e2b982850242379c07b85c7051e3f743208d4b04ee192475a8596851f1ad43638654851b16cc2d889e8850b174440087c70fee1dbc3fa8cd301ee299481b8d7b051a300c5978d310866120414782849af7170c10783cf081a104c55789c91eca24fa32acc03165e34c424086548e3324cc38c4a678de63652405c5b112a901a64de86b50d8e13ec36c86db09ce01a42128de702422d1c15c880b1c4a2bdc81b8b3f0a76003460086f50de617ec38286411b02299a405c0691bce35ec7ee8d4b19ca39f44cd8c0080d3299481b8d7b00d2202c76b4d7b9802300c59784890ca92bde0b78177013d29960038005024926f621382190d6a3ee47e286db0db213ec27a84270d8e139c2718af70a4224cc08f8e0f01ee171c10b855f0b2e076c1a58d5717fa34c460184790ca924ce2958d7a850b0a144de8a65018224ca57bc6b51f723f1436d84fb09ea109c30f87311f622bdc0534fb189f613d435a8fb91f8a047c70784271f622bde78f8ce315ee30027d8c6b51f72109c600911b17f23ec41e54af78b024494891857715ed448e6799122a24b16c4582512399d635c42e08b08a2433ee42138de5042d447e2fc85ef0e153f2e1ff8fcaa23b00e46c04fbb99ae1a6c51e8a0f21e626e2706c421222e0ecc0368a4e9c0f445c6964ded844a0aa262dc76f1ccd202e7078e0c8d472fac1668c148cab30146038bff17e619ac3158c5b1051188e1d887f08bff30146018c070bfe188c33586a31026202c2c08654987b30146018ba1180e2ffc311866b00ae316c2344817980a300c5d08c0717fe188c335805708fa1a8c40b8dec8a7f) (ReplayFast.packedGroup 6 0x246447e88578c9a300a422c031179e1b140188881108a244c2b985d110021f1c47983f10862102c4674845909a1b14467869d0062246444089130ae616cc2e886790fee1fec33d876f0e8e1b3432788a50896278c44f444b87f600342258d1110d639bc46c823b014a366a420c3bb1cfd19e670385d083e7052405a81f28ccb0fdc7764549a06a083a263c3fd087500c601888fd09e213a426386651226111c22588250a9215dc44a87290ad1152636286651226363426388250a9200c42e184130cf2173c3fa8cd3041e04042bb88448cf31b1441285490826199448985c3088e112c2b5817b0cf115263328913088e112c44285770b06231c42b88410ad622ec0bd8fc6898f19944898d8d0d8a1a742238445184630742748825174a1ca48248c33119e199448985d10ff61d1c3fa8cd311ee226444888950b82152470984c70d9523de33289130062170c2098101041a1534422c8f709fa211271ac40d213d33561c383ed21863e8258ec9bd19aa3cd2427c5b307e235c2347d0190d1d1f4e2128ef089a31344217468f963a38d444083f10b661f4c2248445120a213c3fb876f03ee02d472e84dd0a161a3c7afc84d1e3622da72ecb1d0b762412427ce3507e216cc6ca884f1e521efc3b78cbd0292111422585d10ae634d258ece35110216cc3e98e5d109e10241c989f501822c7274bcc5b0fed39ae20584309cbb38d444083f10b6636543fb876f1eca2c76281884c9083111c2258840909f111c225890b11ce21060cf8f5e8fa7111c006844900361f4c43586b509de140c87f84fb09ea213447e890501da01e40608b1c8fa7213c223800d0892111435a84ef0a0643fc27d884111fa39743e94e358e6223ca6efc5b30fe536362d889049aff05440e747798ef238a2693c4131ef11f4e03c87d2993b05246e34c4581be148a1a4c3f90691310e2138f1e983f0c441c686ff1d2d2fae04c81ec86930c5c1d7834897870c5c1d7841506f12e5e7338b6f9a4a17425b3cc3118220cac5f64b2b96562faa5b2c8f3088e11142c1857710d6242c7848e7d0332067c440817b113e239c1f88cbb19aa3ca25b1c4f90cbd2c2e3418b8c8ccb00c427c88fc854b2c2c639428f98ee310c1668b94850b0fec735426b882e3632018c031050a11f413584750bda17942228ddf183d0a16222826b088e306a135c03108ee120c2238e5d184900c6142826b0cca0a9c14f828f04f6318462a805d00621e143c58d831bb60d4c1a88c8718aa18c402e85ed0bee38d43854031888a0a14135866518d20a946228b6319020a9c630827b08ea00540068d7f006200b41658bc3172e04dc050816902bd19963328c2a96c71b643328d27185519961478479088a30721b0c42106c10a3e2238c22850b111c61184750bda17943328445185611e460e426b888a111c142826b08ea17b42f2865f088a111c14286db04d709ac23f8489090a3272142c28f0db60a14223844516de11dc23e8b66850b111c2228284851f17942f6847516c61114223828f0cbe2dda5b1c5e50bda11d42238b6308ee40ea5b1c445088e11d42f685e516c62d9423e865f16cd4126223844b0ad12dbe5b1848316dd40ee241865f16dd40ae60e8c2308f62cda7e3c5c3082219e27e2c42304313a9e2eb85ac9cbb11d42f685e51bbf1b6c32f4d2788ea17b42f2865e98530c5c1ff8ea697af030472e4bcf8baa33da585cc870a9a2f6a339c66f0ce60c22094c4750c1a346203fc12900fd205e40b87d295bb18546d84ac98ca619344fd4ac195822f3c2a38c28958315142a18bd694e3349c29b4a69958229c43268a689583193c3298b0a8f9b189423246038f9a180c2438dde902b2b0456e838d15911e4640a87909f87186c66d4fbb92b61a0c4aa4fb187fa07f27c8c6330c7a0ab2797c40d07da0c4421582ed0f7935c620685c31ae13ca61c9907e9ab705f46ba838b207d029625c8d5a806f14ec73e8061006e0292775c05f01413b5631487389d6b360c2344beb97d62fd413f8b309cf316ec26e4e7787fa369a717c5bb0a6938a62c185d09c2f05f420882d699b716dc2c38cda9bd33cbc6f486929bc339bc6f08f749c1f0c5c1d98e769c1b0fec70a4e078d961d1c3fd4dff873e37b26fad0f90f8937b63108e709bcb0fb48484c138c9e304a6cac5c10aee17326bdc3f503e9205e40b84870902319a655c24b049a00142ef8276994716d47e34c9b8b7a3baa553c3f1154d1af61fa8f2885731af415c4c3f80ce385a0c6c43d03192db60368ed490a3224c2bc885093eb0fc44fa45db8bb631525a3c5b311012bde1fb81f6954f0fdc5434a67801e00140794a4f844a37d24fac53303ed19560ad865493c7040488149bd881a3dd211bc06b046d20be206882e93470404815491d80da11ca40cc00f000a03aa33ccc3f0b9d0b1e1638678902f31ac23d8c748fff17ec1608aa6850b2d941428b768fa72d545a7847916a116a62d585a90a71195e1fb81f48c872e1c60284c917f919061f183dd068d188e2e8862189a210ca1e5c223079517fe2d88a6c8a5f16cc49545238802195a24ec58109390c6628c8318893b160c48e4287965e300c1438bf286370c6c533446f87e207da135c26b194611ec65543cb844e0b8a147c26b16ca0a1623c8b6c84d712042438c9a84d316044f1425b833e293a121c60f0c26)))) (q (q (ReplayFast.packedGroup 6 0x10ca128c085069e22842a583b107720ed44558855115a0fb432e8d2f1106094466989bd212a22ba32ec54b08421974412821706d613a4396465d914e049c44190b71005152e5fd8085916621dc1a7854b0cba2cbc43c8385044a088c36b82a917e62fa4601885300f2021243cc5f50bce1a5232ec1270bea179c00580130142027c34a83850cb921de1118873980a21be1668be88cbb197484d454b870a089477b886f0a9602fc11282291eda21b4111817b033e21ec2e2901d017e0fe443b840d04820832437c34f1dee21bc05f822310e6386c04e88791e2a074c0cf81d910f615ec5f6832917713c561c2853f844a08a429f4e1b869e3bdc437838518790d3e783834e893f10541fe8d08869f049c1a88bfb031b08945f9822317d208946c0827b0016004c13f8b2f1c460d3c051809f093e386c5e48c0108ea07745ff8bfd00b215145da860b03193c1e1128223222a2fca437c8a1017e21ba778c311215d020e20e82bd0612100c1f4831d063e020c06980e300413bb635b872c9dab3eec49e4eb5825a3c442e740ed801e00140764ce783160e3437f841119cd3ac60b78cda9d5f16d406089f49d33103480289a29d0f1b141844e7f8aea174273cc17f0af20b5a72ec423022a084a6b8c5b11ae1387e2118d3c90631b144184e078af217326d6c3fd0b722ca46d682009c0b08647db88d89bd71c1438082889b8715e47bf4dada19a33dc7044d998b86268a3f7c4190fdd020e15e83031a0e020c1704d93857a034c08e8ed0891b15342464d8f8d8a3f3a513c359144d36366698cba9a9f02d46a14d3d8432003410b4d3b881a1aee81f820c809f1afc35d8288804f009c13f804f1eaa097216dc2db05ba0fa2680c0930116008267bc0ad007a003266ec21907ba080a03fc0d1210d012e7eb8f04804b012c012807e987f06440cd80d098671b6c333400d801a3372044c00d01112f3e0068fca8fff00343ff4b65801a410a5a3c00d1fd5293e006910a9233003480941a1801a0682298c00d0a61244e00690ac9217003485a4905801a40ca0d3c00d034d1aae00686aa91fb00347c0422f801a08ba47bc00d1bd523ce0068dac91cf00347d948d9801a3e2a467c00d1d31231e0068eae8d5b003435641a9801a06a245dc00d1a751d4e0068d3c81b7003406d4627801a3a1a302c00d187d17ee0068d98851300342fd4021801a008211cc43f1da90216313804f0512009c11c825d0c0a0e6404246058c0a387c3a84239809e181414480270f1a1e4c3c3875304720e9404248a5826a40da24ac03b00ca12542398f6108bd227e44f8b3508ee2cca44fc48508fe306a440cdaf0a6d21ae56a8a7f0d062b6a426ceb50f09211609b8eb08e3340240fb468f873a2c72331c5150b0e14d22f9c00d05ce0b8c0568d4e88970f9c1f0834481bb08b416940d1801a034406e4449801a0364680410797962cc40de8bb68107003430c8d8e8003041c0008082802b00246e1400d802a003444f415f8b660fc42ce400da03200340af8913089611245a38f0a889303dc22445ed881a0b5a006c57302be244c0068b64802b198c00a45e587e23ca2018c1151e41005601880148897003447942518f7a3cd2018c25100621742128c58310d500c600688f310021f1c21983ab10d5007e70287f680370fb41ce842e802b057c489400d802a00340184015803e006c0af89130b5e16cc6fe8880801b106c00d868f07f617b42f2800d0876005468783c10cc209446c088a48063057c489844b0062170c44f40318896227c0af89130b9e1fd4669841b006221ac2c18e17089203dc2f9872d0e12239a2f9c86b1e66242a26cc7f51b29112e1ac801f909a406400f882502be244c00f8cf7108a21ac2c185af0d1e03dc2e887f70ff61dbc3ae84d9089604b403b88a488972204225801a89b317cc2f284d90d25007e00d80310e3220c42238df71bce007c7ee42c9882a0b2245bc3af1abd17de2c185d4803f105c00d83fb08760af400f85f7202e0fa244cc41b0e59211644c801580360fec01885ed002a105c15e8edd108a3f8a00ac01b0bda00547068d489133198c018801b088e1c662f985ed0bca17dc6c9844980623ce2223c4171a35111606f82e08037006c80c815f1226213401884470892220445b85b31e0e1fca00dc50302be244c38c801b0b6617cc2f28695116e21ac222883d8ede1fdc71444459cce2bdc48280b508891c6680c888085930ebc71e428b907a3f4413e828a8037006c0af89130cc63b6444f85c305922202331c031001a1c62164c5b31e2a3d7a00dc5e5001a006c04b83c105921b6c15986631d9a094a331c01b0782025c2f685e5002a003415982b104a6390c6a442c980360f0404b85ed0bca003420d8cd104a63cdc159424f82320c1a00dc4fd0a0617942f68663114a00342f2824f006217cc223801f002a11242fb801b0836343c277813502320b245278283076e10e486b48958b061732448c3fd1c291a3e0af868f122500c635a8030908b0edc6fb45d596de1af20afc5b719ed00c60af803119ee175439a415fa0322114018873302be0d6467b88810b7616bc4898573116e241444f85c3110b3a5c2e4415f908a17cc2f28695122600c42b9869d02be11144428919116e1a0c48248858cf22462222c449088a39e2422d019108a13f42f685e50cbe) (q (ReplayFast.packedGroup 6 0x17fc2d989bf084e22344ba90c7045d22362d989bf1c5220043e3888d08660eac4ba4893857a3ea2446ccbf19c60fac7948a609117106470244d189a2173243dc3bf1115111620184448a1b17bc2f382250446025c156850d0cbd21de2da89f490eb170c3a5c74b1b31216e21283e886730894113833890ab1fdc7b146b387ea3d922c6c58d0d65214e67185ef0bce089411181dd078a2d8c15647cf81863bfa3ceccc320ad1dc620690668cbb193432e46a387da35c2342c101206916a6080834e8a9707e4477453387e216d40fa433b83f2243a19cc4251d19096e2ba8f7e83f314cc2c381f884530eac1c9885a83f307e412d853310fa08a411188670b520eac3428339068a052419d83f1085e1efc3b784f311250cee2d483f1116610bc05487bf12021dbc0f880bf0a12212219cc53304b61a141ff879c83f3096c29985e7001600742fc854b0a660ce437c85b70a2a35940fc8d790cc50ce619c825b0a6621f42f3800b003a17e42d4833b0a9516a62068409113621ec471433b870a0fc421787bf0ede14542b6817b06760ec40d5889b205a16643b881f50dd621d219dc5150ada16dc1138013003a06bc40184270b5a1f3c19d85a886730e1412d853310fa0fc4005801d10ce1a8c0a4817906721c2440188e310ee226c0be85e5205a1efc2cc90788d470e142f385f919b61bac37b833b10ce004c00e87091006238c0d785e51cfa1f043a2872308d6161447c46858bce002c00e85f90a971bdc0bc8cda84b714cc43e858f04b60e142a583b3077e1a142db851502de3ac429b86eb0d461be43b8c3f1085e1f0445187450e42193c39789148d47163c0fc8d648d0b101c78f88768a97179c2fc86f70b1e16dc3318cdb03aa07e473e425b84b61cbc29985e70bf21bdc2f7854b0b6e36f4331454b8b1e179c2fc86f70cd1096e397887d11160f741ff82250a66096c2fa85e70d2a002c111801911c622cc1c9854b0d461424429453389e6179c2fc888d0dee235443e89010b6a14cc737889710cd14ce43e8907111a23542f385f90dee227c44d853307ba0e7c3b687710f5a1da4450886710aa054434281ce914323541cf8ce311c6085c20483111d6d227e48085b5073e0fc42068de110ce225c3b787bf1e69225e48085b507e2179c005905703ea21240a485930a76143422f453392020e7c401889b081a14cc05488b28a670fc42998893920216d41f88227044607dc05a82e0911b1e741ff880311361034483887d07e2089c4468867137a334c3de8b3d08560e44471488d9006226c48385c5081a222c1c283b3111a40b23cec87d116613cc2a5c3f11202399c06490f30ee60f5c3ce82d50e5e152a447c181179122360c588e2911708a4111901c9113170c816486f90e62e344378b86910f170c6ba48838afe1bfc391487987e221e243dc41f044a08a40d58f5690f3170c2d98f6f085d21de2068409111121d60a48cda90e321d437f887a90db17bc2f382250016004c11180a110b3197c156485590ce15fc4834803884e34223b2c55f0b2d19762178e8b0e4912be20d84ae8a7f152c45944af895e14fc68483f907fa1d94401865d10cd214625284ab0a751d96257853f1a120ff41fc88030bde179c11285f9044607841e086f7114614ec3b28d80854b2b041524803801600740ee81788a7f14fc3988223044a0a2c13d86ef8bde179c330465d91aa1bbc43e454b922a1a0c480453f895e228c84d87310bde179c256865e895f089c11483e9087212bc1118225165512be21c8c3d11450cae5e28bc706562efa24fc89f2055124620180ee879717d42f38ccb08061a4c1e54251812e30f20fcc5e700161244436418d8b8a05fc69d408987ea4272042c1270016004c00c808504a2127c375818d0112200a0c6c8d5093e1bac1288085024e002c11180190a96215407580ef0b7e06342c484511cd906360938223010a094424f885510a206342a586eb013a004c00e84af03f2081c0d8853e895f12bc84d41f98016006407580ef04462d9c279885903f2342420f865c90b300640058f9b01dd21565c2832b1711152e093801304a208941148851001602847b6849f10b238dc0e9819f0a96088c3758b67024e179c00590b710aa21dc080888d112615d4438889690ef179c00588bf118615d446488718a7621b6279845e90b3094429f485597460cac5cf485381d62e22428c18d04a230f224fc421093d19764288896893f0214093800b0032127c32e880381d62e1a32ec22504a208a41bd85e70016089c0098019149e36c224fc019001609440098127010a2e3c0758089093e306432e8803083a42dc5d38853073e22f44454853910e040445c48038032002c009808904462fc460c822704520fa40fc8bbd0652235232ec0190016004c044849f04462fc460c8225044e08a420f8f6d07d207e45de832911a20eac42c4251831a179c2fc83b10dee30240c683b1024e002c00c8085170e03ac46a822317d20cbc5da81f9084234220c6c8a3031a3c1c5fd418d9146049c1a8818c810b152c12880bf018602d404288c10cba21c2042c0b5010a152c12880bf0186049c401882517420404436865d111d200e5fd84210026006409282170bce088c1b58fb90d6a3474439465d897217d42f385bf1a9a149426e84f50d29152e20e8225044e1b14182434f9682) (ReplayFast.packedGroup 6 0x3042da84ca919b040409545f5881e05f408085f48fc71f8c3bb8e66916b19ec05a8d208fcf110c21f87e6822f13cc08b890291373af432f44ed904a13b489047db8446006422d85368f9f431c3d0c427045d17d6593812c8be7100c6a180d30402038c2fa41178e5e245c2f9843d087e193408b8869075616142458fd30fb5045e2f9811711d219342068ee511ae0e7c6a088b50d063e1c7f886ce8be713e447d44918b8a226c63289bc822f236443f889d022e13e447d85b9087e17cc45a84031a863a240698d411f1208046ce884b03f221a4248806100f201b459a45f3887a1a0c26680c311e5045e44e88d910fe16e43f187a10be622d434183ef11de33746978117119a1f3c42548ef916a02d475c8d2f119917ce2dc84031a86034c10080e3084e17ca46cc8d911ee239421088ef113923de2049067113a23ce21388ef9ee2212a474c87f11b2140442548e78b72100c6a18699040123860d588ca91bf0f4444f48db862e0ecc76947e78e7e1f9c2a848d9887a110482b85b517ad235606a80e500ca0062467c5150e123702465c7091ad5231e2fc85390c363bea45dc09903c922ce3948dc091471c242b748a181ee336244dc443087e05fc2a8488987f2364224ac63f092921f616c833690f701d44ac48718b06188a436c2bd07be0c741718d07007e0062433c5bd03f214f2342c0c10d0a268a42ccd250d65214e2078ec4902339bc4088ef08e7f1104221873e86a70e4c1cc838d130d09f613e835288cf017423b890108cd21260d0821690071b5c68c42cd8e8e1e5c3ae864f00ee3c941d68e83059a0a5a3f7c3fd0fdd1d4e1448e088ddf151c2a18bdc8dc700640bc80d31b4d1b7e1f18d0c8da32f745f1854317bd1ab6337906a8d5704dc01a805f0e3a021442246718c2a19c400e400b8016245234cc00b19ed1a560058d008c0b002c61f404f8016013a2fcc00b1bd517d60058e1e8be7002c69e407f801601fa041c00b010517be0058e048bcf002c6d6454b801617ca224c00b0891034600580d0801b002c006453f80161aaa298c00b0dc5143600589188343002c0d04505801614c226bc00b114112be005890a8923002c48241a78016069a1e5c00b11f908be005822e8677002c7f34339801623da144c00b11e5094600588e68453002c46c42278016231a112c00b0d5906a600581a88447002c45d41f980161d4a06dc00b01b5021600588ce80b3002c302402180161b7a00ec00b051100660058020802701646ee400b801609ec00986db0ddd004e005822504463602005c00b21e2002c0fc84af00322b0400988030802212404283c704522fea009c00b002612bc2e38b890e69006625788ee8027243c39788a303f2002c2dc84af0bde179c11282230026143486a887b10a6080424883dd21be141442c4013801643c445184f910d9002e0fc88a300160064280822703f2088c451800b003211142fa85e700261a5428586988027002c45181f9044e088c00c8445044a22cc00e8013026e0ab2009c6db00250076111886e803300642fa85e70e5e21b41e58695180a141429f401980260ce485b82250d6a3e744654013895e1cd2005c8a303f217bc2f382250bf2088c009887b0dee32fc77a8dbf1a820f740058251012e0ee4156870b0da21cb2005c00b003213d40774013895e17bc2f382250bf2088c86a873510f60ee437b85e7002600742c98ef502d236fc29d81b903ca027426b41f9895e21f447781f9001600742a5833b02f223545da815110cd0cee034833a8a97152c39a41f98a9623bc43881f9114617bc2f382250446222415586db21a9222643e833b07e20efc1c285e7001617e42d9842f0f7e1f143b787e1197a36540a486f7120e14542c5889b0a76374c444845f02f602740f2487183f2228c2f785e7044a17e41118b8921aa0ee446d8c430e16302c474887111c2237c1f885b31ae523a637f890691b717bc2fc88db18862e144744b898bde17e46218ce30e1642ea5c2c70b16cf1bfc60541f9895e23bc20581f90852232c19c87348b3b160c2ce40e181c216fc08b8cdc96c732e40be90109683334c6cc4b3d87fe2cf2595c585166d12462dc800b003208042488cc490f7100443d4ac18806200a2b6c5150b0e15b252fc23f1ea5293e0238f58922b22ec6a249138ca201ec2474373856200e4155436d86e60db41f447d18276014c39b46038c061f42480ce2d0fa123e628b80a491c70cfc71941b5801200140da48d18bb212a42cb48c98d7a34946e148c3873e1342460c3f10f7a1efc669876f197607040fa468f87da1a3a45fc5871ac922f62128eec916f105445b46638b6e198a45cc60f1b6112ee34584ba864f0fcc19348af9f6e3fca456c40f1f8122ae1f18fde8fff109452f4231881608c2355c6ab0ffd229e1f68f2c9143108448948078c1a201a44fc3991cc9225e0618f0e85df103c177488b8a2a16247f045ff8bfe171c445888d89ea1cd2445c89714de15dc44589fd0b6626fc76c897502fe22343fa85d0911b225c537888d126a222c4fe859b0b32334c3f28d990aa6417452848979ec217fa446c88b13fa17fc2d989bf0b32171c0708ebb1dfa148c531897514b210341f6839d205a1a3c0bd817d14de298428a84210e120f342b887351dda38e41bf488b914616cc4df888d14c60ff4445488d9146))) (q (q (ReplayFast.packedGroup 6 0x21b64368b1109ea1b82436cab912ae21b424a89ea90db2a2c42e46e1962e217458c890910da0fec66589eb0b662e8420b82bd1d9a2b5c1fa8ba71482170c2e787f70ff61dbc3a381f71af602d40a48d2105c219ec34882db0d9e1b843268fbd16112e8658b89571212332c4f585b315722e8443a8a4090db242458b8aff177a2efc26282cb10d92ef658b8bbd12112efe520884f199627aa5decaff1572102c66589eb07e210c43e287e10ba213c43dc4909962e255c42e8b110e6a2e9c520874b15723b3456b890913d6030435987730eba212c0954909962e255c5d38a4116221cd43a5890915711d2e2e185b10e952e9e6978ba190ba1cd45b18a6f1572338c4128fd515dd2e266788fb8970b01840dc4b6387f63442585c3931b0d2a2e213822f149f100c87143cb814a146447c84270795243e1e084c692130af41fd885d11223b74481c6c50ffe111a478c16501c63ec242ec85d09e60a5242ec8f115fe217452089a512ae2c4414a8903081a2c4483389eb0e5e109458c89091522030c84986830f7e1f0c3cd875d0d8a41b409582b501ee0c22484c425081a100c15e83e9061e24245778cf515ae006c3e1875d0d8a379c852836f14de0c3403b8fee921310341c88cb902fa1ef43d690709207290455c8101081a0eac21987c30eba04ac48180c31521240e83389eb075610cc3e1875d113b16e444e812a920310345b1485d92ae0a5458888f115fe217447fc49513d620946eb88e71522030c118868311f71cbc58c48f581e2178458548f18e660a523e8c147003117ce2dc85f2822f045c3e8473d822e1cf22eec1170bb923ae08b908e8007045c0014743822e1d0a39bc1170e6d1fb608b87ec8e73045c39c4741822e1d0239dc1170e75239620180ac91c3193439248d780f204b2462c079025d227605a8cc88beb01e42fa4295852a2c5a438c2bd084622f435b905f07d2346c372836f0e1521b67f69059151517be21385ee90d3103c77846b188160adc3588f86852b0a544d2877715fd218e2059046852b0a5458b486187763e5a41fc45909b90a564ab8295134a38a43fb87fb0ede1d7441280f7025a01dc537886115ae1af441f48618832334242ecd2f157120fe47989ea885f16cc4f54295962e0a5442e8a4115fe1cd420685c3134a217c54882bd0fa603dc1078cd30f7a006c41f8ad7085e0e4467a8aee90bf0fbc6b884f5162121764ab8a4115fe2ae42e18e99107f0fc41f689eb0c3e2b5a14acb17107e29043988294909703dc418429592ae269414a8b189093170c4f58f17152120fe41f895686c309841b04295909229bc03b8e29075a193c3fd87970e8e0b3414a86cd1522095434e84469093170c20b8e290fea334c6ba8aef108709841da836186c203dc6d4483f934a290455c87e78ef2366220fc5831c2d02b62dc8b29040200f420f8849015a08623c1c22710d91cfe20a83b5098d1a1e3438d748aa343cc34180c91cce0f5c80f906c8883092c72d8a4e887f439c5f4443d9d2e3d8a08bc441104a154448081170aee1cfc2c088f5087a23ac220843f0246231424a84f111fd154622084271e3e11047b081170ae6238448085810b0610f421f885f10ba2184431839308123abc27e883e822f10f4478843f07e224042a885c1022e10f42208427122e242438488e51bea3ca23bbc3ab10e11cfe4218441888222722d2c4210e12245a21ec441113a10f44808f93171210f46eb817b1f2610fc48085b3121217043f3443d920221a42c18441120210fc2a885c11212212c2e887f70fba10f43c14551887e24042d9855088871c241644441887e24042d9890f120215dc21f89010b66170c22089090a2a1cfc3fb85730b0223ec41a8f631205110621f89010b8616cc22084430b4a1ddc0a48d7b11ae05bc5c24b9f87e240ba381c4210e061cb2374c51b0dd121fe38488bc8797116422d804f0fd60f2c7fc8fb8892b102c83340af815e006221fc43f1201084e0d48212887f10fc43f40e581aa039400c447188e215aa21fc43f092a2e262bb8908892b2e142b98b891e12115424a819d032600645c7c5150b7a16b40578ef49713160447d44959e1205a46df861b1ba239f424a81e4970b160c4344b2782ce19547678449033a021c0f249198b7a145448c4ac18dd60d22488c0b51ced10fe08b843f122113ae2c48dc089231c24275867e887f124421f85b10f073d84481443f892221fc21f890f113910fe3c18117084e375c39a843f0abe3eb23c1c429121e1e0a21fc90f113a10fc611846b09d913ae27585709233162429c449189222422421d0f11085245e39686b50e69245645e8734921f110c22085c31c25242e1cf8432892321fc24881171216240c2d889109217045c48885c10aa1241e0c8819b0891043e10a810f02120062248c4911db2045c4464905883208ba248c49110d123be0878f1c892312440bf88ef11391fae3f580a48aa3110c2208e128923240443f84910aa21e0e44e88f311e11546480843f088617043c185508fd7146414447838fd61dae3e38f7c892310fc22185c10aa21fac3b5878309221f9c2d7887f041a101c4788dc70292073c1c284c69203045c48848fd83f236d247bc41f0bdd23ce1fe84190bdd212e44e8359109523be0bd8dd691d3095c1af4117822e1ccc47848d982920d2221ec43d0882) (ReplayFast.packedGroup 6 0x232e0cf88ca93e327c44438a4a9c031834841483b8b0620ea6f8c0370b8e1cc46b24deb8baa26fa2aec55d09ca22626d0cd9d177d35266d08d490c7a37c2036c03707f601b47704de1814201946ea850f0e523d326eec23d1d0115c62b88dd51ed20ac431a81989ba3145479f8dad014102ce15f80b29b5b01840328e7c9b5300d4002823d0fe20b9487289f49af311ac2b78fe11ae71ca487d45719a5a35ca173c7290ae1051e17282e7047608fc1f385fb0a36051a6b9c1990c6e0ac2440c8071be506661588199055101b6440806d0b123d845524d09855a3e446a4406d80da2206398803690a3220429c406d80da00dc2e383fb0782359428a843707760ed42788fe11b82367c0a188511a1234f481e823d012a0ab432d85f890a30eec1da83c107f638246e28697035e4384150885115ba366a0d7cdc501da06ba6b2cf610a1d34f610b81a305111ad628e85fb0d6901b601b873100d9342651f8fe080db00dc1e083b5077610dc68483fb0a2a16f47c48d9d1a1a080410186e3011a01b4869903d07d217e416c865b055934363f88d2d21d934266658aa499d7348469e82e2967f422417341afa14206ba568c61513e92ab66b4853a954b171c2874a9b864200720dbc1b716462cc40e58b3694bf382401b44578082115c4fa4a2b8bbe382a508ca111f8e2a92339c417057a0fec69086e70ce61a4a4face5505c9275e11d8ff519f5273e2d889a08c1334b476b8e9304e23b8c30449698dce0b9c4afc6ad0d2520ee4b4887512bd1b9e173861905c11ad637383e88a7f16c455b451b8a361b9c81e801c88a706942fd836c880f0f1c5d143318622054419843e58d3a4322184c16f1f4901b628a856900da35aa01bc037046701a46c541a9864a0b2c6eb855f0352308c1228e0117da1e1411942b98b02279213bc5b313c10666309865e806f00dc27d8d8a806f00dc4a78d8b09ea0c2401b845303320a342e887f710761dbc51a8ab3057a00dc2298d8b0d6a192436c82b914be22f42128e8f1f9e0fac38285f91a3609dc07b823f1e760b9420880b503ee275a184c03708a606646c584f5220a170c2b9828d0b9e0c243fa82bd0d72334c2128fcf1a7e03dc8308e7c861316045158aad0b8620ec2e740379b1600dc3248c010b16340201bc0370b02254201bcd8b0c921ad42b98453033213d41468d01006e0af445e84251a7e1b6c380870506123f8c73e853f01ee04747b3819308ba024440b8a38806f114c0cc8d8b0c9213d41468407016a15cc36c86db07ca3eb438087050a7e0b9401b8d57047e03dc2738f69078a2cfc7b388171a1a27da203c58119d6273a01bd0e105ca355c30e823f189600da1f2c3dd07ca101c17380b50b02273e4e783ed102a27d41348d71136106666c586b51f7220943248a9b15a2162c0cc4ad19a12157c6eb4a9b9b16209432485730333139c73e81991a01273e2c08ad1139e125454d4d3d807e1c72258c455096134ee01d8d0a9a4b1c5c29d4d1d87e224aa022c03b008a0792661ccc301ae006242dc2bd10b534462068de49a1b1b6c5fc4d09878e0d4c6084c3f88060802236c1ad0921114e20185bd1f1234241ed858b1e1205a46df869108a6081406981931ad639f46d8846d187d34262e3861f0e6a1924680c3c7131f2fec1a9c353131d20ee3fa8cd31b3228d21a9c353107533de0d681a50031333611d8ccc90770eac1cf8984870720ec1c1498f86a6263c1d28abe8d231a447844c3f8806059c32a8c3e92333bec6d789188d233a546df4383862e0e0a345c6910d160072661ccc3003133c625482ac99bb1744788812e998717ec68a46fd857a100c37e4cbb87da42a2632c8010f8e37920c9c19d032530fe1028bbf81a62efa61ec3e51f6e17ea60cc3971cf52fc67498ee31131297e15e84250d6e22f433f87010e0a3f8c1138a5f0a7d064e0c9801897c7064c0ac81e697bb16445ee4bdf8bf60fa25eec0190d2a3ba25ebc2e105ca18347294bc79c760cea5e2c64d0b0a400c03c88c50992123a3c9c7410f251c661f88718977f038c00c4bbd8d06133a5dbc17b114d15867a684f10ac12e9e41e8f1a85ab030c34182d4974301e45a9490980ee0e840e84903865e1c9a47ac8d1214d217e15f8ed090bb1a5c5db46818c961a0436748498d3e19f436547f3857a240a372c36f0dca3e52370c18f042d1ac6358872f0d6213cc4ab87f313d61b845488b19017e23d458847f390ba3b6457f885d0d623b9456b8b190dc22a441cf84330f861d1c27c84f316122c4434190028d632c5c4ab86e115221ac44f585b30fe6212407b885e8d63217476c86b090bf209452046b1962e2bfc39a86e115221ac4697885e8d631b8454886b110bf217c52046b195721b84548885d19c6375c412806915de05ec07b8ad707261ac482888a691ff42cc09746e18dc21ccc57f88ff10ba1b846a089eb12ae2424833879d081a03dc7e28a4091ff2bfc4ab885d0dc22ae447f89eb0816419c48448ff91fe2904080840b1dca350c56b80b507da04ac7f2843091ff23fc484c4f3162121b61fa81f68dc31b843988b170dc22bfc43690251482170c20682bd0fa603dc1078cd30f7a1fd4484909f13d5242652085c311263d8c588486d962e255c57f8ab910da29042e1890913d60fc474c490992ae2c5c57f8ab910da29043a58ccb1621)) (q (ReplayFast.packedGroup 6 0x1f66ab861d0a75016e24e805b02660ff420d867f0e5a187c03e413389c21df203ec5bd21d236743be86c321a628fa02dc49d06b20a2c394869d00b6199c28a85b1093a13a427284a3054201f453281ad034a2a6c345813313fa0fec06d89690bf6447409c407d82f615a433385b11b8a373c03e868b050e27f203ec5d10ff21da43fa8cd30b62260c50889f100fa2fe41c281d0867b176c5d2428b893a016c33f8bf10cce106c2d8833d0a520f2414588cf08760fec7104529867e25ac4f98e1714a50cfe6f58974867b0cfc02d86670b62127433f8bf10a2a0cf47ce8c01026a139c27185ad0a52205c4fb89711c2e2972124c6f502ee092219fc49d00b619fc5f886670ba21fd46698983153627c419ec3f90a2a106c21d82871802360409a855d1aae0cfc19e8f6b0a79016e24e835900b509d611d80db04ea2b444eb405b893a14542d88c010aba2a943ab805b0e521a2c2b8c9670abf288c0a3c5d5137104ce2e887fb0e8e1fdc3b788c7058e28044d585d512c1016e24e8757154a1454600855d04f617443fc8745083619fc39686f90e0a157c2b883850872190c4078133026a044c2718f6900b616b42908529028e200c40b87230e4a18045978bfd089e2cbc5da81bd1791051e172823d028d203e1c2872d0df217443fc87450fee1f742d88f6b09de3e74259880f0fe204e40088005016a05e4265844d201614f2321c5e117b204cc27185ad0a52190a2b8c41b0cfe15c4689841b17b115c609a857097b31cb47ce880f0fe2299c09c4b9f8d0625e2596c683141d2ab63418a82954b106c6688a9b9306272c2ea8aa094cb106c384867f14960ebc71e8a5f8d7e405251fc4c11c8125f62c1858112f91a2e209868a941b0e946bf49b78d3a09ba48dcfa70255231e5068e67136d06fe5758e171479007e0df801e918310445cf46ab8d56373245cc5b3118122ce2018da086630fd4198446d8b5611b2248c5ab0921222620a8888900718344014883806e1ac23c1c2bd17b10cde6fb82bd082e0fec19b4763870e3cba35ac40d205918f61cc88828b3b0fbc2ce42e387220b8a304c46b11161624033800b118e15a22a5ca351c2e2b8a295c8010f8e218a261d10d0b86173c3fa8cd3133212966ba8ae280071d8c00144a389ca375221bcafb129e2a1c21b8af8893b171c0eac5a503a910de06188c48833399c7378a7a85c70fc483f42c78d061b2a137c7f71fd21fea11fc4c3058d07561198d0080bf0af41374037806e10dc02f41a99a5a08fc2b5405f806e1cc402f408b8c6e15a2036c1a9050d017e01b82e300be01b41fd841b0a2a42347b082a1126a10ec2c58515006e0fec1de8aa51116370404581d50f9635a4840408b850e022c04981d70d6a436a105c0f702f6082a173c88b0a1d0b8e02f82e31c7200dc5f8867f0e1218f480a8dd485c7017c17182e70b12199c053828685cf0b8c01b841b07f610ec28a805f00da300424e888b1b820dac38283c909e2187c17382871b0236b486e42e79e960ba43e542e380be01b42e3891b0b0630042c48d648543182471c867f0c7a40541734299a1a62f7a11fcd2d0a55017e7b0803707f63aac02f41a39aae3e34171405f80be00dc04ac3fb1dc1017e0d1803707f608fc150809500be1e0a04ac23f012a00dc1e081a30b8e0a6420c84ab1af110660468f3d1a8a147425284ab116614da14cd0691bc108fe01b83c1034608fc51f8298847f08fc14cc88b154908fe55285c708d608fc14c829d1b3e01ac684906f0b1220e211fc03707762a9423585c70a2a16242b488b30e5241bc25f8419055a08fc2fc4419894622e429a40958b8e025401b83c10346371411e8a65000a2a942358d791a9233c20d1cf23006e10641fd81a30875146e11e83551b520aa20d1ca5f006e106469e803707f6297c20c821703463edc28d854b047a377420c8355154a0fa4156865b1c9e405a275c51509d5146e01b8419042e068c61e82c10776171c1aa851b012b0254287451b847a00dc20c83fb055a3af4552865b0bf2146c27548cf879218245fc428197ee0a045f648a38326436a41dc61506991e0e07a8da505c11c7631884688d1737542b4817b0ae60b5a190c3c10561099615e8d172156099454d833884df09b413783e8834f0af485582bd1a2e098c0d383211985115e1fd8edd0fe5020e135826d01050c7e15e83fb19d509be18f826f0f0501b601b806d086f105c15e83fb212a20c46f386c50fe604843808705088e37dc14c8f531a961a2c1f490170012368438e406d806e0fec0368e151f2610dc86c84e91be2106c44c8d0f21a6355444544379be201b42c8803707f622cc6bc841b0876343c0ea83678a2a21446e0406d9be213ec0364337866e0b820d4d0dd1b0101b6036836709d206a433f8ed683530d9c274867f006e0fec770806d079200dc21b836709d237c427881a91c0a222c44c83fb147e34f41228d8108ae05dc55641a986ce13a401b88991be211ac23a806d114634f410b811b0046157c4ba858303522fda1b3cdf100da00dc1fd841b087620ec3048367111520ee01b83fb083610ec0368df11076382470288cf1c0a13c45968d789c0b12ac2548286965b0f2459690e10c3e06ba41dce090bfe20ec2c48c0094971c2445b48a389d237c433f8a3f1115067e0cf88a2916711ac2d388b31ed5) (ReplayFast.packedGroup 6 0x1c06380873d0af2157a39ec5b10af2044454d47019c521fdc3b785b113d639bc56b459d8ff21d143fd87470c9e340c6f190f685870b0c2ce46e78f5a227a345d0e912ad1a260a484c28cdf09841864603880623da25bcc5f18ba318c5a6860308c903fe0c084b681f7171c095812f18c203fc07d8597092e1284468874318be317463187d70f99190e0e589c48bb7176c49e44c38af2409a19bc3370ff507ce11d89d703e60d2a20fc5b1083e2bba19ac6eb0c79071608a83351cb904462098e78803f0fc42d985c3081a07142e684d1003e0b5a02dc11100b6268225bc077072a074202dc05b1a5e044451e85c3022238a43fa8cd31aea016c84a8aea89672a3c56a8a6d045a10fa221cac30d7a2762169c9b31cde2872113c6831605072e061846d1719044602d8d2f022106b64918e6f126d061e1f790f307ae06b2088c1110396259a088c1cb044e04442d885c30b9e1fec3a3875d0fee1f743cd803700b626a45cf909508863a0c48f8865132a030c7e3818703060b4c26784cd025e400c25b80330e79110e01b89788223072c088868b0b62170c2e788010f8e266484989788223170c345805b02220bf2113c05b10fe1cc42e181cb044e16c42e7899910021f1c4bc83ef1e522652113c05b117a1c1438086b710fe1cc421282bd044e3f8c66683c70d110bf617e897887cb0fbc6b842fd8b62173c3fb8c5b12b9072e17e81cb0eee28d20e5c2fd039600dc3988a450bc22cb460242fd839600dc2d8805b0b860bf42e787f51002334c3e38d750966130c22186430b62170c2e787fb0e8e1d743fb87dd0b8e0f92321d0950eee2a02261c5c31aea016c43f84c3081a006c849806914f112ce2e185b105fa173c3fd87470eba1fdc3ee81cb00b6171c39884b307ca016c0e58037212a170c2d885cf0fea334c6ba8a8289671cc4221c5b10b86173c84a844285fb170c2d885cf0fea334c6ba81cb006e016c25990950b86252c20682fc8967170c2d885cf0fea334c6ba87fb0e8e016c398895b0c861a0c212894d1d06210c49a43e581861a0c267812b0d9612cc1f2459d883a364217ec9390b3a252a0e5c77705fa072c51a44a590fe1cd2112c41d08060af406f8d070dce358411382252081072e2d885c3112a1e7c2e187f519a635d440087c70396424c3458a8283970bf43cf85c30395111620182bd01be3e242228d070dce3a14349866f2149072e3fa8cd3094907161f881cb11723cd43b681c51b19072e65e83f11172072c79a468da1262702344c05b057a109435b88bd0fa60c143828fdb131e0af43468ccd0d1217e445e42fd85fa016c088c61f02211e7e84a805a866f1d1c741413f8d063a0a088c417098e14542de87230b5a3b2c08884e1060d04ce1fe82bd01be0cdc42d8445026619cc7d8813f047a044437147799c9a1cfc15e81328e470ff473b8d9d08910cde06f83368cf339bc7338a7e88871fd46698d7515e50bf602d82fd13723aa4507883d1ccd0db621e8a0e85fb140c2d882fd0d160db44e289ef0cfe11b42c1869d0cf10db620f89dc85fb016c34582fd0b8616c42c18e17087a2a0a17ec5c30b6217542c185cd0fee1dbc7338a7f0cfe110c52583f905fa0db2345cea900b517562e18f8e8a3f0ebc667449d87ee0324341849d0f3e3ae2251c4b30ef912762d887e10f763b0a236c68313dd06b673380c90a3d04ce1fe80df088a43bc7d8405b80b62adc0d689cf035a04cc24e880b051a23cc163c59922261de44d141ad80b62684099805b093a0b1c2c1895513c6106c2e887f90ed228f470480f7042e3c8c789817b035a2baa163c58300b604cc01b8955151e17443fb876f1e0a27a2145c7d50fd904ce02d8ab7093a0d6402d8133139e444c2cc85af093a0a341fe8e771b8e1df42c1861f1b3a052456a84491ab611b45754133893a0d6402d8a3d00b626842c185c31c2e237402d8aeb093a016c0bd87090cfe04cc57589e905923e3c56a405b80b60a2c16384a30baa030c4c18abd0d062af42d885c70b0638a478987f70cf203dc3ee869d099e12cc83745d5858e016c4a044a3858e016c01b8a76858f16c424e805b05161a2c43a80370e46203c16388f309450b1e06185b110ea174478980f71c121fec3a3875d018629142ea8b2d058e11ac4db480f893a016c145868b0e4600dc2f080f1101e160c4d4866512b9203e06185b110ea174478987f70ff603dc3b787471e0a26e44f7841b042a36ac16386831f920bc45c847238b621a2c43a803712f2283c20d8e290b061fec3fc875d0ed21c8c41280f7042e3c8c095817b150606b605a839903591c8e79889c48d1700dc76a85b10c86256c48f86650b0624ac33c869d0cfe253470b88f3125d190e01b893c8c3b16c42e787fb0eba030c48d45db8ba21fdc3b7855c8bab030c4b388c514711576733892a8a53030c52644a38b06259a150c5b10349016e27e805b05171cc424e41ad99de3ec20d2c9831c2e2aaa09ac5810b06258a03ec95d074a275202dc5b1093a016c2b9897d00fa04345f881a502f60d6409a41a59ad639f439484e71f39043628a8709021a19fa03ec49d06b201f402d41358b02160c4b18fc7132101f62b9849d12fa01f43948515021b13942b4407d8a2a106c33f8d0d08361cb438287010cfe1d5c7ce810d0226139c09a8e7d001601f41568dbd1a49))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc3fa87ad00da01f454d89cb1eca328c1e783d10292227c0a58aaa80fb1cc42d88001024e220c2bc85c10b961fe43a287690fea1eb4036842700b603ec03e813306aa053c4ee859d0c7a103c44f89bf0dd60c3c420414f95e6060407f839903a229d403883bb1d4104ce1fd8fa3035a0b0437a86f309ad01f639885b1024e220c2bc85c10b961fdc3fa87ad026601f44ea89dd03021bfc434407d8b62049c44185790b82172c3fd87470fb21d74213807d13aa16743508bc51bd627941da8c61092e234425584a1096d03ee39885b10002049c44185790b82172c3fd875d0fee1dbc3fa87ad00da109c02d80c11eca328c1e783d1029203ec0a583550256337407b8077042a053c44f8a60829f0fec1dd823b0541052e1fd834c81f716c409388830af217042e587f70ede3d941e883cf1946052c0a786b301821fec3ae87f50f5a15c4469859d113e337452c8ac7038e0ed407d434d869a0ebc70841ad87f60d341d78df880db000403685b1024e09bc2bc85c10b961fe43b487f519a628d40d68faf02fe3ccc55980f71b161b147808069159e2424531426f80b61ac2036c731024e016c358806d06da291459685b10af217042e587fb0e8e1fdc3ee87f50fca106c365869d0e5a1be450780c3099e09bc2d184610a9d0db62d885790b82172c3fb879b0ede1fd43f28cd3024e3ebc73c817f1e660f5c1e780f71eca0db43628de70df2155c23084ef1ed613041c183fd1fb10e0e2f0812701e2190a1b6cabd05aa29da0d2c0771ff901b6036861f00da0fec02d81a505d30af442d86c51bce1b9422341a58e6216c409388830af217042e587f90ed21fd4669841b034a29142ce89fd0e7e08960d9888f1451069609388830af23ebc0bf8aa1034a242439f8a5080db049c3988883083601b466882250a3e1fca112c5b10af217042e587f70ede1fd466982251f5e39e44e583cf1ec908964fe859d148901b609385b1110615e42e085cb0fea334c2af8faf1e66212c54d400180da08cc00041ad8b62152a036c00100da06b430f82250af2016c2ed83f9083639844128dd71f6e042472681b5168e3efc05882e8844b016c1ac8956835b000403681ad0c3e089219fc41b06c108962bc805b0e6217842ed85b10af217042e687f519a6171c1b6817f1f4208940d98af309fa2ab42cb8be4844b0cfc2d885790b8217343fd87470fee1dbc11283831cce27bc2368e83137d0cfe2d881110af217042e687f70ede0cfc4e5436d86da26e21c1c5b11cf20f3c2bc85c10b9a1fe43a287f70ede2a544e28a4703ea193c1d6814915821c9a19fce6714ed06b6000806d00b6187c52085c3152210f44f54001867e01b40d680011b150cfe03681ad0002140c4a7430b88c2155a112c11906150006479805b044a255c2d885c10af217343fc87450ed21fec3a387f50fca334c497817f02223ccc398895b1daa1c044a48de70df23a0c1d290f70aae0744323864d000108961fe805b0e621784112833f0e6215e42d885c7070610643418b2d022229da20ccc2d09fa165a1c1c5b1148a044455e433f9b2e1b1408c83071d961c8a112c05b044a170c52042258b0616c42e68731083616c45208b191c2e2bbc2ce873f14dd06b603685b100b608944ab85c10af217343fb876f0aba06b2112d0f104490c4e3418e68844b01b402d822506250c2e130830a862716c457f85c10af217343fb876f08322782112c06d0b62016c39882250af217042e687fb0e8e1fdc3b787f519a611140888e171e6603dc33c89cb061604cc4ee89c513aa09842368e83067d08962d88a410b863d8c3fb876f0cf227aa087c34d021d04ce3b7857080db0894099806d04650a8618982a880db187c02d82a107063fb402d82a10e620e0c1aa841b07fe01b41dd823b0a36366c403869311020ba67da8fb880db24d420d82e91f6e01b2174c3ff1d7a3d2c174866087071af44ab42a186b23aa41c182a11452060402d81b317910e0e1ac805b083e2902099c2250b62016c0998383080619cc2bc90e91296385c2f7892c8ce71a2c1c1c7bb15fd04ce11283830d5e19cc0998fed0d7b24bc2bc85b11c2e2532099c731026519ce35787d31cc21cc42d885c10af217343fb876f0fea334c2228e791c2e3ccc1e780f70ce602d40fb89dc8d5f016c3e64383844a016c357838321d21cf2357c05b044a0e0c3e9805b07060a841ac84448ae32b6c35e89ee888b15e42b842a18b6215e408882a08707255c20f835914810896222823304490d3611d8382821f0ffc7d182bf08420c5c81e810f069a1bcc37a8bcf04a21abc7dc410f82ee058c0d0810e87070ffc7d182bf08420c5c81e8247048a09440d08fb9070608523bcc111146916761d6859c8e0316c43ea44459c9a08962d8805b0e02203c3bc894f044a11123bcc7790106255c07b85c10af217343fa8cd31e663fb4497480f8e02016c40787bb0f99203e38083fb10b637dc1b18de68f9b3aa44ab473d8b6223cc40747018b62016c380873d15fe43a449f81110c0624b239ec73d0b6223cc02d87cd101f24bc3eac11112811f364ab873d81be39da380c05b0e021cf43e687d38b6217042bc85cd0fee1dbc4a486bd12551f3638085790b6217042e687f706b21dbc2d889e11cde2b3a3ddc5b10f3f17042bc85cd0fee1dbc56786bd13c11cf64ab835915fd) (q (ReplayFast.packedGroup 6 0x1eb43e44341812e04e219ac48b00a205aa189c3ef0d063bfc3cd87bf05ef0e7c6c3416b8e763d120adc15b02d6006217ac5f90dd10afe15f8ea285a71d0c2ee42bb896a1a7c33e82bb0cd908c61c988c084531c9c2a38720843f000c0ab4217843e08843db41a1848a00620c3c187071e354a0c3c96d07362612056c9a70e5e02b206ece83068203720c1c41702323a1a0b8ccfd0a6502b64d38733015902de060812b19821aca056c9a1135226644d380b70842140448f817112ce060c4bc8b9f030e030c4ae80ad0432100407b898d073e1d7a0c1c18313061254472895c830717cc67a895d131a42f482b41719352140448f89a1084205c44bc8b9f07de030c84982310f7e1f0c4c1879b0eba1d1c36282d502563a0c15a80f70cde25d20b8c501123e26844d4840d20ce25742018183130604040b886b10b8a353c2a441718202100c20684210cfe1c2434e81a11cd6411421983ed12ea0e144c683171abe38f40b8826708a506863de87c319a61d1c10486cd02f619342c6899c8307108415e8cf50d8a379c84a898d06de1ac41f6830d0b8a228205bc9a91332140405b40bd93ea0f9c41d40b7932a10244d0891f20ce257405b8967084e086410b839301ee239c3af80c312f102de48f89a1132a102405b8979173e0fbc061904704621ef43df87c313061eb43cd875d0d8a379c21282d502561be415a83d901ee0e4c186825506b502de4ca84091342247c833895d10ca06844c18101072610cc3af9039069e1ef43df87c3016a02f405b8d6d0b3e334c3d1874704120bdc34086a103061d043a187ed0df60c5436e85dd0a4626320d0c4030b72265420481bf03421eb43628de71b261be41c9843311561f0c07b81210eba04ac05a82050a1a391a0f9c17b0e1215b20dfc40310b5068615e87590f7a206c7bd8cbb086625d44c68385047633ec7a980b50cf604bc36780710c8a3e5a0a7cbbf1a8504ce0d08e6e81ff166c3a6407d8266000402d85c700fa0a542bc80ff15d62bec1c8862281ff0a8430f85c700b601f414a8579054204cc000828d03a21fdc3fc876f0ed21d14575895513d203fc0fc8a6d077607ca03ec07d0c3e0a8203ec00100b606fc588814f051a074440087c70fea1eb403e8afa829f0004099828d037e016c58885c1029e2b7a0dfc359051a016c0008133045215e40df422995ce160c70b82288543000415082d300b61ac40998afb15aa2bac163c311058d0b4e17a88f300b60a84358813300022b5451e8c1f15d50b1e2048cbb0dce1ef2145c28b0b36385a150d0f1054204cc02d81b300022c442e08579147a05fc19a8afb0b7a1cc46fe8dc70bc205245ea886b1ab62baa150c1330002016c1468b110af207443fb876f05a6385c22141338266187c1a682c70002016c2e3835f0d621cd457d838315f615e42e088bd0df20c4c0a784330b360a843de43838af237d456a806d156d0d7e163810902650d3616388f302650b1e099861f058d0c4e1d283ab15950b1e099800100b60b1c588834d00b600040998b1106260b1e588835f222605fc2cd85790b820e0c40582c70a7e17446f387f507a71be43a643838b5e0ff439f8dfd09650d7e0e887f519a628f40888f3301ee0d7a1b6c3b5067d0d7e1fe873f156e020c259434da226443419ac68f15a904ce146805b000204cc58885c1029e2bea189c1d10fea334c51e89bd15f5053e2c1814e82670a34000805b162207443fb831305ea27a43b7813306b207e2189c28d00b6000458882f5075e0fe40008a3d0222365c55b42f5851a016c0008b1103a21fdc3b782f51cde2b5217ac00113d107ce19a81f285431f947c285528517104437f8c8a84530d6451d41f9951e3c144aa41a182a2408a084c8ef103e042411488fd03f20f7c06c8449034238aa137c39106bd07462e08e0680031ddc000414f829e17320b1c3130879053e3b5880081f7140c39a407d8812237c794406d8816006a000c07d000201b42c185c70e6a17443fd875d024e13ec21b406d80da23cc0368d2f00021cc4036807d01f617042d885790b961fdc09380f10bc209bc0a787f90ed21fec3a3876f0fea1f943d684270b8e07440b1869d0c8603047b283d3079e0f44145889f0d9a049c84c84e50a1e05ec23a81a5148e0eec31685570e262e62145c7f70ede1fd43d18f65079e0bd453b426f9e2e072a0b1c00100da01f439880fb0b8216c42bc85cb0fee053c2f0812701e2171c0b184750a1d058e7dc86f90e6217042d885790b9607443fc87450ed21fec3a387f50fca1eb40b18a83030203fc1cc863d0aa6155c87b835f0a261894300821d187620a4424828a82c73ee437c87310b8216c42bc85cb0fee1dbc0e887f90e8a0ebc0b1826f0c8603046518b9b038e33720b1c3f91f463ee439881630dea09443218677018224cc5ce4163875e0c5c1fc83492042058c3a9426f8d921c7c32186eb11b2328a0e8c61d1529053e2f0812701e21dbc2d886790c8503ee093826e80fb01f4000806d00b6171c39a85b1024e220c2bc85c10b961fe43a287690fea1eb421385c701f6100c4388069122e1be43018355078e0d4c5598127110615e487b864503a2053c57141d1957e060407f81d114aa01c4158414f830221a207dc0690b62049c3cf888280fb01b47f6806d11e616c40008127110615e42e085cb0fee) (ReplayFast.packedGroup 6 0x2572145c1d50002044402c84f7048339c44b387f519a63ebc48f41d18222000402c8967132a06967d08cd30fea39c2088c00102be075402c857907f20744209817f0222166c64586f90516105418b83af034a406c1208e9e8517074408885b30c3e0a2c4ee41d18e620742120c6f3095d074620d81d1075e29141fc8cd1048627f41d68c1283a31504112415f8002075402c81d10482266430f840b0b8215dc0af895c84830c24120835f137a334c3fa8f7286bf15e42e0840b02be26e2184c24104ee1de2120cccb00f9074600081d500b2187c0e889990816335c21887c50fc225742d98d9483a3187c0e885b3054209dc4e28413046f09044de41d18222074440087c7220228d20d2c149082617042a0811102fe166c35d8c8b070a1be471e82371abd0006119873104660d7c0d28dc900020c2427b8882834b0d7c0d284c50bc22c64548842f8d063012000c4c50001069602c81d504660d7c520844516222a4435884b3085e0ef420985c313d606942e685730f720264672444586be1112259cebb0d61111618483d389ee1ac21e7c03710aa0e5e3b7892b1cce24f21afc2331b9211120d2c7f70ede1fd466983f715ee07d405a81a4869f21d44954349872e27f21a3c08f06bd0c8e4978a0f096e26e2000c00113490c2603e899e85b7160427e8a06854316cc4dc41d5815e2a820d2c14903a9059e18b840102ce3b3c483831c815f06946e480ae852b193c741867b062e0d3c37c871f0dd60d1c08a824704a107561de83f9041a083c0bd80f703c60c74043808f07ce34545b240af834a01640ea8573142a2acc2bb858115722ad420688db15560e4c0578879139502be28a83090caa2c9c2de8523193600dc3c485ad08aa02ba10fc02b043d075602c81a5142a170c559840d1eee057c4e541a5954201641198983034a13dc03e41a583aa260c50a8295054200dc259888302fe0b6c20a8cd10ba21fe43b48941034a294216dc17f0966171c0d98bd1056b13c42cb42a18646260a14ac7fd130628542e183f90b8e160c2918175016a3d8414a817f05162aac18b83af11120d24708901b056a1bcc11582a10b3638a43fa83d3095d0a862e185cd1cf21fdc1e7879b059e29da145c17f0b060a2a0eac07d13050166878805903aa0a8416d8a991f262a7426c89c70b6636543fc87450aee133c5b18a4919c61cc454b8a9f0dfe143226cc1d500b20a8416d8ed915310b6e7fb8ab28543075402c82a109ee0d6416d44a190661c92191c94114ee2e9c4e542db92f6000455740a58bd641ea02cd0f100b2075415084cf006e02944a2895716c624c46718dd70e62250c0bd894702ef15dc0bb40a5899e0a8402c81d51516220c2e084a1159e2d8c67188251bae03dc0c780a50b6624142e78eb50fea1fec038875d025602d4060816d05b62b0c1758a5685b7109c25c83cb0b7623e402484dd06460b6a177c6ff05de1362267c05912920164267882501ee27546ef8a7e814b274c4e689bb0aee0292267c2a100b2075476c8ace894301640ea8731159d0a8602c894900b22634267805903aa0a844418037084e171c03e85790a361fec3a384a115b6167452c851f0cf61b3c32684f115a5147e84b84f10b2e41545d08ad28a37370c4ea45138b8e2232150c51b19960a82267c059129201644c6851300fa01642e38f61052a17042bc84ce8a27075402c85130a3723cc4c3451380b20a843f7805903aa2b3a267c9d51e3229fa1b9c2b106e638da058c825084e3efc05884351f710bae37f82ee80b301642138d0f0465029632780a4835b137422c825080b343c402c41778c9e052a02cc23300b2133a0a5c6ff072e23a43da8724814b1bfc1cb82ef1d590166412811b1bae02940a5817700b10296052842719a2375c01b806905d60d54412897509d22e2414340a5806e01f425c80a500fa109c2dd88ae814b052c05281ac8a1b0e5c74d40a58a4e0292267c2330a1a133c48f450d904a187c07b850d12f2377c4ae450d8466133e72684cf00fa20946eb81b50fd5133e7b0807c85df1eb43d18397115a0bbc42944b796de3c6a0ead0f103a912d656a8001131912ce2c1857712fd114e2958e7083ab07542298aa083ab114c0ea88830966100c65f8e7110021f1c21983ab131912ce2e0840b0aee057c4ea41d588a610a42e38dbb1cd61ef43e287e50fc207542138c431bae245c358817b0df217042bb905b1b29075622984291b7639ac3e287e10b8e39c40ea86b0894313d403e44978aee1ac224ac0351b6511b62bb815e88c33d843584453885208ca222cf6100b5071677a81690389110e2dd87da81a318140ae80d0886f023c0ee87d08847002400281b8883f2ee45d981c316450dbe505836f143d106627e866687af06d434b4179800a05e21cdc1931e190c760f180970ce9073e39c88270de1042e0858f2682bb0c740ae8e2a81ff05440e780ff0265036e04c80da871f1e443784243875e0c5c12186611e8e18d445b40ff81fe1d9a1c1cd750d0e356c3bd870f0f520cc21b7c22d13f10d062bd88e0858315ec32e408188ea0202044c5b501110a462c581e480630af40184113822600620e2c90703c506562da8718822b0b0414840db8b2a07b2018ce5d0062108c08a818f032a071406d834086bf021c00c435b809e1cb21a7c4211abe38f452f872c869b))) (q (q (ReplayFast.packedGroup 6 0x11c0b482790b6206743588a410b86103456b839f0d6a13440bd857311761ee20cec279033a16c413442438b82090a134c3ef04d10a0e2058a1484f3144c5888513008e37fc56a42698aee1a6a121c5771185076e511822d13f905562c58dbf1e12073422d8daf097a0e6a001c00302a9067602380b11bfe288a0c8cc3317dd05760ed8c7e82af06440ae4053816226e2025c0b1008e014c02581570b66144c0ce8a0512762a1453d85c30699067605880530096055c51a85c31e2e253a0abc9e1009702c4029804702ae16cc1f8819d109e090c232846f0ede1efc3fb8e6b009628044ff8cbb04d2173a025c5b3109e02c4023804b073e288a134ca030b824254358424382ae067402980b1008e09a412185c108c1090e4278047140216cc12185ce84d3213c2d987750096331c204839f142e075478b9095056906760ab884f033908be0238948833b02c4029892e82af02c4029804702ae03c40ce822f04d20fbc6b889e884d3270435189c2845f11945c3415780a6011c0ab840d04d227041f6822f086109a6849822f8f8a1f8418c85d082af02c402389ad0486055c2e8419d80a624aa0cbc04714fd048e22e853680a7140c27b812300a6065c0ce8a8683b3400c32684c90916153423185dd0e3d06762e1843d15f5065e02989e082c70674238413b99ce1ed41a4412380a602c44d78a050b66048c09d8a2d0fc6058a09dcf61145d048e058805309ee048a029c13b00a613dc42785c3008e065c4e189c1045e3d8a0cbc5c321261f143f08f6309fa09a20abc0b10aee3d844da413b8162291402984f70276055c05882da82af154405884fd0b0228da09dc0b10b0213f44d8405382760a3402980470162065c0ec413b8276055c11785d082af014c2d9811b808e2752029c5c303763c2c2f685cd0fee20043b787c72126046c029413b81620a84058813b048602c409d81571efe3d8452041578162090c7b085cd0b8226d209dc0471445014e02980470d1a22a465e846f005604ec0ab80ab0005058e5028a33145a03240b1422f881a31920ecca21140228742a889ac832f090c2e84123935e28145cb8a2c823f0e8c3668de30e49046e1f6869a809301245a488168163011c2e390f10162046c76c8731120a2094078811f023643c439880b10b8e1654287411b8162109c87880471b163eb437c812321a216f40b486b119c634bc4128dd71f6e3bd41178279086a17047e6811b02f6373401f80411b62219c29d85110b5615cc82685530a621fa475e87f905060abc28d4123884e362c7d68047080a209409184271e3e109c6eb8ce3031e110a08fc11f0236088c28784e708aa024c258804903da0a8c22a853b1cb60122058c427008e16ec2898ce320b20f2c4158731120a02c417f816d07d210e40cb853b03da34e401a904a832f144c878873120b2109c0238ce30b7620ac17f80b107d210e4482816d06aa209408d8f930d6217046eb857303b216542748fb91f9a065c68c87e906e62fe43fc851b8bfe1722282c32d0e3d12de8258d3488873ed48698b4a832f1be42dd817b032e14142a98fcd08b614446d8853c87c716ec2d684bd08850d3642c85ce86930e3437f8340866f14646e9431d82f60d32164ce730f65090e1cf8620843f3a743de41f9935225e44ba80db1341062e28c882a81b71a0c19b85c8808f07e410f83250a3601640c582a1000202bc6ca88010f8e218c51a83250a36000402c818b02be05bc2a083f9077a0b2418b84151c2226e412180db1d560c74398804714710b26398832502be05bc1de82c901b6146c000805903160a846ca87f90e8a28a451c8a450dfe106c1a08cd106910b26192851b00b2062c4dc8243864a146c02c818b000215dc10f85c11e3224ba10fc3250a360164507818b864a146c0008577031507e67bb815e8317057c7bb81f903160c9428d80af000209dc22984b683f3057c7bb83250a3600042e085cd10021f1c3fb876f015e104c16b81851e760414081818b02be06ec0fc886313c2195c57b88ed043d07e6192815f0376271455381f503ee22c410f418b864a146c0008577064a057c76c851b000215040c585b31c86148a023c675008e2db4121881683170c940af83bd07f2146c057841302de0b5c0bd818b063a0f8c21d418b864a146c00085c10b9a1fe43a287f70ede02bc20982d702f6278c0af83f91db2062c70782c90dd61be449e892b0e3e1cc4733895b03f2193427889508317104c16b818b13c62532291c9dd034a27aa28fcaff034a2b8a28dc15f1d9a08ca26cc1a515050ebe1d789dc899f102451441678766059a25bc5b31389126e2c58c60892f3b046f344658a522d84504444580823a520adc3171d660b0c0ad405180a2126c23241d983b2375a1d7c94d1e2e2a0a0afc06902bd0eb67b084b2856b17041e9415f8b8e1cd415a807d139e057c1d68d9512ce1fd46698fa11c9a26521d6c07d00b6269215ac4f705690d7e360870511310ad615a83199ec2125a15acc011ec2171c15a4295a0f21fda145c063013d09d61fb85b303e907463b7852f12562bdc49e415f864a34bc088c15f0e620744088815f0002075402c82410c3e259c184828b1b2a104c2e087f50ff61fe466987470e8a08340bd8bc306320ebc1fc89a912ba26842bb866512f209d414a897484eb099c13a43098b66) (ReplayFast.packedGroup 6 0x69e0158d8b1c1a115a0cec51d1145065e2e185770592339a0adc3b302b5062e2f182f482cf0fb417b414d8b76062a09dcf8302cd046e4e780ac82230c940884001864a0002057c325015d033e06782be80fb06ec03e40b18a2a182203fc42506c101ce18081a680a716f448c404b8b120d9a024c3e70dc900c60188058805702c4024804b1db200ac0238a0f0b86065c7b187f70ede0e5c4e286b314fd00ae0cb807f0b8600ac2ca80990096012476c80530236011c4e28a7f1ec61fdc3b78d7b02922fac0f283b702f63f1c541402b80961cc40248a950096011c0248ed900a6046c0588a0f0b86065c7b187f70ede1fec3ec85e1024e06ec4e28a8914fe22c46bd886d0b021934015814d017601cc548858b185a30ac264866704f604ea039c04b1db201244e280b100a6283c2e181970236011c53f8f630fee1dbc43680bb1af605340158a890c9a160445887f90e8a1fec3ec85e1024e06ec26c83b7039619f4264848f091604ec039846305a606720e5cc35182a1c5c1968c38832f01240298a8e823716cc2d889c280a7014c02484f1151103662ca84511af621b40a480b502363ef430a84b680a713dc230804b00920364029825b0fea334c02380490162283c3fc87450fee1dbc2ba84f70b66193449e8a7f1f5e35ec53b8de70df2141439240db88b2135a06cc731152901fe0588049141d014e024804b1db22712024c0530b86036c78b807f00a6036c02480d90d62170c0258ed9079e255206cc57701b2255208dc5951f7a20d428b86f681b7046c0258ed900fe24ac02485e101e2072c4f4404989e2012203fc4fd0093014c03f80db0092170c78b89508093046c02985c301b63c5c1fb85b300fe012c76c81bb008e256c4238949087a19342c089550b9e04fc2dd87f70ff6054c0a681d10fb21d1c05a80b9009209ec09d844d100a3c0a09dc335091d036e06d811b8e62012a06dc04b1db2279402580db078201fc02985c31db2046c2c0892b0ba21fd46698d9913960cfc4ee8523071a126a08dc04b1db2046a03fc04b0e62012c029807f0782025c09d85b30b86173c3fb876f04ea2bdc0a480b503c6082c09c413b80963b644f2804b1db227bc025807f0782025c0298ed9008e27540ed82b30e2e025c1e082b3055218e432f860d0c223b6415c813b0b1614548468e2f13ba27a41c68683192d04ee76c82b9012e0f0415982a90c72197c306841b087627ac09d89dd1d7e272c15b841309ee0a344f481970d061fdc1938c8e83b7011c0258ed913aa0f046db82350572076a11ac6131a32310444c41db8c9a076c2c5908d192a0e344ee41db8562203440b407f80fe2c3c024c07f0cce011c0ed804914ea08b43298bee809336e4725804883b7011c56d407f8cce014c06d85c3008e10f403f8ad303b6347c53541db808e36dc7638db91c96396c11a8b0480ff014c2d985c3008e173c3fb87f90ede1d1457b8275016a05240ed80490c9a160403f40499b6e092c1268e210882012400285df1e85076e52c86511805036e0258ed9008e275433389bf13de014c2e1804b1db2011c15c8d1f1b6e3b1c6dc8e4b1cb608d414680db13d101fe5f783291205014e0258731016229140258ed901620a8403f805303b616842e086b1125e02fc78d87731ec21f7c5de8a3c83b73c5c497405380963b64029407f8162291427e804b08363b64058807f0782025c21d83e103b60acc15486390cbe1844306887304a61fdc13c81eb052a127c51c429580d611cc69f8563211a06a213cc5730ba1094e150876f15ee26e20edc04b00fe025c1e0804703b607b40b6834304a6184c33441db816228e42c5804b1db202c4150841b078210ec0238a23148209e40e28a151d7e28a203fc0b1008e199c03f81db1436347c4fb41db9592076c5f7407f80963b6405880471b6e3b1c125824d1c42392c72d8009000a177c03f853b0ae6162c239881713622e5c51b42798162012c76c89b90b02127427b8a3c84d3162c0f641c58b0217047528348833b0e8c55141978b86173209fc5c3052a173206cc5c30b622212025c197150e012c06c813f04f2170c0e285b104d2030c2e787f70fba15dc0ce86b0838b04fc2b9804b02d216f406c81970a26011c2bb85810d622bd428a89191b8104fe02581c50b6209a406185d10fee1f7409f819d9e12113425184ca827f04fc0e285b104d209e443a85c30ba21fec3ae87f519a6065c559851f033a298c44b84fb15f1067621283b906c104fe0dd81c504d209e409f8197160504fe2e887fb0e8e1fdc3ee80c30d0604fc2668f1319ba1a04801819c84f302c40cb8a3484d303640cb894e838b144c0cb8afa833b03f422741919bc61b3206cc04b0a2605a46da80d9032209e43484191808e02c40cb804b02d236d451a8acf0a3e055c4838449010e07940e2859507722be45318db90ca608b40c8419784d206742898a8f0b62170c7b78d11032d09e60b48f09055e36d422a80cd032509a60ce80b1141d067613c83e504d209e42d8819d009602c40238a23125e030c48587bf0f8a1f743f085cf0b42132c2268f08855f05a42c58515197e36d40f381e507be0334043843684f30674289804b0162011c51e85c31b7e3c246d783ef15aa0e7c81886b484d30674289804b02d2162c7848db5008203343488193117506761f7804b0162)) (q (ReplayFast.packedGroup 6 0x4fa082c8c91b32272c1d2868901d103664f78abd01b22912073c0370d62232449789411256036620980e9074a052487540d781ae02bc39880d9020a02bc03e8583074a38a43fd87f90fb21da43a280e709e22ad408983ac81cf02bc03e84b901ce38a43fa8cd31b321fe43a287690ff61f641d28583027f044c2788a38822701e4512864d091a0d02082c0af01ae24bc4a084131c5201f425c87f519a63dd4073c77d0965036655e8a450fce256a06bc0af01ae160c71485f706461fd45a089ca81af24bc2ea892a815f02bc1ac80af11e606ac01b80d7015e036407386b100b21704184895d07ea173c3fb876f03ee02d435987fb0e8e26842dd84b9079613c426e899d0cf6400a073c0d7123d036606b87311351035e05781ab15161cc40d580af00b200046718f930d622d8c06b8a51157a2aac2bb8e710c9e0e8c37f84a081af02bc39881ab00b200046718b631f261ac441280f701ae036473887f50fee1dbc073810305d627743598aea820726fc3598a6c81cf17042bb8e710fea1f9407340d99bae05ec7c980010d62338c06c40e78972375c0bd88250b7616b428885530df2036e2748fb881b325340bb893481af27bc53a8af30b660bba057c0af130606ac06b8113006e1ac4057824081af02bc184898312ce21d4065c15d123d02be76c8001035600dc35885c10e62032c0ea80af12822af44e58a150b66173c3fa87f70ff6334c3b787471f421acc4368aab156e02d406c8ab5097219342dd8be70d9e1a7433d84bb0e06036c26e40cb8356032c00080370d6215dc2e081fd0e6204fc2d985cf0ff61d1c3ec875d0fee1dbc3fa87ad020a21d451183bd07f6106c0b781d907a2035c51e80c10256337407b807101ce28a437f8c1913fa08ec7a488610fe203b45eb40e782de0ef41fd841b1c22055c08182450bf6222206bc001006e1ac40fe813f0b6621d40828a23077a17042e787f70ede1fec3ec87470aee05bc0ec83d10eba1fd43d683fb083605340a980b501ce035c095801901ee040c51486ff183234cc4fe4103862e066c1be810306f107667b281f7147a02d40a9c4b90b7613c451c864d0d9e19ec26e82c5089a08ec48989fc827f26e41a78d99051a334c27887f51cfe2792082c001006e1ac42e0841b0b6621d42e787f70ff61fe43b787470e8a1acc4368a3d016a12e42dd84f114722f9c1a4864d0d3a28a4367872d09761c0c33d8707107e0072065c1ab000200dc35881fd125624bc29780010356032c4a483bd082600dc35883fb083606942bb894d1e760b5c18b80f702f60df41bc816f02070c5c1a2901b0476094471c86ad0229032e1fa84130002211c01b86b1059636540d285770fea1fdc3fd87f9129a3cec16b813f0ede1f643a38745076e055c07b8103020a05ec0c2814902a621b44758737016a1d5406582bb03b225442ca81e910be1a520fec0010e6227bc522895b0b66076e2bb89e28357076c479802b03b601644bc898312ba06ac1ac891e83570adc1f98ddf1e2e3c6c07b85c10eda08544d28e63035626520edc02b03f207f44c181130056247c6cc887519a6046c3fa8f6109e2076a0fcc02b03fa07e44c141fd8056259a0fcc5c300560c2417e8875134213dc48f41139d76044a0edc99b0ba1074602486de83971fd46698fa115e5071603c8d26836336e47258204834f100c7db8a4f0dc20a620cbc0610361057e6dc8e4b03fd057627b811282b306944b3414b89ea044a070c0e10227000403e805b134a01f400089a10002057c03e898d02b2052c000807d0226170c0ae8ea905f90576000807d02b2260c0a581130826170c0ac807d0002046c6ca87f519a6083c081820d03121fe43a287fb0e8e1f643fb876f10ca25744d4886d1af615dc15d88eb03b213f44ce414b800201f408d814b0226170c2bb8197132a1cfc87481f882b31cc40a5c00100fa2664000805b00fa2694000815f00fa2634000807d0236044c20683ed0485044e00090f100fa259a000c4fd000100c62058242800300ac754815d0296044c018802b0002106c69986670056106c6998e0d156a2c3c5f881588003069c57c8f510aee000456941a78b660fd455a8413034e2be42e18d110f8a1f847b18f6116090576398803102ba08cc569415d822600c40a5873102ba2ad408980310e62104c192881510f22be20d3caf904862c220aec15d00d22b4a0aec5b307ea2ad42098af904864234584415995ca3614535414b806243c451c403180563aa401581a70e62106c69986671a1e00c442b8ada8063044c0d3802b0e62106c6998667006216cc2c085c30b9a1fdc3b783fb0876383443680b50296104c79d80f702720784600414b8b02072c55e8ab90c9a0562018c02b0836343c0a580311445052e2c0802b07f6106c21d8d331c1a1cc40e8814b038a19340ed815d13fa095c5f88c5683b72bbc7c98a28838b1cc45228c431631052e2c0802b07f6106c21d8d331c1a1cc408985b3029619340e28a2902bb05746eb414b8b02289c5228a751bae194c0bd814a83a3044c2d981cb142a310c55c41cb957a071455541a78a06362a0acc58b1855044e281802b1b160fec08989ef1b1600ac1fd81a70227189c06f81fd11e204e40ac80cf0225069e0158d8b1c1a27740e581a70056362c706841b1a6626fc327825717e2106462b41cb9396) (ReplayFast.packedGroup 6 0x11ec0284037806e02bc2f38ce300d22aac55986ff07da0e1c204842d0f7a0c746eb40af80022aec034c0e10e5e01a401b80e1020a1f3c6eb882511ce063c0bd8ce30512059466280b5015e2bcc541831315d504166eb882511ce05ec2f38ce315c62a1c2078311071a1bfc1f982b706ba1ebc3cd872f16060b543e78afa81c300dc070800107da10a41928ce31bae2bc4806817b0dfe1f243d887c11b0d03860008ed9160101a6034803719c6375c4a6817b015f087c65d4069806e016c2f3894e80b700044ac403780b6000401b8aba80bf102c7a78fae806f00dc02dc72f00b500de000803708160fb44ac80691485016e000805b006e285455e8cd515562aec02483ed08420e7c48587c30e8e13e455a864d03220b0202dc05f006e0fb402d80af148a059c3df879b1a82283c15b82d5019713cc51e40af80be00dc1f6804900d33ebc66987bd2121017e01b83ed00b63bd41f681670f7e1e6c05a8d41127a3ae42798fba80b700044ac90c1148500de76c803709e6011a01bc001006e01663978b00808f000458040379a8228d44a78ab30bc22bec5438ef50202089c6d18bb08063338c4a6402b8806364c35c841d00be346a00fc77d0d610006000806901c10006015801f0002016482c84b48057000400f810500b1007e070814b0002288c065801f0056038401886b109ea016a018c001109e00c42068a7f046e2632018c0e1000212d444989d4803f000402381d50196007c6dd81351cd61ef46698d991445007e00081d5019600ac4a4813f003d00ae00080cb0056044c511402b815e00ac0708037080600c40df413f800204fa057c00103aa00ac44180af081617040a3811308da26b20a3c00103aa00ac09a813f9996288c3a58ad4826b00044a440af805600040238945015e076c50c411f8d8a1094831411b87fe0ecc161815b062e384475981a082230ce4088401f931a288c00f89d48227213c4ea41119bce1b140e841059fda00aa070c0471b15032e0008047159d020e51a89991566071457c405b80b600dc015407d881a133a024c40d05050006000807d008e144a018c4250d6e346c0248de68003020c000803113063aa40418001008e26641cf8ded110500c60418001008e266406590f1081637943e287e107da220c73f8031133a13c408d40cb81060004023899907da259c2e18e990195000600080370d6237fc070410381ee363a070c04702062acc2128001006e03840df84031bce1b140248d1a81c3011c00080370d6202bc0704103808e02bc00080370d6215dc4a7832513c628d4213810319c6069c5b38ae28207011c00080e1929e36543fb876f0b8e2784359888d15f502be88683db04ed020e04180af01c202bc023802b13320e7c21987c50fc2040c4c1905900b6046c6ca89a48207011c015899912f20fb4205810300b6046c12189a4820711840238453133102be015897912ce011c4cc85c707ca22344d04083805625740418d2f008e00ac4cc884f12cd020e015895d03f243c401580470612266448f8979198e260a023c15d008e02bc01b807f87f60ba2023c08300fe040c1178047015e1cc456d8a2314fe38a42e187f50ff6334c166888714b20db456341038056011c4c640d78e1a302a03fc07f010734bc057407f80fe020c05780d900f9020e04186b101ae01fa041c103020a01fc2bc85d10ff21d143b487fb0fb2150404181bb015e044450783a5059a044c4fe8a39044a0ed413088f518c1044603f83a500fa16fc64e84c2820b040c03f892f0b8602bc20d85831c521fd43fd87f919a61d1c3a28887129a0db449a864f023d040e03f80af0e62256c08186b1148a170c6f390950df21a1c57941038af217443988a4502fe15e42e080af0fea1fe40e58cd30ed20db44848a74810701fc03e81bb015e020c3588de7212a1be42788103026a051a081c5c30d0e0eba073c3b51d7e3aaa041c07f00fa02bc2e088c90af217443fa8cd30fca26e40bf8f3301ee379c36284b90df20c2c277407f81ce220c2e0810300fe041408d87310b9e1fec3a3875d0fea334c48f89a90b8202bc4b38159132a020c1b680f712ea3a0c45a812a820b02bc20d890f11221fca073c07f020600ac02d86b10b7a039a081c07f199601fc2df846101cf00ac03f80af0b82259c0ac8e71132a1fd4669836d12f20ff419281b1219625d203fc0e7051a01fc02d86b10b82173c3fb876f123e257435989a080ff0a3419280af0e6200ac1fd8037110617046ca87f50fee1fec3fc8cd30ede1d1c3a28105022204fc4dc8523076e01fc081864f1d060e8c8678c62827f1dbc2e080af00560a3443686b3016a28f469081a50cf62bac74183b700fe040a088c02b015e220c2e0892f1f4225341db807f0056220c05789350c9e15dc1d18496820b0a344418d950fee256c4f7876f0d662c52073c0af01b2039c4b380e70b86247c4ae8f1712f1039e057802b01b30af41fd841b1062379c36284470976099417d87fe81af3d8403e40af815e01f427b80af00fa1184057807d01ae1fbc06c80590e6223242bc89ef074a17443fd87f90fb21da43a2811309e2279206cc0d700b202bc03e8461119223cc49540d781ae075405781bb022225243f38a2281af035c0578731006e1ac4464857900fa039c06c85d10fea1fec3fc8cd30fb21da43a28105074a)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc40cd4191865e0caa089c075015e1cd40938047007e401c04980d703fa10341f6842b02071efc3b7905709ea064a064c113032203240814113818602fc08942438c5637ba10cc427043108ce2c3856a8433048c10c84e3042b16dc6ae421387220e740c74123846623cc28a85bd0e6a13ec2d684c10d86310c2718427122e17e410a82130eca05cc0914233846609067b081928183030406189c4846708d462182331e461314056816701260fd435980c10ee61dbc3ae87bf0ace246c0234233846602ba11bc731008d08d6878805a846743c4034422f9aae3ffa113c03b1bb102f61ff82e5017a0b82112c3b11851087e0c38389130d07263778c9283830dac25741bd883e07040de81c917a1070659b81c11649085e1d290ea841f14542dc85ad084e138c10c40ff81fe166409940cb88022ca406588250d32375a105c17d0ec5081603a90cb015d07fe83b907c838f305459d81c7177507de0fb814a83fb01a4023839f015d07e630f803e83ef0eac02341cb810a025428181cb078202120e5c41909fa072c60141db85360a2a0eccc2b0a8a30920eacbf3165e0a1c13f8d890c262fa20e8c37117f500060009000815b000405641cb800229a20e2c00112c906c60008cf88357000469441a7800225da0d2c001121906860008aba8337000458d419380022c4a0c8c00112a5063e0008ac482ef0004570416780022bc20b2c00115f9057e0008b1682bb0004518415b8002265a0acc00114f9055e000898a82ab000456641538002264a0a5c001134d051e0008a92827f00045464135800225ca094c00114e5048600089de822700044f3411180022742081c001125103f60008ab081af0004521408380022c32020c0d70081016615e90b91a0d00be0008b0100b22bfc07e84f315f600bc51a85c501ca253c55986850106000c4f0402f80022c0427f8b0309e62be457f8de70d8a17642bd864d1856199c0948d19185a3f34852802e81fb000427c8b0080b30004580805909f22be202cc001160203944a7847500b2266403c85d90bae3744595405980b204440008b010b1e175c6f388cb084a0af46c78d3f023e138c08e8121209e16b400c85650122011424f4059800228d402c810313c22c0c5808ab301fa26642c7811309e62bea089c00101ca253c58085b501821a1446685a10eb61dbc3ee8ca30996052422685b7142503f6072894f020217d407e88d682070004581811101ca253c5808105133201e40818ab3020217d407e812c8207040c0008425057a2c0407281051332100c2dc85d91a8608040718d510b0a0ce45d2411180022c0427f800101ca253c580811113c204144cc80790b6e161c23a8dd109e617840178b3a822300045808a8701ca253c0f780bf00b213cc07280f10bc200bc5c6405980020162082c5b919da00fa07ecae30ec219fc41190b081f3130429240e58002140458040dd87ba389a06ac06508e5032e2dc8f98812700044f64085810a1b1c2808734810b000428085031635014e21286c506723c9a020cc31008230da01fc0030d6200fc029808503ae07840ee85bd1b7e145465f8ef51e123cfc1ef861b1b5e117c76f88d50add021602980030d6205a46df8ef50b163c2422290c703ca353406a819280a7000c358859102d214540298dc0807f000c3588085012616f428a858b007d024e00186b10b22024c5f18b8f17b9021600186b102d209a2028c72b0e122bb2020c711181500fe79f81550d2100de000836e80571b5459f40038c3e00ac279802b0e5e3504001886b201d00be5818a870d062bea001ced900561cbc0158003005e164c01b807d1dea02d465f83eb1a8205a41cf803f1452291418886ff19761ef43e087ad0e8a0d741a4817b1472079c0f2809d078900de6978036807f0e7c2e2803f1e6a1ad43e1817b0eba23fa01fc40d129a24f46738f2b0dd900be001803715c6307c6978a3480070104028802b19c616e401b854103de06ec01f81690b26055c65f8ef507be0f8405a808502be000c54a90cb14e9000e1cf83ed0006283c4fe80dd165a032a001c5c5081a336479a86b517d22ed407e80f90f7a061410b802f00050106015803716060104543841d0b7205a42c98157197e3bd41ef83e1010a057c5318d1f1b123af46de8836810b107413083b919be0dec2e981ed01ca1ca4355830c80a300ac028894f19c624bc206895b127a0e7c7c387bd19a6171401b841d0b7232fc1ef83e1010a057c49a8d1f045a3af47a584f31f763122042c41d04c20ee41bc837b02f61ca4682821080a300ac01b80418a8200fe2018085149e216c00881108057000456c8ed9000200dc0158b01122a338c6eb86f9176e2bc2015c05b0056000401f8001006e290c5808a930b8a10341cf8f870f7a1f0c669875d1f5603dc36287351e0213d45398b13112e13ec586402b800200ac01fcaf1183e290a015c03700561cd201bc037020a00fc7728aa0807f3b6401b81050226338c2dc8ee50376375c41284270e5e0d54545818f06761f3c27c802302ca178443584ed198a316463b8dcd008200fc3188b5718da312413f80508227044c0828ee5006e288c7d7877f19a61d743de8ee514462b3c09a909314fd04d67728a2302022272089c1051dca00dc4a44075800201d2082c03701c301a4057c00115b101a6000887a80a3) (ReplayFast.packedGroup 6 0x5642728b5882b3086c31580550cd61e343ca85dd1c3904d62498e3f09ce1b4c36b8b1f16422d645ab802d19c20152012c29d0106009409a8c50804b09ec041863705422fa409a84e70db62eac32f860d02b22e4c272802482b318dc36d86a518de1c3c63882a1053218dc36d865f0bc61a940ac80ad07820ee438586630e6905660db83d2826b1b6c2494025804a1d443a787870f1600b402a8c8c822f00ec22f85df03a9044e0b7822482173aa402d4105a1d2016a055c6d1015632442a68c98815715140e44099966230440e18bca80f701ec03c8134811f3b640564085883a0412040c2690d9d00fe08b874f0101008e0ac8013810a042c01180130132300a009c10b03b2004c047803b007e075c0f081dd09e6032428086b1114a35cc152408f807600fc03285010145004e08581e1011e021c72c8012811f0564011c10b0ccd004e0ec810b007e075c0f08501010e0e0460586b10226139c0098547055e2f32009c0650146008c1c08c0b101a2f445d28bf7011e2e2c0c28189015608743c98012810f067c04341d983c200fc0eb85d72221067e0cf8289055e306a0cfcc2304fe30720acc4ff007d044e615854717a5042e27c803e820f00ec064c5b714e1026613a826913f5021e6358c7504f231fa042c1d71bad00fe0438ce3010e0edc01f804680bf07645e9403f810a02640f08087020e1ac406b83b3076e00fc064805b070a017c08981a0820f11ac0cf4085810e4234042408f901a312c1404085810a1ac40f082991801021604383b70109021e083805b02b20ef40288099025207840ee824b0a76021c10286670a16129a043c1dd03c214ec043808f013209c413989db082e177c085845f066e0d1a125c12902b201441de8e21020e016c05289db0132092c6c042059c4236020acc0e10e69041e15c81270e620ef40288e21025207740cd820502b2193c0838bb518060cbc126420580b60ef40288e21040a04a2083c64f020e311a15cc0750789020e2428082856b121c04142af8906020a03dc07b01050a862c28082853715f404142998af6020a14ac48101050a3623f8082851311f4041428388f6020a13fc479010509e623b808284ef122404142758ca6020a134c64d0105097e4798734843f18c410f4053800e014a121c4ad03e504c6098849480ab0154121425b824e00fa0c5c5f103150396072894e848b0154121878f10260bc4315866b0d5101ce2128072843f01747a0825e830f0e9c1ce839114a505e60c3821f12dd004600881788427005434b41538426054a113cccb015904ce0a8841102fa04cc2cc838282670e9413481330e1e204210bc4c10445041e256810680f301e404141ed89e602b20dbc4d3039905160f681b7015905060a08145035b07940d640b38b561474059801883e70a9c61941d580ca137c10a847283a315fc50641bf874a06f603a80ae82a7054c1c38156833b155c2cf8554823701d406c4105a052046a061c151042d020e041873301862be2065c5151bd1030e04185010186102c06589e519e610c43df876f033a020c2798b048197020c2148105037a032c4128dd7131213a40e88fb8837b020c082899d14720eac21987bd19a6030c4de86b112a20eac21987bd19a6102c0418101120208240f98ae481872ad404181bf09e6020c3978b0f037a2c140618950837f140404141bd9a5e28e20d6c1bd0159068e1ca8abe81871b1c0618127161e143c206906713ca049c08280ad075610cc3de87bf19a61eb43cd8f750d6242546f38ae50df205f41ae83d9061e0f4416a81bf1511030e3b889e508521cd409385b9020a02b455a83ab02021d7c05a80c319922a220cecf6512a10486669811f8f7a38d208ecfc308bd036609483a3015d014670680510e6203640d0819b04f6193c6018e5f19d2059a06cc27b00ff0af408f40518242072c76c841b03aa06b415e807f0d8a0d7c84a8fe30782162c15e83fb106203646f3811d063e014456e885b0a76434c0a18227033a068a0d6c1d51db2072c02d825b01ae024c0d08101016e064c0d68faf08c106b676c80930e62066c12d81cb00b6075406b81a1020202dc0c9824508361dfc3ae87470b7612e4278808317ce400c095869d0cf602d439684bb0359096e09080ae848b3b640ea8121039604a41e082450d62059c0578c1f01ad09160b380af00b60e3406b80930342040405b8ba90b1614540c990d902c60f8a0eacb63025104860e58068822308ac149410388360752070c6c700350326064815507e20442064c3ed07ea0482060c1270181006e06481270036066c0a5824501c2059c0938047064a00fc0498103197504fe3b790570325032612d805a81830304064813e8037091400d8167008e035c13b8069015e0b1c13a4277803643c406b42758246057a134c7ab066109960dd81ef02a2217200dc24504b6059c0be8411008e01a41c880af06220fb400d87bd0f5a0bb41ae905d0341096e281819a84a7130467b849084a3371c39a4107854e199a015c7330056039c094402b9c9a02bc01583fb028e432c01583fb04f639340578de71692392c710828706ee0da40f1814b0742041a015c27b1c9a379c20b843b06d20d8c128802b050e35dc710402b9692184c15e802b0f95094613d80af1b0218d47a5908b2196051a126d0851811092e0528dca848b)) (q (ReplayFast.packedGroup 6 0x3cc67181dd00b607f407b80ea81e7097c05440eb89f601e481c40df825202bc02d81bb004a01dc1d08b4d03fe2f0203dc32f0525019e09d80a880bb055c11681a680a7016c053807b166100ce1f680468053061c0d14025821e024a00bc12700c2019c07690e08017002c2ec800b0c1e183432d80250c2209ec00b829f00a600a40198bfd17e609e45ff8d3109ca091460340338e36323a014c65b0c1e18343088613004a002c00b8053053e17f413d8be9190232146348c5500661a9c3c2878b1b0600a463984e702b100a62ef85e300ba376c014827d06a215043858c8680a73184280829902ed005e32d80250c22005c0e5403d9ab2247200bc65b0c1e1844012800b1802140427985d705420a6438d80ad0d62070c6ac81ea80170094309860d0cb2002c14287348017196400b865b0a1e16ec32c80170cb6143c00580250c22183430787350972137429a853b029a145401e841b00b6131c5e388191b6603ac404805301be09340d040178016009430986110c1a183c32c865b0e6a106c00b8d1309ee06c426385350a2a064409b8a670471005e2d380250cb21cd420d84c70016184c308860d0c1e196c2ef84f71a2606c429d8191026e00f407f819901e61394406801700a619fc0d4400b8cb20094309860d0cb6086c20d813109ee131c68981b1001604640c8c86f028d0466309860f09ee14b41a586110c1a04dc53381c7015a162c40481cd03220872005c21b004a184c30781d10c1a196410d813109ee06c420d8025098e0d6432d86130c22183c2ef824b0232162c6958d5d015a004427084c10cfe002c05781ed074a2f8208cc4f70362106c2638597012e0664406821d023204e45338191042e14820c8c191015d046627484e302321cb42908ef2849718343078c388263196432d81310b76143a098c6590cb604c46b281c98006165a098c6590cb6143c308860d1e0620ac10d80250c26177c142881904961b146f38561039204c413081988497196432d850f0c2218347818613004a086c1428819105612e4125872906ea156c0e484ef0b2e338c67f424b80b61964306821b0cb6143c3088f03016a106c0cd86450e5a1a7427486cd10421d2412581a104ba048c790859684bb04ac126c10101ad092e32c865b0a1e18443068f030436106c32c860d0c26009414288190fe21cb434e80b500b6066c32286cd10421d241548071025d08e640480fe843b313c5a1828318990736306860f196a32a41418b80805b00b4041828d1835072e6088b31010630320e1c1c303962dac13c8b7283970a340418ca08387329c657828316f5037e5d78bab04f22eb2014c05d0e39009630982a70c22196432d802909ce138c01281c30e6a0f042cb80df039a143a0e1c65b0c22184c153802909ce1764012c0250327070c63940298c262fa414e82a70c221834307865b0bfa09ec0c985d90051064e0e583b50782184c32c865b104a087406fc4f701be064a10ec50f097216ec6ae81c50b2e06cc0128bda8397196439a85d90c262fa414e82a70c221834307865b0bfa09ec014c025190a31546408b5318d200a41418c7302b32ebc0ac84e51905037e280865901be0eec39a40df81be1404273829d09ca0c1c09fcf9d0341037e262813f0a02196487881b1015e035c70080df0396024c056813302ce0ed4054413f854e1844306865b027d086e32c873483a3190466841778cc61ac20b2c5d9010d057647d872f0b7237f4548850916221784217415187560be44de413f967630841418c2681ff03fc5b88b7904f22da207fc0ff194a0a3464f40ff81060a0c65640fb966e0a2459a40a981f6011c049805b03fa02a4219813f0f7d02a602381fd0002423435884f1084213d40cd826908661f0c3e087470e8a1b346f181548003000469780a902a2000404980ff01ae07dc41787bd0f82334c3a290950d6226f40568de709ea1be40cd84f102ab09a414c872481ff07dc0ad815d02aa03fc84a816481ff15fc0bf905d01fd02a6054800082a3000403480a9894a3aa40a58d2f0126011c0fb8aa700db035c58e815e800307dc04980a90002011c0d0814b015e375c791817b02be07443b487c100d9000602380a9015e024c0a5800101ae1694061c0c302bd043e0a881bc81531cd40348093021e011c0a381a1081602a42858192821f011c04983f100d2052c08780d7163a19240af415382a605dc0ad42059b72432a0f6d0f101ae05f40b341e19d76037c5eb41df853209a463f41dd83da052a0ecc733029507262ad8fcc83872d4c1418c6882ef054c0bb838b02a906de0ef9074834705e40d18a5b071629520d1c389034504d61578b32805b2cd413c8b328007000c358402796662ce413f8b34804b2fa410d8025186609ec153829d036e070c146808318fa04d46298c670c1e18bc71f86d3172a31e436d86a50bd2072463b828f0c0e00b433580270f0a1bec39c41c3968a2d445ae84670e1e2d3c5ad86111c7e1b4c36d86a5163e2d642f481c316ae072626a8692838718c402e821b0c0e00b433587850f1608e437d825c836f0a645f48803036e2d145a88b5700ba18c413c8b4f1c7e2c7c426802c836f18d4146808318ce067e36d8dbc826b31ec3878c7c804b30cc31b8be904f60a9c14e8025168a04d45a780330c16139c59086db0cbe18343078b5716b6) (ReplayFast.packedGroup 6 0x100c2dc820301a60af420e830506060034394837e80071ccc000c025004e06ec00b801d0126000401581a10036035c2098003004e030c057401b804a1c24275801b033609a402a402580361cd4021841b1a26009c0dd8003079209ec02b801d8066010a001c03700a2010c01a841b0eae017472680951d92000c01281288007017401381bb002e000c02d8e4d1b8a011c02980430036007405e800d1a8a018409c401d8086005c00d841b0eae01747268095004e06ec0d98dc507fe091c4718333031640f400e85f90d7e386202ec00300b6393401381ed1791015601a8c0280a7010c00180cf00b5014602180030215010e00d800300b6010c27b81b08087000c02d84f709fa006c2f08035033609a461a402780361cd4001802700b63aec0474027829600dc6e4803700a2051c0578037004e00ac0498051006a015402183e11dba014a02ac0350006016c865812900aa3bba029c129195638841434043806e000c013818300b5009e01b802700860f040b380af071a2fea021c01b033600d48298128804f00dc00d819b076e009c021864f0251010e01a80d918c5009e01b908d034201440a3803700a2000c02d8035076e025c1598db70456010c12a827b1c2a0fac049801700360adc06b81a502be104c2e280530362017407b82f30f4a1e9c3cd8781059e084406280b903120614283816b09ce009a02ec2670006016c04b80d10271014e00b800301ae104c00d819b056e08ac01a805b05a21e643d182f301ee13f409c826907aa3222021c0350006016c04b8320806b00d431c801b0086002e333800b0cbd010e00184fd00b500d601a801b0006016c021800b0136197c07e86330036226439a4043806a006c2568666806b006c00b800300b600d40218053006e068402e8ebb07fa04a415183b5077607840d880d7028e059c057841306220fcc4888e4480bb00dc01a804300af024c02ac129002e035c1da83bb0782059c05781330295014e001805b0d8a093a021c03500860aa4094402d805a064a021c043008f000c27b805a8087006c0238037083610ec1fc8b490086051425480e0808f025401bc01b0e6900d613d801b02061cd200dc01b046d00ce0018104803700cc214800300b61b1c00d8067015243a40578ef5197e05a40a380cd120e0f7c06d83b9040a04a2019c42903ee052c00b86c7003610a4019814707de00d2019c4290d8e006c05480170006016c62280af006600d62d2806c804b21f46c04017846a000e0018731002d007e00380050069005e0348025002e007c0038035806a23f200fc003024e00dc03490fd002f007c00b8069006e052c0468b070b2e300200fc01f006e01d41e386490005007e09381fd002e09ec0348025006e052c02e82a11822165c2a085bd003e156426084e109c6303c60b8ba30c52015c23487d70f2a01545fa8063108a23f200bc047024e07f401b814b004a16f40348075079a014c06b812720ee027c00b86b0813f049c2a085150b123cfc04f8ffb051601940308ba317ea303c5e5810102fa087a034cb2f006e052c00184fb00f1011e02e8037008e048c09381fd00ea0f1c6eb81b502962c1c2cb807920aa2d7a02ec4fb000500de03a8036809709dc63a403784b600960798002802f065c0bf8bca80071cd40018ed90e6a000c0288127002e03c406085e103622e3200bc0170e6a049c0018f610d62338c1db80d7004a06845fd80e7023500962e2873500a2049c2098101028e01a42a44017824e3d8435885bb09721cd40cd841b02ce1bfc6058fb51f9a14c42788ebd002d000e39a800303b1005e1348c0280071cd401b8017004a01d400181bb176a035c02383d71bad00de0dd8017024e081c00186b102fe01d40128bc904262ed200bc003037623cc01b810e8007048c06b8003002e06f404990950342040405b8240802f150409385bd003e094c0b98250800706ec1038735002e0ff409385410a2a007c2de8e771ec2130425f82011fb2000c44580b100b9000e0938002802f01d40de81270376081c08487351ec2145401280930836143c173846b0b1206bc6e285690d2e099439481431706012c21c83e901823dac00b80f48233074c0db410f836607145e44109874a0e640c7400380063592021c2a90562010c77340379c9a1cfc01b405d80ea038c1fe813d0dc607ec035826b0b5a138409f403782521054448805d006e049c1fe84c719963e2473b80ad05b220741b280a71c4612ac24c80778ade0a94358405d806e049c2638ccb1f1202b403b8b2f0486076c6c04037806e000c0cd810900ba193c03b8c030cce12b4597410987fa10fa01bc3fd11e600dc21f40ff8772008a07ec66701d7002c68c40e19136002c333406980b602d405f8d230125000e28184fb00d21cbc27a873101c202a443f81c9000602b45838c0081c31cbc070406989fe1b1c07e842901d6140c02d806902020682034c50301fa10a402d807504b613ec281805b09ea01a405640fd8a06016c03a84fb01fe1cc407e825b0202056c034c079025a1d64669806881ff1cc4079c6c701d702a400d406980d23ccc358801f0b4a138c0a9840681bf0a6c0c640db83c638ac1a34047808e036c1da8bfb008e0d6402d8ce3037e076206dc04706b223cc67181d9104a037c6eb836b01b5037e03480de808f209402380a90212))) (q (q (ReplayFast.packedGroup 6 0x14cc0a4803f128200f449a804112ae3e7c118817b129a0ee400c804a8083006c00e895b008e01140528035033e001201ec01b003a00944aa895b1a221efc3b7853302921f0c3a383f10c9e340c02086b1008e01146d7803c808334443e087450f861e5c3de8cd3073e10348328f9f05e201ec114403f803a006c4a4895b125e34443df876f004a25542998149081a0e7c43b80bb018e1f043a287c30e8e1e5c3de8cd3108e154449e83f1008606ec02089350c9e1b3434e8d6f0df201443908515065e255c14b90651f3e0554026803e8083006c4a4839f008643144a688c10d62011c02280591b5e010441c40318036009405a8955006201540ca801b03f22484671805e8063006c0fc803100c2006c01280f1062e0ffc1d99073214603b42fd8b3c80c3006c030840d03f202d402fc9270726017a030c01b081a009405a819512a900c600d8025016a2554018840d032a006c018840d03f202d4492839f00bd00c605a8055003607e402f83930061017e00d802512aa21dc4954055881200c600d8031125d00b600d8d1c800f00746198007005901460198850807b00f402a400180020a42027c04311a1012e02181e8808b005c03f4037803607e2009cf750159001600d82690066010c615829900261ac46ac8037000900f60198d5900a100ee00d8515002e06ec03c82a104d2016c0458b768073379c4e4402d853a0c1a014c0332221008e01d9054802b006c00a86b1054a01b400d80eb014d002e01a800a803300d4012801903ae000200cc029005a0064021806700d616ac01180390e5213ba01cc0191aae00ec02180670a32229419c82ab1b3e0002014c02d008601ac00d80370d62008c01482a4805b00dc0218023010e0e04000802983ae1c52011c01b004600dc35840238086300425682988033074c0004013806a009400081e5003a05b4009802d011e39f46fd805f0d61004e01a84df002214940144001806a004c01b880d0702006400e8043004a0004032863b1012302c6f3802317a230bc5fb84e706ae0cf45544023806e006c14c86b0803303fc1bf4013803a004c07e801b008601da009c043003601dc021802500da011422f80431cfa186c7e680ff0cd1002601a80250086007400483bf002630cc014801d0066010c00d816f00120efc00983b303ca006403485150d6230cc22f85df1f9a00f40498022803300cc61980190a72018c02080048033145421184ed0009002600e80330086006c000816f19ca079c00c8009012200ec79f80390492199c02585170896013c718808709ae13b45c24019808633940b781e700c2000403485150a2e146400c80730a761bd4027823f09ae1e845c240738b56359c117406f80de1ac202dc01700b5008e011808280bb30fc0778db48097145400b80331e7e36b4051404189be359a011c02316ea0a245bf4023851a09dc65940118c6e002a002c0050119001e319800a800b0014146804a800b2d441448b548003009c36c800500221b6427284e70bc228ac000400580361b6430b80230bc228ac73a86931be601d46858005000e34ec72881ad00ba2474356807300820492039c1ad1a5e4314039408d98fe02345a9408396fa32dc14a8cb080bb394469d81448083358c7dc4015802a35f2008c02700ba021a000c00121f600cc0138de88003000400580230022035440682ac802300cc01e802722210006011803305ba0b7c11e823b1b4e020c26f803d0002004477c80b28023002c01380d5101a11cc0d681990022149c1dc85170e160102041c61912bd008e3338023004e0254014c02918d631fc0418b54812b008c0138f5d0bc239440d681450c2e025421c83ff1cea07041e2409589b6395a011c01b0066008c04a8a2b0079025669d866700d9008e05380231a76199c01381e71db601940434093811e30ac2a18c24811f03ec13b808d852a308a02eca2b0015016e0198dd0806f00dc047809d01220094046805a806f023c049809d006e145403181d31ad618fc02e4093806e145403181d31cf9023e0478037003600cc28a8dad1e7e018c08c80a2811f00dc00d8dad1c49023628a803702c603e4111408b801603f4045407f8a2a018a03ac033019501ce21181b9028201a2000cea7000101be0ae800080db0594000406b822e0002034c0c90001019e083800080c7380c000405d83aa000202dc11d0001016610a800080af083c00040558ada0002029ceb10001014645f8000808f336c00040438b26000201bc58f000100d627c80008067175c000402b8b720002014c02918d20ad45a9402984ee04d2012c4f30001007627f800080371404000400d801a000420185b91166080a006c0011d12350400d8003004a0034136801d078601ac037802b0806009c3588029015500ae00084030b720804000800d005601bc0358515046500ae0008161029d0096000872f0002100c2dc8201004a100c42d8425001a098c13082bd1aa2391c5df80591add0096201885b001a098403980e91c8e35ba006cd41044e00046a0800d00060f1c1a98027004a100c2f9885b01320bfc0d981431eb6351a014ce4710b5009e2ec8000804b000401286fd1d1235046c784f91dd50096006807e803b00a40bc401b8002100c74840178b0e0002006c001080616e410090c5000200340718d42801b350400183cd0002) (ReplayFast.packedGroup 5 0x9c5c58b3700a62112000c121081a00d400080590532004c02180231bce015c61582690051000601a8121003a1b14212800101ee34da000c40d1f5608242cc817b000100a602a81aa80030fc471a87bf0f861dbc3ae81f500a20524034800101590076090840d005205ec104803f003900a600b802880470484023840d003b015455b40098012007401d4015803a005200dc01b0045004600e801080b7006c02d4075803a022a02ec01b00b901ce00e89a880d70074070406980f20022033d0c1001101962d4800880c7006c6e840619a4e002202fc79d0011016600d86b080af007407e4055a0ce0022029c01b01d901460968008809b415c00440479f5e0022022c01b0141010605f8008807f0404004403d825e0022018c12b001100b600e8a44804300745814019803a27ba006c46f0b32083451e400980060024072400b806a0a82004c027003600744ad8009001a255c01a81de80130074005801b0bd2177c2f5800909ae2532006c01b001204344a64009803a006c0068025001202b44ad8cb90f861d1c01a8080801b008400e801b004a25544ad8683127a00643588409001202b44a480891256003402b8941041624ba010c01d003600b4012895512b61a0c49e867b00321ac400480ad004205240ba892b02e20b8a010c705008e011408a8020805b006c012895500321ac42048009015a0eac18d861f12560b8c43b87bf016a1dbc2998149008e1bd400e801b004a25544ad8683127a19ec06e835a8033006c2048025001202b41d586ff0302229c00c87b10f8200b4216401980360074204895b00621bfc0128009015a0604453857f0756255444f826f07a2088418a825916161ef43e082bb0e8a18f400c87248063009400480ad03021bfc453801b003a009400480ad03021bfc2bf84090756256c018842d0f7a1f043d687e50e8a227c137819d0c7a143439283151c92192c1c74031804a0024056840907a2227c3d887c1197100b6016861f1291006632581ce8013006c00c8ce3129a007400d83930032256c6eb8c4302f6255c37f800912921f243d6882d006a055200cc01b03f224ac00e801b004a25544ad8551127a00c44978019007a1ac446d894d072617943df87c30f821dbc3cb87470e8a14cc0a48041126a193c01f86cd0d3a35bc37c87210dd6014a020c01d077e08ec162834b1cea28ac3388058807f006c00e8941004a256c49a80bd0c9e095c088403d803a006c206802512aa256c2a8893d07e208c44a683170766108404284310f7a1efc669876f1f3e14cc0bd814906f20df4025822515d1006600d892f081a00944aa89491a221ef43df8cd30ede)) (q (ReplayFast.packedGroup 4 0x86400040038006016401a80068007009400280ac800300040018a35000a0004004803712cd002600089b9001200940008a3d0aa2013402f8055141e1dbc07b804900fa1efc3c19108800f0a640074005800600d40dd8005001601a41508007084e01ac00d898100da18ec1c08fb8801701a415080330376005c0318006800b000451a8009006a0012004c0010059001603482a10756003400381f317f5000601a8001006e07740058001006e081c1508069001a004401280050a82001c253804f002900160058001001201ba000c00b00020014009803500b20a84006805700d217140a88061000600e2009c035000a0024005400d84d2009c615400580160004006842503ba00d40358004801f010c600400d92ba000c4f08043001a27741c984330f7a334c7d08059006a145403a8004801b423402c85c5001a335c1f689d5139601941d48113137d0036846805900ce272a005c001001601cc01b80188017000400c8003006a002c0348007005606ec00f8045001e0094010805d0756052406f805b00b1001e0138b368003000401a8025000607bc103802f081a0fc408f8cd3086201543df87c303562a3c3b7875d008207c40068031007a004c0a4817b01ee00fc0388005156e001c0254001804a00040018207005d004e05680690542) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26597 : (runProg 6 (evenMask 217) (s26597,get4 s26597 0) p26597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h64 h80 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s26597 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z720 u77 77) u80 80),Z5209,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1532 93),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2524 49)⟩,⟨⟨Z163,(R (R Z4184 u62 62) u126 126),Z163,Z163⟩,⟨Z993,Z5443,Z993,Z993⟩,⟨Z1828,(R (R Z7668 u24 24) u88 88),Z1828,Z1828⟩,Z2746⟩,⟨⟨Z308,(R (R Z4614 u62 62) u126 126),Z308,Z308⟩,⟨Z1193,(R (R Z5745 u62 62) u126 126),Z1193,Z1193⟩,(R u104 (R u103 Z2065 103) 104),(R u127 Z3037 127)⟩,⟨⟨Z522,Z4974,Z522,Z522⟩,⟨Z1411,Z6875,Z1411,Z1411⟩,(R u60 Z2259 60),Z3465⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5243,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7448 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,Z2574⟩,⟨⟨Z189,Z4254,Z189,Z189⟩,⟨Z1029,(R (R Z5519 u62 62) u126 126),Z1029,Z1029⟩,⟨(R u104 Z1855 104),Z7738,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2794⟩,⟨⟨(R u103 Z345 103),Z4751,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1299 93),(R (R Z6736 u24 24) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u106 Z2166 106),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z550,(R (R Z5027 u62 62) u126 126),Z550,Z550⟩,⟨Z1427,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z1427,Z1427⟩,(R u45 Z2303 45),Z3534⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3980,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z923,(R (R Z5301 u62 62) u126 126),Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7501 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2616 113)⟩,⟨⟨Z262,Z4386,Z262,Z262⟩,⟨(R u93 Z1077 93),Z5588,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 (R u103 Z1912 103) 109),(R u127 Z2831 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z4824 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z6800,Z1349,Z1349⟩,Z2189,Z3325⟩,⟨⟨Z569,Z5089,Z569,Z569⟩,⟨Z1456,(R (R Z7227 u24 24) u88 88),Z1456,Z1456⟩,(R u45 Z2383 45),Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4083,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z967,(R (R Z5361 u62 62) u126 126),Z967,Z967⟩,⟨Z1765,(R (R Z7636 u24 24) u88 88),Z1765,Z1765⟩,(R Z2676 u124 124)⟩,⟨⟨Z288,Z4494,Z288,Z288⟩,⟨(R Z1142 u88 88),Z5658,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u104 (R u103 Z2006 103) 104),(R u113 Z2928 113)⟩,⟨⟨(R u106 Z492 106),Z4922,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1385,Z6833,Z1385,Z1385⟩,Z2229,Z3399⟩,⟨⟨Z611,(R (R Z5146 u62 62) u126 126),Z611,Z611⟩,⟨(R u93 Z1486 93),Z7348,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2507 113),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z5213,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2531 49)⟩,⟨⟨Z175,Z4206,Z175,Z175⟩,⟨Z1003,(R (R Z5471 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1838,(R (R Z7673 u24 24) u88 88),Z1838,Z1838⟩,Z2764⟩,⟨⟨Z328,(R (R Z4687 u62 62) u126 126),Z328,Z328⟩,⟨(R Z1198 u88 88),(R (R Z5777 u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u104 Z2071 104),(R u127 Z3044 127)⟩,⟨⟨Z530,Z4981,Z530,Z530⟩,⟨Z1415,(R (R Z6935 u16 16) u80 80),Z1415,Z1415⟩,(R u106 Z2270 106),Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5256 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,(R (R Z7459 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2587 49)⟩,⟨⟨Z193,Z4317,Z193,Z193⟩,⟨(R Z1036 u88 88),Z5528,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z1861 104),Z7760,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨Z354,Z4763,Z354,Z354⟩,⟨Z1321,Z6770,Z1321,Z1321⟩,(R u106 Z2173 106),(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z556,(R (R Z5052 u62 62) u126 126),Z556,Z556⟩,⟨(R u60 Z1431 60),(R (R Z7107 u24 24) u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2315 109),Z3564⟩⟩,⟨⟨⟨Z87,(R (R Z4042 u62 62) u126 126),Z87,Z87⟩,⟨Z929,Z5327,Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7507 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u60 Z2637 60)⟩,⟨⟨Z267,Z4402,Z267,Z267⟩,⟨Z1091,Z5598,Z1091,Z1091⟩,Z1943,Z2841⟩,⟨⟨Z459,(R (R Z4836 u62 62) u126 126),Z459,Z459⟩,⟨Z1356,Z6809,Z1356,Z1356⟩,Z2203,Z3337⟩,⟨⟨Z580,Z5104,Z580,Z580⟩,⟨(R Z1463 u124 124),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R (R Z2456 u40 40) u64 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4115 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z971,Z5377,Z971,Z971⟩,⟨(R Z1791 u39 39),(R (R Z7645 u24 24) u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z2680 u124 124)⟩,⟨⟨Z293,Z4530,Z293,Z293⟩,⟨Z1146,Z5675,Z1146,Z1146⟩,(R u104 (R u103 Z2013 103) 104),(R Z2942 u125 125)⟩,⟨⟨(R u106 Z498 106),Z4938,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1395,Z6843,Z1395,Z1395⟩,(R Z2236 u111 111),Z3434⟩,⟨⟨Z615,(R (R Z5163 u62 62) u126 126),Z615,Z615⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2511 113),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z750 u13 13),Z5225,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1565 29),(R (R Z7437 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2551 113)⟩,⟨⟨Z181,Z4220,Z181,Z181⟩,⟨(R Z1010 u24 24),(R (R Z5497 u62 62) u126 126),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u104 Z1845 104),Z7698,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2779⟩,⟨⟨Z332,(R (R Z4703 u62 62) u126 126),Z332,Z332⟩,⟨(R u29 Z1255 29),(R (R Z5805 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2083,(R u60 Z3060 60)⟩,⟨⟨Z541,Z4992,Z541,Z541⟩,⟨Z1419,Z6966,Z1419,Z1419⟩,Z2277,Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z899,Z5263,Z899,Z899⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7471 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u65 Z232 65),(R (R Z4361 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1040 u88 88),Z5537,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1868,Z7780,Z1868,Z1868⟩,(R u103 Z2819 103)⟩,⟨⟨Z380,Z4786,Z380,Z380⟩,⟨Z1330,(R (R Z6782 u16 16) u80 80),Z1330,Z1330⟩,(R u106 Z2179 106),(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z560,Z5063,Z560,Z560⟩,⟨Z1441,(R (R Z7113 u24 24) u88 88),Z1441,Z1441⟩,(R u45 Z2331 45),Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4054,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z933,(R (R Z5338 u62 62) u126 126),Z933,Z933⟩,⟨(R u106 Z1749 106),(R (R Z7568 u24 24) u88 88),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2647⟩,⟨⟨Z277,Z4426,Z277,Z277⟩,⟨(R Z1117 u24 24),Z5608,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R Z1950 u40 40),(R u128 Z2871 128)⟩,⟨⟨Z471,(R (R Z4866 u62 62) u126 126),Z471,Z471⟩,⟨Z1360,(R (R Z6820 u24 24) u88 88),Z1360,Z1360⟩,Z2211,Z3352⟩,⟨⟨(R Z590 u16 16),Z5122,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z7300 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3644⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,⟨Z983,Z5408,Z983,Z983⟩,⟨(R u103 Z1809 103),(R (R Z7650 u24 24) u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2713 113)⟩,⟨⟨Z297,(R (R Z4547 u62 62) u126 126),Z297,Z297⟩,⟨Z1167,(R (R Z5700 u62 62) u126 126),Z1167,Z1167⟩,(R u104 (R u103 Z2057 103) 104),(R (R Z2971 u42 42) u62 62)⟩,⟨⟨Z502,Z4942,Z502,Z502⟩,⟨Z1402,Z6851,Z1402,Z1402⟩,(R Z2241 u111 111),Z3454⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5194,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z7408 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2515 113),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3825,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z5236,(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R u93 Z1582 93),(R (R Z7441 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2555 113)⟩,⟨⟨Z185,Z4240,Z185,Z185⟩,⟨Z1017,Z5510,Z1017,Z1017⟩,⟨(R u104 Z1851 104),Z7716,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R Z2785 u126 126)⟩,⟨⟨(R u103 Z336 103),(R (R Z4716 u62 62) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1286 93),(R (R Z5858 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 (R u106 Z2116 106) 109),(R u60 Z3067 60)⟩,⟨⟨Z545,(R (R Z5010 u62 62) u126 126),Z545,Z545⟩,⟨(R u60 Z1423 60),Z6983,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2297 45),Z3527⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R (R Z5275 u62 62) u126 126),Z907,Z907⟩,⟨(R u128 Z1645 128),(R (R Z7480 u16 16) u80 80),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u113 Z2605 113)⟩,⟨⟨Z255,Z4370,Z255,Z255⟩,⟨(R u29 Z1056 29),(R (R Z5575 u62 62) u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u109 (R u103 Z1899 103) 109),(R u103 Z2823 103)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4801,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1345,(R (R Z6787 u16 16) u80 80),Z1345,Z1345⟩,(R u106 Z2185 106),Z3318⟩,⟨⟨Z564,(R (R Z5071 u62 62) u126 126),Z564,Z564⟩,⟨Z1447,(R (R Z7195 u16 16) u80 80),Z1447,Z1447⟩,(R u109 Z2359 109),Z3591⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4070,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z954,(R (R Z5350 u62 62) u126 126),Z954,Z954⟩,⟨(R u106 Z1755 106),(R (R Z7573 u24 24) u88 88),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2667⟩,⟨⟨Z284,(R (R Z4464 u62 62) u126 126),Z284,Z284⟩,⟨Z1127,(R (R Z5645 u62 62) u126 126),Z1127,Z1127⟩,(R u104 Z1964 104),(R u128 (R u104 Z2880 104) 128)⟩,⟨⟨Z486,(R (R Z4896 u62 62) u126 126),Z486,Z486⟩,⟨Z1381,(R (R Z6825 u24 24) u88 88),Z1381,Z1381⟩,Z2217,Z3392⟩,⟨⟨Z600,Z5129,Z600,Z600⟩,⟨(R u29 Z1477 29),Z7323,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u128 (R u104 Z2478 104) 128),Z3656⟩⟩,⟨⟨⟨Z159,Z4150,Z159,Z159⟩,⟨Z988,Z5431,Z988,Z988⟩,⟨Z1821,(R (R Z7656 u24 24) u88 88),Z1821,Z1821⟩,(R Z2731 u125 125)⟩,⟨⟨Z302,(R (R Z4582 u62 62) u126 126),Z302,Z302⟩,⟨(R Z1173 u24 24),(R (R Z5715 u62 62) u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u104 (R u103 Z2061 103) 104),Z2999⟩,⟨⟨Z506,(R (R Z4964 u62 62) u126 126),Z506,Z506⟩,⟨Z1407,Z6864,Z1407,Z1407⟩,Z2249,Z3460⟩,⟨⟨Z714,Z5203,Z714,Z714⟩,⟨(R u93 Z1527 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2519 113),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z721 u77 77) u80 80),Z5210,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2525 49)⟩,⟨⟨Z164,Z4194,Z164,Z164⟩,⟨Z997,(R (R Z5452 u62 62) u126 126),Z997,Z997⟩,⟨Z1832,(R (R Z7669 u24 24) u88 88),Z1832,Z1832⟩,Z2750⟩,⟨⟨Z314,(R (R Z4615 u62 62) u126 126),Z314,Z314⟩,⟨(R Z1195 u88 88),(R (R Z5748 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u104 (R u103 Z2066 103) 104),(R u127 Z3038 127)⟩,⟨⟨Z524,(R (R Z4977 u62 62) u126 126),Z524,Z524⟩,⟨Z1412,(R (R Z6902 u16 16) u80 80),Z1412,Z1412⟩,(R u60 Z2261 60),Z3467⟩⟩,⟨⟨⟨Z35,Z3832,Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5245 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z7454 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2576 49)⟩,⟨⟨Z190,(R (R Z4306 u62 62) u126 126),Z190,Z190⟩,⟨Z1030,Z5521,Z1030,Z1030⟩,⟨(R u104 Z1856 104),Z7748,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨(R u103 Z346 103),Z4753,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1304,(R (R Z6749 u16 16) u80 80),Z1304,Z1304⟩,(R u106 Z2170 106),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z551,Z5042,Z551,Z551⟩,⟨(R u60 Z1428 60),(R (R Z7071 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 Z2306 45),Z3536⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4027,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z924,(R (R Z5305 u62 62) u126 126),Z924,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7503 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2617 113)⟩,⟨⟨Z263,Z4398,Z263,Z263⟩,⟨(R u93 Z1082 93),Z5589,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z1917 109),(R u103 Z2832 103)⟩,⟨⟨(R u65 Z446 65),Z4826,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z6801,Z1353,Z1353⟩,Z2197,Z3327⟩,⟨⟨Z574,Z5093,Z574,Z574⟩,⟨Z1460,(R (R Z7231 u24 24) u88 88),Z1460,Z1460⟩,(R u45 Z2386 45),Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4087,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z968,(R (R Z5371 u62 62) u126 126),Z968,Z968⟩,⟨Z1773,(R (R Z7637 u24 24) u88 88),Z1773,Z1773⟩,Z2677⟩,⟨⟨Z290,(R (R Z4506 u62 62) u126 126),Z290,Z290⟩,⟨(R Z1143 u88 88),(R (R Z5661 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u104 (R u103 Z2007 103) 104),(R u113 Z2933 113)⟩,⟨⟨(R u106 Z495 106),Z4927,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1390,Z6839,Z1390,Z1390⟩,Z2230,Z3417⟩,⟨⟨(R Z612 u80 80),Z5148,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),Z7351,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2508 113),Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z5217,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2532 49)⟩,⟨⟨Z176,Z4210,Z176,Z176⟩,⟨Z1004,Z5475,Z1004,Z1004⟩,⟨(R Z1839 u40 40),(R (R Z7676 u24 24) u88 88),(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z2770⟩,⟨⟨Z329,(R (R Z4688 u62 62) u126 126),Z329,Z329⟩,⟨(R Z1199 u88 88),Z5779,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u104 Z2072 104),(R Z3049 u124 124)⟩,⟨⟨Z531,Z4986,Z531,Z531⟩,⟨Z1416,(R (R Z6939 u16 16) u80 80),Z1416,Z1416⟩,(R u106 Z2272 106),Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,Z5258,Z883,Z883⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7468 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u1 Z195 1),Z4318,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1037 u88 88),(R (R Z5530 u62 62) u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1862 104),Z7776,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u103 Z2816 103)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z4766 u62 62) u126 126),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1322,(R (R Z6779 u16 16) u80 80),Z1322,Z1322⟩,(R u106 Z2174 106),(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z557,Z5058,Z557,Z557⟩,⟨(R u60 Z1432 60),(R (R Z7108 u24 24) u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2322 109),Z3566⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4043 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z930,Z5328,Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7516,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u60 Z2639 60)⟩,⟨⟨Z270,(R (R Z4414 u62 62) u126 126),Z270,Z270⟩,⟨Z1095,Z5599,Z1095,Z1095⟩,(R Z1946 u40 40),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨Z460,Z4838,Z460,Z460⟩,⟨Z1357,Z6812,Z1357,Z1357⟩,Z2204,Z3339⟩,⟨⟨Z581,(R (R Z5113 u62 62) u126 126),Z581,Z581⟩,⟨(R Z1464 u124 124),(R (R Z7296 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R (R Z2457 u16 16) u40 40),Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4116 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z972,(R (R Z5380 u62 62) u126 126),Z972,Z972⟩,⟨(R u103 Z1796 103),(R (R Z7646 u24 24) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2682 49)⟩,⟨⟨Z294,Z4531,Z294,Z294⟩,⟨(R Z1147 u88 88),(R (R Z5678 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u103 Z2015 103),Z2946⟩,⟨⟨Z499,Z4939,Z499,Z499⟩,⟨Z1396,Z6845,Z1396,Z1396⟩,(R Z2237 u111 111),Z3439⟩,⟨⟨(R Z616 u80 80),(R (R Z5181 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1500,(R (R Z7400 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2512 113),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z5230,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z7438 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2552 113)⟩,⟨⟨Z182,Z4230,Z182,Z182⟩,⟨(R Z1011 u24 24),(R (R Z5501 u62 62) u126 126),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1847,Z7703,Z1847,Z1847⟩,(R Z2781 u126 126)⟩,⟨⟨(R u103 Z333 103),(R (R Z4704 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1266 29),(R (R Z5809 u62 62) u126 126),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u45 Z2095 45),(R u60 Z3061 60)⟩,⟨⟨Z542,Z4997,Z542,Z542⟩,⟨(R u60 Z1420 60),(R (R Z6972 u24 24) u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u106 Z2281 106),Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,Z5264,Z904,Z904⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7472 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z244 u77 77),(R (R Z4362 u62 62) u126 126),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1041 u88 88),(R (R Z5540 u62 62) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1871,Z7785,Z1871,Z1871⟩,Z2820⟩,⟨⟨(R u104 Z383 104),Z4789,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1335,(R (R Z6783 u16 16) u80 80),Z1335,Z1335⟩,(R u106 Z2180 106),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z561,Z5064,Z561,Z561⟩,⟨Z1442,(R (R Z7173 u16 16) u80 80),Z1442,Z1442⟩,(R u45 Z2333 45),Z3578⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4058,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z934,Z5340,Z934,Z934⟩,⟨(R u106 Z1752 106),(R (R Z7569 u24 24) u88 88),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u60 Z2648 60)⟩,⟨⟨Z281,(R (R Z4461 u62 62) u126 126),Z281,Z281⟩,⟨(R Z1118 u24 24),(R (R Z5615 u62 62) u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u104 Z1954 104),(R u104 Z2872 104)⟩,⟨⟨Z476,Z4871,Z476,Z476⟩,⟨Z1369,(R (R Z6822 u24 24) u88 88),Z1369,Z1369⟩,Z2212,Z3357⟩,⟨⟨Z593,Z5123,Z593,Z593⟩,⟨(R u29 Z1470 29),(R (R Z7301 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3645⟩⟩,⟨⟨⟨Z151,Z4138,Z151,Z151⟩,⟨Z984,(R (R Z5410 u62 62) u126 126),Z984,Z984⟩,⟨Z1815,(R (R Z7653 u24 24) u88 88),Z1815,Z1815⟩,(R u113 Z2714 113)⟩,⟨⟨Z298,(R (R Z4548 u62 62) u126 126),Z298,Z298⟩,⟨(R Z1169 u24 24),(R (R Z5703 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u104 (R u103 Z2058 103) 104),(R u106 Z2982 106)⟩,⟨⟨(R u106 Z503 106),Z4947,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1403,Z6853,Z1403,Z1403⟩,Z2242,Z3455⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5195,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2516 113),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5237,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7444 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2556 113)⟩,⟨⟨Z186,(R (R Z4246 u62 62) u126 126),Z186,Z186⟩,⟨Z1023,Z5511,Z1023,Z1023⟩,⟨Z1852,Z7734,Z1852,Z1852⟩,(R Z2786 u126 126)⟩,⟨⟨(R u103 Z341 103),Z4735,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1287 93),(R (R Z5864 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2121 109),(R u60 Z3068 60)⟩,⟨⟨Z546,Z5015,Z546,Z546⟩,⟨Z1424,Z6988,Z1424,Z1424⟩,(R u45 Z2298 45),Z3528⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z920,Z5279,Z920,Z920⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7489 u24 24) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2613 113)⟩,⟨⟨Z256,Z4376,Z256,Z256⟩,⟨(R u29 Z1057 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u109 Z1905 109),(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨(R u1 Z408 1),Z4802,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1346,(R (R Z6788 u16 16) u80 80),Z1346,Z1346⟩,(R u106 Z2186 106),Z3319⟩,⟨⟨Z565,Z5075,Z565,Z565⟩,⟨Z1450,(R (R Z7197 u16 16) u80 80),Z1450,Z1450⟩,(R u109 (R u106 Z2360 106) 109),Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4074,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z959,Z5352,Z959,Z959⟩,⟨(R u106 Z1756 106),Z7582,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2670⟩,⟨⟨Z285,Z4470,Z285,Z285⟩,⟨Z1128,(R (R Z5648 u62 62) u126 126),Z1128,Z1128⟩,Z1969,(R u128 (R u104 Z2883 104) 128)⟩,⟨⟨Z488,(R (R Z4899 u62 62) u126 126),Z488,Z488⟩,⟨Z1382,(R (R Z6826 u24 24) u88 88),Z1382,Z1382⟩,Z2218,Z3393⟩,⟨⟨Z601,Z5133,Z601,Z601⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7336 u24 24) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2495 49),Z3660⟩⟩,⟨⟨⟨Z160,Z4166,Z160,Z160⟩,⟨Z989,Z5432,Z989,Z989⟩,⟨Z1822,(R (R Z7657 u24 24) u88 88),Z1822,Z1822⟩,Z2734⟩,⟨⟨Z303,(R (R Z4583 u62 62) u126 126),Z303,Z303⟩,⟨Z1186,(R (R Z5723 u62 62) u126 126),Z1186,Z1186⟩,(R u104 (R u103 Z2062 103) 104),(R u60 Z3003 60)⟩,⟨⟨Z512,Z4968,Z512,Z512⟩,⟨Z1408,Z6866,Z1408,Z1408⟩,(R u60 Z2250 60),Z3462⟩,⟨⟨Z715,Z5204,Z715,Z715⟩,⟨(R u93 Z1528 93),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2521 113),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z722 u77 77),Z5211,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R Z1552 u126 126),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u49 Z2526 49)⟩,⟨⟨Z165,Z4200,Z165,Z165⟩,⟨Z998,Z5455,Z998,Z998⟩,⟨Z1833,(R (R Z7670 u24 24) u88 88),Z1833,Z1833⟩,Z2753⟩,⟨⟨Z317,(R (R Z4616 u62 62) u126 126),Z317,Z317⟩,⟨(R Z1196 u88 88),(R (R Z5759 u62 62) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u104 Z2067 104),(R u127 Z3042 127)⟩,⟨⟨Z525,Z4979,Z525,Z525⟩,⟨Z1413,(R (R Z6932 u16 16) u80 80),Z1413,Z1413⟩,(R u60 Z2262 60),Z3488⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5253,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7455 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2578 49)⟩,⟨⟨Z191,(R (R Z4308 u62 62) u126 126),Z191,Z191⟩,⟨Z1031,Z5522,Z1031,Z1031⟩,⟨(R u104 Z1857 104),Z7749,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R Z2811 u39 39) u63 63)⟩,⟨⟨Z347,Z4755,Z347,Z347⟩,⟨Z1307,(R (R Z6764 u16 16) u80 80),Z1307,Z1307⟩,(R u106 Z2171 106),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z554,(R (R Z5045 u62 62) u126 126),Z554,Z554⟩,⟨(R u60 Z1429 60),(R (R Z7075 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3538⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,(R (R Z5308 u62 62) u126 126),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7505 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2628⟩,⟨⟨Z264,Z4399,Z264,Z264⟩,⟨(R u93 Z1083 93),Z5593,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1924,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨(R u65 Z447 65),Z4827,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,(R (R Z6806 u24 24) u88 88),Z1354,Z1354⟩,Z2198,Z3333⟩,⟨⟨Z575,(R (R Z5100 u62 62) u126 126),Z575,Z575⟩,⟨(R Z1461 u124 124),Z7243,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u45 Z2395 45),Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4113 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z969,Z5373,Z969,Z969⟩,⟨(R Z1788 u39 39),(R (R Z7641 u24 24) u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2678 u124 124)⟩,⟨⟨Z291,(R (R Z4507 u62 62) u126 126),Z291,Z291⟩,⟨(R Z1144 u88 88),(R (R Z5670 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u104 (R u103 Z2009 103) 104),(R u113 Z2934 113)⟩,⟨⟨Z496,Z4932,Z496,Z496⟩,⟨Z1393,Z6841,Z1393,Z1393⟩,Z2231,Z3422⟩,⟨⟨(R Z613 u80 80),(R (R Z5155 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1490 93),Z7378,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2509 113),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z5218,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z7434 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2549 113)⟩,⟨⟨Z177,Z4214,Z177,Z177⟩,⟨Z1005,Z5476,Z1005,Z1005⟩,⟨(R Z1843 u40 40),(R (R Z7678 u24 24) u88 88),(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z2773⟩,⟨⟨(R u103 Z330 103),(R (R Z4701 u62 62) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1200,(R (R Z5781 u62 62) u126 126),Z1200,Z1200⟩,(R u104 Z2074 104),(R u60 Z3054 60)⟩,⟨⟨Z536,(R (R Z4989 u62 62) u126 126),Z536,Z536⟩,⟨(R u60 Z1417 60),(R (R Z6941 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2273,Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z894,Z5259,Z894,Z894⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7469 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2589 49)⟩,⟨⟨(R u65 Z221 65),Z4326,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1038 u88 88),Z5532,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1863 104),Z7777,(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z2817⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4773,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1323,(R (R Z6780 u16 16) u80 80),Z1323,Z1323⟩,(R u106 Z2175 106),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z558,Z5060,Z558,Z558⟩,⟨(R u60 Z1433 60),(R (R Z7109 u24 24) u88 88),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4044 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z931,Z5329,Z931,Z931⟩,⟨Z1712,Z7526,Z1712,Z1712⟩,(R u60 Z2645 60)⟩,⟨⟨Z275,(R (R Z4415 u62 62) u126 126),Z275,Z275⟩,⟨Z1114,Z5603,Z1114,Z1114⟩,(R Z1947 u40 40),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨Z465,(R (R Z4847 u62 62) u126 126),Z465,Z465⟩,⟨Z1358,(R (R Z6818 u24 24) u88 88),Z1358,Z1358⟩,Z2209,Z3341⟩,⟨⟨Z585,Z5115,Z585,Z585⟩,⟨(R Z1465 u124 124),(R (R Z7297 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R (R Z2458 u16 16) u64 64),Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4122,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z979,(R (R Z5388 u62 62) u126 126),Z979,Z979⟩,⟨Z1800,(R (R Z7647 u24 24) u88 88),Z1800,Z1800⟩,(R Z2705 u61 61)⟩,⟨⟨Z295,(R (R Z4545 u62 62) u126 126),Z295,Z295⟩,⟨Z1160,Z5693,Z1160,Z1160⟩,(R u103 Z2022 103),(R u60 Z2950 60)⟩,⟨⟨(R u106 Z500 106),Z4940,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1400,Z6849,Z1400,Z1400⟩,(R Z2238 u111 111),Z3451⟩,⟨⟨(R Z617 u80 80),(R (R Z5185 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z7404 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2513 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R (R Z5233 u62 62) u126 126),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨(R u93 Z1580 93),(R (R Z7439 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2553 113)⟩,⟨⟨Z183,Z4232,Z183,Z183⟩,⟨(R Z1014 u24 24),(R (R Z5504 u62 62) u126 126),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1848,Z7712,Z1848,Z1848⟩,(R Z2782 u126 126)⟩,⟨⟨Z334,(R (R Z4714 u62 62) u126 126),Z334,Z334⟩,⟨(R u29 Z1267 29),(R (R Z5812 u62 62) u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u109 (R u106 Z2110 106) 109),(R u60 Z3062 60)⟩,⟨⟨Z543,(R (R Z5000 u62 62) u126 126),Z543,Z543⟩,⟨Z1421,(R (R Z6973 u24 24) u88 88),Z1421,Z1421⟩,(R u106 Z2283 106),Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z905,(R (R Z5266 u62 62) u126 126),Z905,Z905⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7474 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2603 113)⟩,⟨⟨Z247,(R (R Z4363 u62 62) u126 126),Z247,Z247⟩,⟨Z1042,(R (R Z5549 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u45 Z1879 45),Z7788,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u127 (R u103 Z2821 103) 127)⟩,⟨⟨(R u104 Z386 104),(R (R Z4797 u62 62) u126 126),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1336,(R (R Z6784 u16 16) u80 80),Z1336,Z1336⟩,(R u106 Z2183 106),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨Z562,Z5067,Z562,Z562⟩,⟨Z1444,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z1444,Z1444⟩,(R u45 Z2338 45),Z3579⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4062,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,Z5341,Z936,Z936⟩,⟨(R u106 Z1753 106),(R (R Z7571 u24 24) u88 88),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2651⟩,⟨⟨Z282,(R (R Z4462 u62 62) u126 126),Z282,Z282⟩,⟨(R Z1119 u24 24),(R (R Z5623 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u104 Z1962 104),(R u128 Z2877 128)⟩,⟨⟨(R Z481 u42 42),(R (R Z4874 u62 62) u126 126),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1374,(R (R Z6823 u24 24) u88 88),Z1374,Z1374⟩,Z2213,Z3372⟩,⟨⟨Z594,(R (R Z5125 u62 62) u126 126),Z594,Z594⟩,⟨(R u29 Z1473 29),(R (R Z7302 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u128 Z2473 128),Z3649⟩⟩,⟨⟨⟨Z153,Z4142,Z153,Z153⟩,⟨Z985,(R (R Z5413 u62 62) u126 126),Z985,Z985⟩,⟨Z1818,(R (R Z7654 u24 24) u88 88),Z1818,Z1818⟩,(R u113 Z2720 113)⟩,⟨⟨Z299,Z4567,Z299,Z299⟩,⟨(R Z1170 u24 24),Z5708,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u104 (R u103 Z2059 103) 104),(R u106 Z2992 106)⟩,⟨⟨(R u106 Z504 106),(R (R Z4950 u62 62) u126 126),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1404,Z6854,Z1404,Z1404⟩,Z2247,Z3456⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5197,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z7412 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2517 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5238,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z7446 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2557 113)⟩,⟨⟨Z187,(R (R Z4247 u62 62) u126 126),Z187,Z187⟩,⟨Z1024,Z5515,Z1024,Z1024⟩,⟨Z1853,Z7735,Z1853,Z1853⟩,Z2787⟩,⟨⟨(R u103 Z342 103),Z4741,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1292 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2122 109),(R u60 Z3072 60)⟩,⟨⟨Z547,(R (R Z5019 u62 62) u126 126),Z547,Z547⟩,⟨Z1425,Z7017,Z1425,Z1425⟩,(R u45 Z2299 45),Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z921,(R (R Z5283 u62 62) u126 126),Z921,Z921⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7490,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2614 113)⟩,⟨⟨Z260,Z4378,Z260,Z260⟩,⟨(R u93 Z1070 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z1906 109),(R u103 Z2829 103)⟩,⟨⟨(R u65 Z434 65),(R (R Z4811 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z6793,Z1347,Z1347⟩,(R u106 Z2187 106),Z3320⟩,⟨⟨Z567,Z5078,Z567,Z567⟩,⟨Z1451,(R (R Z7199 u16 16) u80 80),Z1451,Z1451⟩,(R u109 (R u106 Z2362 106) 109),Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4075,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z960,Z5353,Z960,Z960⟩,⟨(R u106 Z1758 106),(R (R Z7633 u24 24) u88 88),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2673⟩,⟨⟨Z286,Z4472,Z286,Z286⟩,⟨Z1139,Z5653,Z1139,Z1139⟩,Z1975,(R Z2916 u61 61)⟩,⟨⟨(R u106 Z489 106),(R (R Z4919 u62 62) u126 126),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1383,(R (R Z6827 u24 24) u88 88),Z1383,Z1383⟩,Z2223,Z3395⟩,⟨⟨Z605,(R (R Z5136 u62 62) u126 126),Z605,Z605⟩,⟨(R u93 Z1484 93),Z7344,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2505 49),Z3672⟩⟩,⟨⟨⟨Z161,(R (R Z4182 u62 62) u126 126),Z161,Z161⟩,⟨Z991,Z5438,Z991,Z991⟩,⟨Z1826,(R (R Z7658 u24 24) u88 88),Z1826,Z1826⟩,Z2737⟩,⟨⟨Z305,(R (R Z4584 u62 62) u126 126),Z305,Z305⟩,⟨Z1187,Z5738,Z1187,Z1187⟩,(R u104 (R u103 Z2063 103) 104),(R u60 Z3008 60)⟩,⟨⟨Z518,Z4969,Z518,Z518⟩,⟨Z1409,Z6867,Z1409,Z1409⟩,Z2251,Z3463⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5206 u62 62) u126 126),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1529 93),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2522,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,Z5212,Z724,Z724⟩,⟨Z1553,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z1553,Z1553⟩,(R u49 Z2529 49)⟩,⟨⟨Z172,Z4202,Z172,Z172⟩,⟨Z999,(R (R Z5462 u62 62) u126 126),Z999,Z999⟩,⟨Z1834,(R (R Z7671 u24 24) u88 88),Z1834,Z1834⟩,(R Z2756 u62 62)⟩,⟨⟨(R Z323 u39 39),(R (R Z4686 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1197 u88 88),Z5774,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u104 Z2069 104),(R u127 Z3043 127)⟩,⟨⟨Z529,Z4980,Z529,Z529⟩,⟨Z1414,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1414,Z1414⟩,(R u106 Z2269 106),Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3842,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5254,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7456 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2579 49)⟩,⟨⟨Z192,Z4314,Z192,Z192⟩,⟨Z1035,Z5527,Z1035,Z1035⟩,⟨Z1860,Z7751,Z1860,Z1860⟩,(R (R Z2812 u39 39) u63 63)⟩,⟨⟨Z353,Z4756,Z353,Z353⟩,⟨Z1316,Z6766,Z1316,Z1316⟩,(R u106 Z2172 106),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z555,(R (R Z5049 u62 62) u126 126),Z555,Z555⟩,⟨Z1430,(R (R Z7079 u16 16) u80 80),Z1430,Z1430⟩,(R u109 Z2314 109),Z3542⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4041 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,(R (R Z5325 u62 62) u126 126),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7506 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u60 Z2633 60)⟩,⟨⟨Z265,Z4400,Z265,Z265⟩,⟨(R u93 Z1088 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1930,Z2840⟩,⟨⟨(R Z455 u77 77),Z4834,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1355,Z6807,Z1355,Z1355⟩,Z2199,Z3335⟩,⟨⟨Z579,Z5102,Z579,Z579⟩,⟨(R Z1462 u124 124),Z7284,(R Z1462 u124 124),(R Z1462 u124 124)⟩,Z2435,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4114 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z970,Z5376,Z970,Z970⟩,⟨Z1789,(R (R Z7643 u24 24) u88 88),Z1789,Z1789⟩,(R Z2679 u124 124)⟩,⟨⟨Z292,(R (R Z4508 u62 62) u126 126),Z292,Z292⟩,⟨(R Z1145 u88 88),Z5674,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u104 (R u103 Z2010 103) 104),(R u113 Z2939 113)⟩,⟨⟨Z497,(R (R Z4935 u62 62) u126 126),Z497,Z497⟩,⟨Z1394,Z6842,Z1394,Z1394⟩,Z2235,Z3432⟩,⟨⟨(R Z614 u80 80),Z5160,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2510 113),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z5220 u62 62) u126 126),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z7435 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2550 113)⟩,⟨⟨Z178,Z4218,Z178,Z178⟩,⟨Z1009,(R (R Z5479 u62 62) u126 126),Z1009,Z1009⟩,⟨(R Z1844 u40 40),(R (R Z7679 u24 24) u88 88),(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z2776⟩,⟨⟨Z331,(R (R Z4702 u62 62) u126 126),Z331,Z331⟩,⟨Z1254,(R (R Z5784 u62 62) u126 126),Z1254,Z1254⟩,(R u104 Z2082 104),(R u60 Z3055 60)⟩,⟨⟨Z539,Z4991,Z539,Z539⟩,⟨Z1418,(R (R Z6943 u16 16) u80 80),Z1418,Z1418⟩,Z2275,Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z895,Z5262,Z895,Z895⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7470 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2590 49)⟩,⟨⟨(R u65 Z227 65),Z4346,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1039,Z5533,Z1039,Z1039⟩,⟨Z1864,Z7779,Z1864,Z1864⟩,(R u127 Z2818 127)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z4782 u62 62) u126 126),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1327,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1327,Z1327⟩,(R u106 Z2176 106),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z559,Z5062,Z559,Z559⟩,⟨Z1440,(R (R Z7111 u24 24) u88 88),Z1440,Z1440⟩,Z2329,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4052,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z932,Z5335,Z932,Z932⟩,⟨(R Z1736 u42 42),Z7534,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u60 Z2646 60)⟩,⟨⟨Z276,(R (R Z4416 u62 62) u126 126),Z276,Z276⟩,⟨(R Z1116 u24 24),(R (R Z5606 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R Z1948 u40 40),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨Z470,(R (R Z4857 u62 62) u126 126),Z470,Z470⟩,⟨Z1359,(R (R Z6819 u24 24) u88 88),Z1359,Z1359⟩,Z2210,Z3351⟩,⟨⟨(R Z588 u16 16),Z5117,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4126,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z980,(R (R Z5406 u62 62) u126 126),Z980,Z980⟩,⟨(R u103 Z1808 103),(R (R Z7649 u24 24) u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2708 113)⟩,⟨⟨Z296,(R (R Z4546 u62 62) u126 126),Z296,Z296⟩,⟨Z1161,(R (R Z5696 u62 62) u126 126),Z1161,Z1161⟩,(R (R u103 Z2029 103) u111 111),(R u60 Z2961 60)⟩,⟨⟨(R u106 Z501 106),Z4941,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1401,Z6850,Z1401,Z1401⟩,(R Z2240 u111 111),Z3452⟩,⟨⟨Z671,(R (R Z5188 u62 62) u126 126),Z671,Z671⟩,⟨(R u29 Z1502 29),(R (R Z7405 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2514 113),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3824,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z5235,(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R u93 Z1581 93),(R (R Z7440 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2554 113)⟩,⟨⟨Z184,Z4234,Z184,Z184⟩,⟨(R Z1015 u24 24),Z5509,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u104 Z1849 104),Z7713,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R Z2784 u126 126)⟩,⟨⟨(R u103 Z335 103),(R (R Z4715 u62 62) u126 126),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1281 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 (R u106 Z2115 106) 109),(R u60 Z3066 60)⟩,⟨⟨Z544,Z5007,Z544,Z544⟩,⟨(R u60 Z1422 60),(R (R Z6975 u24 24) u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R Z2293 u124 124),Z3512⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,Z5268,Z906,Z906⟩,⟨(R u128 Z1639 128),(R (R Z7476 u16 16) u80 80),(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u113 Z2604 113)⟩,⟨⟨Z251,(R (R Z4364 u62 62) u126 126),Z251,Z251⟩,⟨(R u29 Z1044 29),(R (R Z5557 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1880 45),Z7821,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u127 Z2822 127)⟩,⟨⟨(R u104 Z392 104),Z4800,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1344,(R (R Z6786 u16 16) u80 80),Z1344,Z1344⟩,(R u106 Z2184 106),Z3317⟩,⟨⟨Z563,Z5069,Z563,Z563⟩,⟨Z1445,(R (R Z7191 u16 16) u80 80),Z1445,Z1445⟩,(R u109 (R u106 Z2356 106) 109),Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4068,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z941,Z5343,Z941,Z941⟩,⟨Z1754,(R (R Z7572 u24 24) u88 88),Z1754,Z1754⟩,Z2661⟩,⟨⟨Z283,(R (R Z4463 u62 62) u126 126),Z283,Z283⟩,⟨(R Z1121 u24 24),(R (R Z5641 u62 62) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u104 Z1963 104),(R u104 Z2878 104)⟩,⟨⟨(R Z483 u42 42),(R (R Z4892 u62 62) u126 126),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1380,(R (R Z6824 u24 24) u88 88),Z1380,Z1380⟩,Z2214,Z3385⟩,⟨⟨Z599,Z5127,Z599,Z599⟩,⟨(R u29 Z1474 29),(R (R Z7305 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u128 (R u104 Z2475 104) 128),Z3651⟩⟩,⟨⟨⟨Z158,Z4146,Z158,Z158⟩,⟨Z986,(R (R Z5429 u62 62) u126 126),Z986,Z986⟩,⟨Z1820,(R (R Z7655 u24 24) u88 88),Z1820,Z1820⟩,(R u113 Z2726 113)⟩,⟨⟨Z300,Z4568,Z300,Z300⟩,⟨(R Z1172 u24 24),Z5711,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u104 (R u103 Z2060 103) 104),(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u106 Z505 106),Z4961,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1406,Z6863,Z1406,Z1406⟩,(R u60 Z2248 60),Z3458⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5198,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z7416 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2518 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5242,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2558 113)⟩,⟨⟨Z188,(R (R Z4248 u62 62) u126 126),Z188,Z188⟩,⟨Z1025,Z5517,Z1025,Z1025⟩,⟨Z1854,Z7736,Z1854,Z1854⟩,Z2791⟩,⟨⟨(R u103 Z344 103),(R (R Z4749 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1293 93),(R (R Z6719 u24 24) u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u106 Z2165 106),(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z548,Z5023,Z548,Z548⟩,⟨(R u60 Z1426 60),(R (R Z7068 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2302 45),Z3533⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3975,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z922,Z5298,Z922,Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7495,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2615 113)⟩,⟨⟨Z261,Z4382,Z261,Z261⟩,⟨(R u93 Z1076 93),Z5587,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 (R u103 Z1911 103) 109),(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨(R u65 Z440 65),Z4815,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,Z6795,Z1348,Z1348⟩,(R u106 Z2188 106),Z3323⟩,⟨⟨Z568,(R (R Z5086 u62 62) u126 126),Z568,Z568⟩,⟨Z1453,Z7210,Z1453,Z1453⟩,(R u109 Z2364 109),Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4079,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z962,Z5358,Z962,Z962⟩,⟨Z1761,(R (R Z7634 u24 24) u88 88),Z1761,Z1761⟩,(R Z2675 u124 124)⟩,⟨⟨Z287,Z4490,Z287,Z287⟩,⟨Z1140,Z5654,Z1140,Z1140⟩,(R u104 (R u103 Z2004 103) 104),(R u113 Z2921 113)⟩,⟨⟨Z491,Z4921,Z491,Z491⟩,⟨Z1384,Z6832,Z1384,Z1384⟩,Z2225,Z3397⟩,⟨⟨Z606,Z5143,Z606,Z606⟩,⟨(R u93 Z1485 93),Z7346,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2506 113),Z3675⟩⟩,⟨⟨⟨Z162,(R (R Z4183 u62 62) u126 126),Z162,Z162⟩,⟨Z992,(R (R Z5441 u62 62) u126 126),Z992,Z992⟩,⟨Z1827,(R (R Z7667 u24 24) u88 88),Z1827,Z1827⟩,Z2744⟩,⟨⟨Z306,Z4599,Z306,Z306⟩,⟨Z1190,(R (R Z5741 u62 62) u126 126),Z1190,Z1190⟩,(R u104 (R u103 Z2064 103) 104),(R u60 Z3009 60)⟩,⟨⟨Z519,Z4973,Z519,Z519⟩,⟨Z1410,Z6872,Z1410,Z1410⟩,(R u60 Z2252 60),Z3464⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5208,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1531 93),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2523 49),Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26597 ok26597)
