import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s35989 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 8781623070961850581072) (lf 57349)) (node (lf 972861642219094152) (lf 864791194952532022) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575607) (lf 819741998834958366) (lf 12953575607) (lf 12953575607)) (node (lf 119311441764505) (lf 127552879132686) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 9740205143287027277828) (lf 3457357) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11208532105) (lf 6715317483540607893520) (lf 11208532105) (lf 11208532105)) (node (lf 1646665) (lf 8264961099116549947444) (lf 1646665) (lf 1646665)) (node (lf 1585320401457315920) (lf 1099008061517758486) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 783705509597364358) (lf 734173610343907344) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 6715317487938654404632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 8265105225299742343240) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577781959) (lf 130856380121176) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136348821) (lf 107212853313564) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 7822131141761518780444) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705007239381) (lf 1062946278209880072) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805189939383) (lf 1153029269094957112) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 1071986468182671448) (lf 7158066364012550996100)) (node (lf 103914386137229) (lf 1008911876090257472) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926222979120) (lf 1008893184392658974) (lf 175926222979120) (lf 175926222979120)) (node (lf 761931) (lf 101165002326036) (lf 761931) (lf 761931))) (node (node (lf 13490135177) (lf 3408215) (lf 13490135177) (lf 13490135177)) (node (lf 15637880969) (lf 7895918111459421437968) (lf 15637880969) (lf 15637880969)) (node (lf 57729259970569) (lf 963869282075787316) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 15839051814) (lf 1892581) (lf 1892581))) (node (node (lf 10035389090457605734408) (lf 963849490866397200) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105564995960976) (lf 6715398552731947221016) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510223439) (lf 13153894427) (lf 6510223439) (lf 6510223439)) (node (lf 15906717924) (lf 7969885242734605287460) (lf 15906717924) (lf 15906717924))) (node (node (lf 47832446984199) (lf 819741998096760862) (lf 47832446984199) (lf 47832446984199)) (node (lf 35737953558581) (lf 810733700068573212) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254295) (lf 8560181037701221892104) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693417238545760312) (lf 9076770962947600744504) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 13221601413) (lf 3309875) (lf 1153056760912593012) (lf 13221601413)) (node (lf 999903581552459926) (lf 116553870311491) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 7379517380278345973806) (lf 614467) (lf 614467)) (node (lf 1810525) (lf 1062963871201493012) (lf 1810525) (lf 1810525))) (node (node (lf 5167521805) (lf 3539297) (lf 5167521805) (lf 5167521805)) (node (lf 3288686605) (lf 7896017190651223769104) (lf 3288686605) (lf 3288686605)) (node (lf 128106595147913) (lf 954863182198439990) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876069) (lf 114361557975096) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 864774695835664408) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 7084369463003828371480) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329702032) (lf 972885282054144068) (lf 123159329702032) (lf 123159329702032)) (node (lf 202317522337840) (lf 140753327407142) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 118209782145159) (lf 1008895937332641822) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526453) (lf 900805692481929244) (lf 12953526453) (lf 12953526453)) (node (lf 119311441649815) (lf 1071986462813962248) (lf 119311441649815) (lf 119311441649815)) (node (lf 135255903944894) (lf 1062963874422718532) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 11208302727) (lf 11208302727)) (node (lf 15369412773) (lf 1008923970718318659) (lf 15369412773) (lf 15369412773)) (node (lf 1026930679425286276) (lf 8265042160611307880494) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510338127) (lf 127553416003606) (lf 6510338127) (lf 6510338127))) (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (node (lf 91277957880799342247591950) (lf 900799095546380304) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8560262142083443753096) (lf 1008911876090331200) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944167) (lf 114362497499206) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801187861) (lf 1008889885857701912) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 954846689524023320) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610133) (lf 96766150443016) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706483601589) (lf 7969930285327948841008) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 48932092846101) (lf 1008901980485607470) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 7084333437505344225310) (lf 1564843) (lf 1564843)) (node (lf 5973401685) (lf 1153022669072302092) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 8560226107782356140102) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 1062977069367754832) (lf 1204357)) (node (lf 972878684850651272) (lf 954863182198366262) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819292335) (lf 864777994974527518) (lf 12819292335) (lf 12819292335)) (node (lf 123709622493385) (lf 17181032462) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 10268778631) (lf 3408207) (lf 10268778631) (lf 10268778631)) (node (lf 15637815463) (lf 702640711941718032) (lf 15637815463) (lf 15637815463)) (node (lf 40136939708425) (lf 7822284277342989189172) (lf 40136939708425) (lf 40136939708425)) (node (lf 141302345490641) (lf 101166076067876) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1187857) (lf 819744752043212816) (lf 1187857) (lf 1187857)) (node (lf 401455) (lf 702645109988229144) (lf 401455) (lf 401455)) (node (lf 100949364581849158054887438) (lf 963886874261880908) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 860263) (lf 134155988795496) (lf 860263) (lf 860263))) (node (node (lf 7822230220957885309074) (lf 954852741669879836) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107859607) (lf 6715398554930970476572) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 8560117987306438590472) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913337) (lf 1062958376059191352) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 9076897081329353392216) (lf 2483101701)) (node (lf 990895282651873428) (lf 109956397858883) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115557171377) (lf 7896161313535881281566) (lf 106115557171377) (lf 106115557171377)) (node (lf 680011) (lf 118757188632596) (lf 680011) (lf 680011))) (node (node (lf 80396297311661228071944203) (lf 3391835) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1044936279761125512) (lf 7084333429808762830864) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745161) (lf 8265105214304626065460) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876131) (lf 101166881374256) (lf 1876131) (lf 1876131))) (node (node (lf 97316511015049) (lf 734172511369134104) (lf 97316511015049) (lf 97316511015049)) (node (lf 3691405331) (lf 783709903281045528) (lf 3691405331) (lf 3691405331)) (node (lf 44535388905489) (lf 13959299099) (lf 44535388905489) (lf 44535388905489)) (node (lf 1941732) (lf 1099008062457282596) (lf 1941732) (lf 1941732))) (node (node (lf 118207768879251) (lf 864777994370547742) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543159) (lf 7084369465202851627036) (lf 4362543159) (lf 4362543159)) (node (lf 65426780905495) (lf 7969930263337716285448) (lf 65426780905495) (lf 65426780905495)) (node (lf 3113052) (lf 140753327554616) (lf 3113052) (lf 3113052)))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 303139) (lf 123151745384515) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 7896026214343152943150) (lf 1663171) (lf 1663171)) (node (lf 6510321693) (lf 9003056024455457079316) (lf 6510321693) (lf 6510321693))) (node (node (lf 86321394720907) (lf 3375473) (lf 86321394720907) (lf 86321394720907)) (node (lf 164929965735948) (lf 819734302119346192) (lf 164929965735948) (lf 164929965735948)) (node (lf 128107668906181) (lf 963870381587415094) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 130854232637496) (lf 6778560549) (lf 6778560549))) (node (node (lf 3422740499) (lf 89620398833688) (lf 3422740499) (lf 3422740499)) (node (lf 64324987297813) (lf 7822239225953552613400) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 1098987168514752539) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 1062950678940811312) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026202252887867526) (lf 819750800632234030) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864792845495992472) (lf 8265042150715703230492) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116164759) (lf 1062930885315297292) (lf 135804116164759) (lf 135804116164759)) (node (lf 3195139) (lf 8560262135479863541828) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912193109418018) (lf 6641512492847125954576) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 47834058006599) (lf 1008901980485681198) (lf 47834058006599) (lf 47834058006599)) (node (lf 6375989279) (lf 17181098006) (lf 6375989279) (lf 6375989279))) (node (node (lf 43433863536647) (lf 3441021) (lf 43433863536647) (lf 43433863536647)) (node (lf 131403519221931) (lf 954842291477512208) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302214667) (lf 7896161332227578953792) (lf 5302214667) (lf 5302214667)) (node (lf 7449927751) (lf 134153707094086) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108257235091) (lf 878288799225069596) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 963853888912998424) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 114358336749576) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416484532) (lf 8560262124484747264048) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 10330573028832560988168) (lf 864790088998453300) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 855787295240175770) (lf 7895990176750040891422) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 5973401673) (lf 1062977064804352012) (lf 5973401673) (lf 5973401673)) (node (lf 3522827) (lf 8560262136579375169606) (lf 3522827) (lf 3522827))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 1099008065410072656) (lf 1204359)) (node (lf 1286299) (lf 900825483422752832) (lf 1286299) (lf 1286299)) (node (lf 1564847) (lf 8265006123018195828766) (lf 1564847) (lf 1564847)) (node (lf 1008925627905638600) (lf 1153018271159943182) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 9731907717) (lf 3539279) (lf 9731907717) (lf 9731907717)) (node (lf 11879620745) (lf 6420178585559972954128) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745223) (lf 900818886755680308) (lf 57730333745223) (lf 57730333745223)) (node (lf 141302345441489) (lf 15839035428) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 26939175854089) (lf 79169938022416) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477585) (lf 6715326495137909162008) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 1008922871206674510) (lf 1712209) (lf 1712209)) (node (lf 128108541542600) (lf 16510713974) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1237015) (lf 963856087936163868) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 783712102304301084) (lf 135801968320663) (lf 135801968320663)) (node (lf 8117540287063797563540) (lf 7674728314962298044424) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852597337) (lf 8560226100085774745656) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 2483200005) (lf 3506477) (lf 1099008067020685416) (lf 2483200005)) (node (lf 10551816850382935736334) (lf 963880277192015939) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 869299194305118384) (lf 7084360467899201519662) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1810635) (lf 17181081620) (lf 1810635) (lf 1810635))) (node (node (lf 11476787339) (lf 3539291) (lf 11476787339) (lf 11476787339)) (node (lf 385067) (lf 7822203192758487072784) (lf 385067) (lf 385067)) (node (lf 119310502125765) (lf 7822284278442500816950) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892515) (lf 127555160834096) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559501) (lf 783715955561054232) (lf 114910844559501) (lf 114910844559501)) (node (lf 16308936883) (lf 6715425574329711493144) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 15570526312) (lf 6510223433) (lf 6510223433)) (node (lf 16040943791) (lf 1062957275339587622) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834823) (lf 107212987531294) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825639449) (lf 7822239228152575868956) (lf 3825639449) (lf 3825639449)) (node (lf 103367511405016791359471638) (lf 9002947931467330224136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249001663) (lf 7969885260326791331908) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 2617319431) (lf 2617319431)) (node (lf 1351843) (lf 117653516173379) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 864786791201767470) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 761933) (lf 1153055654958497812) (lf 761933) (lf 761933))) (node (node (lf 79174300680324) (lf 3506545) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941189349391) (lf 8264961079325340647440) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311039013001) (lf 900825483691229248) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241445) (lf 108864805060676) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013723795) (lf 89620398850072) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 864774696573861912) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 130857722298395) (lf 14430134419) (lf 14430134419)) (node (lf 1108019665060905138) (lf 7305793455477668479024) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 13745439023113) (lf 95662612439086) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 1008892084881031196) (lf 417835) (lf 417835)) (node (lf 8191327264458147414166) (lf 108861046964236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3318163) (lf 9076770969544670511172) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282355879) (lf 684626313297985552) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821732469624815622) (lf 7896161322331974303790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1827031) (lf 7674638250666331865110) (lf 1827031) (lf 1827031))) (node (node (lf 96216999387275) (lf 3383707) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971431) (lf 963849490866487312) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249052440094493458500) (lf 954873077803089992) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 6912794663) (lf 127557308317776) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657349) (lf 819744752848519196) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772698647) (lf 8265105198911463276568) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726246480931749908) (lf 130851011411976) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 1071986465498316848) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 98961281540148) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565801316508) (lf 810734799445983262) (lf 105565801316508) (lf 105565801316508)) (node (lf 5973385289) (lf 140753327194124) (lf 5973385289) (lf 5973385289)) (node (lf 3490065) (lf 9076770970644182138950) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335435) (lf 3178789) (lf 1062977069904625752) (lf 1335435)) (node (lf 1286173) (lf 105558351306816) (lf 1286173) (lf 1286173)) (node (lf 1441187619047669808) (lf 8265042151815214858270) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1008925627905540248) (lf 140753327210510) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 13490004101) (lf 3424597) (lf 13490004101) (lf 13490004101)) (node (lf 15637717129) (lf 7379409277394614468624) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874309) (lf 954862082686812212) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153045214564942032) (lf 108862791794726) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 44531361882121) (lf 107212048023568) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953460911) (lf 7822131139562495524888) (lf 12953460911) (lf 12953460911)) (node (lf 44535523155985) (lf 9932333076) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943787) (lf 17181884534) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650327059) (lf 783715955963707422) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 6715425576528734748700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834291348) (lf 9002893888271801679880) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693418338862825560) (lf 1153035866164822072) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 1153056760107286632) (lf 10000343173)) (node (lf 86441664369572064459407374) (lf 1008916280780783688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1153027620231119024) (lf 7822230230848925761582) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1826971) (lf 7969786154746709934100) (lf 1826971) (lf 1826971))) (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 7379508356586416799760) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 900819986267308086) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990851) (lf 135251742343216) (lf 1990851) (lf 1990851))) (node (node (lf 7674638247921714299016) (lf 819738698689306648) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8929043885775664726162) (lf 810731501045317656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085524113) (lf 16510050422) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449944113) (lf 9076734924254977064998) (lf 7449944113) (lf 7449944113))) (node (node (lf 118208171532435) (lf 954849988058832926) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 864776895597117468) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441748119) (lf 1153040260990173192) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753999085790) (lf 9076689904751377694788) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 4764917767) (lf 4764917767)) (node (lf 1351717) (lf 123158389325902) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 900815588086579246) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101304989) (lf 107762206408726) (lf 15101304989) (lf 15101304989))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 7822284257551779889168) (lf 25841409253391) (lf 25841409253391)) (node (lf 7969930299079227113608) (lf 8265042170506912530496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 15839297604) (lf 16443547845) (lf 16443547845))) (node (node (lf 29138736029715) (lf 954846689523949592) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916265447573) (lf 900803493592891416) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369477) (lf 78074452492296) (lf 48933972369477) (lf 48933972369477)) (node (lf 958549) (lf 1062957276010676272) (lf 958549) (lf 958549))) (node (node (lf 48929945346057) (lf 954858784151855150) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548467) (lf 7896161312436369653788) (lf 1548467) (lf 1548467)) (node (lf 9076798001593970114710) (lf 15838838796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3482023) (lf 1071986466840494148) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79791760533807327459983364) (lf 3457353) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360903) (lf 8264825971336519286800) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 7379517383576880857140) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 12986944728738600517712) (lf 1062968269382287382) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96217938911371) (lf 878285499884830736) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 8265105194513416765456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249052438445024641036) (lf 963880277192065096) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15638257831) (lf 135253889826896) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235077) (lf 878307490923020316) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633258023) (lf 7084261378811794538524) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311307530389) (lf 1153011673687425032) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880247) (lf 1153055656837546032) (lf 16577880247) (lf 16577880247))) (node (node (lf 119307280490633) (lf 963869287243235380) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592287) (lf 8264952079822667284510) (lf 4362592287) (lf 4362592287)) (node (lf 6510288921) (lf 101164599672846) (lf 6510288921) (lf 6510288921)) (node (lf 3326229) (lf 1099008064738984006) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 9002983999846767853648) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 864791188510081078) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575599) (lf 7822239229252087496734) (lf 12953575599) (lf 12953575599)) (node (lf 123709622509769) (lf 15838855182) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 84122371432583) (lf 3490125) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637733541) (lf 7084252365015470014480) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453701) (lf 7379562419573154644020) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401323098192) (lf 140753327276054) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 783713206245908618) (lf 711647910458277904) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1450033) (lf 7084252369413516525592) (lf 1450033) (lf 1450033)) (node (lf 61028197523471) (lf 116553870327884) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577781927) (lf 134154915053656) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283269) (lf 89620667285532) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407757334) (lf 7895918118056491204636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510599237781) (lf 1153018270757289992) (lf 121510599237781) (lf 121510599237781)) (node (lf 1112522164304265398) (lf 7674737348549831868472) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1089541) (lf 3211559) (lf 1099008065946943576) (lf 1089541)) (node (lf 121506572181645) (lf 1008913531800387648) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 954849988058923038) (lf 106115691389105) (lf 106115691389105)) (node (lf 761883) (lf 107762072190996) (lf 761883) (lf 761883))) (node (node (lf 7379382255801213173892) (lf 3424599) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 828759099600830600) (lf 8264852992934283558928) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333810761) (lf 1008905279020580916) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925349) (lf 130853024677926) (lf 1925349) (lf 1925349))) (node (node (lf 79724190736521) (lf 1008885487810928656) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 7084333434206809341976) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 13154607172) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906717924) (lf 1153030367264423972) (lf 15906717924) (lf 15906717924))) (node (node (lf 84023517546404981246148614) (lf 878301993499017246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 7822230220953321111580) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426781003847) (lf 1062958372837965832) (lf 65426781003847) (lf 65426781003847)) (node (lf 25502318684) (lf 9003056044246666379320) (lf 25502318684) (lf 25502318684)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 11074183301) (lf 11074183301)) (node (lf 999903581552459918) (lf 116561319460940) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 819750794793762862) (lf 680003) (lf 680003)) (node (lf 6510321749) (lf 9002983966861419020308) (lf 6510321749) (lf 6510321749))) (node (node (lf 1946263557) (lf 3162467) (lf 1946263557) (lf 1946263557)) (node (lf 2885984269) (lf 8264952072126085890064) (lf 2885984269) (lf 2885984269)) (node (lf 119311039013061) (lf 963870381587398710) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258149) (lf 118759604551736) (lf 7047258149) (lf 7047258149))) (node (node (lf 1543675923) (lf 878307490654584856) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 7379517368183718068248) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 1044942876092203076) (lf 1728595) (lf 1728595)) (node (lf 202317522141232) (lf 1153052357631524902) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 6715326495144419672198) (lf 1008893184392585246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 900805692616146972) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804250415255) (lf 1099008060578234376) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248821441) (lf 9002947964452679057476) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 13355786375) (lf 13355786375)) (node (lf 125906229436549) (lf 1008923977362178134) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 95662746730542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338079) (lf 15838920726) (lf 6510338079) (lf 6510338079))) (node (node (lf 43433863553039) (lf 3375485) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122169870) (lf 7822320286348798918672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 954868679756595264) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 118760544075846) (lf 7986815079) (lf 7986815079))) (node (node (lf 83418980840614172431630340) (lf 1008913529116033048) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 963853888912982040) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327672045637) (lf 101164197019656) (lf 64327672045637) (lf 64327672045637)) (node (lf 134705544077493) (lf 8560226095687728234544) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48932092846089) (lf 819754099167117364) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 783713201681711134) (lf 1564827) (lf 1564827)) (node (lf 48934106603545) (lf 1062963870664622092) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211529) (lf 1062963874556936262) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 9003056057440805912656) (lf 1335429)) (node (lf 237595) (lf 963877534855512118) (lf 237595) (lf 237595)) (node (lf 12819292319) (lf 864777995108745246) (lf 12819292319) (lf 12819292319)) (node (lf 123709622493337) (lf 1153012773601722382) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 110511187370119) (lf 3440975) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416508041) (lf 7822122127965194256400) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852103) (lf 7896071253637961613364) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709890961617) (lf 108862657576996) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9346855575561) (lf 864780748316999696) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416622097) (lf 8264843990133075312664) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644900102929465358) (lf 1008922871206674508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 860233) (lf 17181769832) (lf 860233) (lf 860233))) (node (node (lf 7822230218758660702340) (lf 954848888547205148) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 7084333436405832597532) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206549) (lf 1062950676256456712) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986815065) (lf 9002902921859335503928) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4630585349) (lf 3375405) (lf 1153055659521900632) (lf 4630585349)) (node (lf 990895282651873420) (lf 109964249645128) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197728441) (lf 8265096195010743402526) (lf 141300197728441) (lf 141300197728441)) (node (lf 12765570287955020955674) (lf 127553281785876) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 9597722763) (lf 3440987) (lf 9597722763) (lf 9597722763)) (node (lf 1044936280432230536) (lf 7379481334988652527632) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 99135754527527676485877828) (lf 7379562420672666271798) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925351) (lf 108863462883376) (lf 1925351) (lf 1925351))) (node (node (lf 114908697059465) (lf 702645109250031640) (lf 114908697059465) (lf 114908697059465)) (node (lf 92487031301390908245950482) (lf 7822203197156533583896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510223437) (lf 13959913552) (lf 6510223437) (lf 6510223437)) (node (lf 1957999) (lf 140753327390756) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301511) (lf 900806791725080606) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655833) (lf 7379517370382741323804) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151174) (lf 8560226073697495678984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 25502318684) (lf 9076897063737167347768) (lf 25502318684) (lf 25502318684)))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 319523) (lf 123158389325900) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 8264961095818015064110) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 1153049057888632852) (lf 6241820749) (lf 6241820749))) (node (node (lf 86321394720901) (lf 3408241) (lf 86321394720901) (lf 86321394720901)) (node (lf 164929563033612) (lf 819734302253563920) (lf 164929563033612) (lf 164929563033612)) (node (lf 119310502109321) (lf 1008906378532208694) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 134152767569976) (lf 15906709733) (lf 15906709733))) (node (node (lf 10134659219) (lf 83567984533528) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530148) (lf 8264961083723387158552) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16309199059) (lf 129756331376667) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 8781478938181588418608) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900678) (lf 864786796906020910) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516147) (lf 85767142080540) (lf 516147) (lf 516147)) (node (lf 135804653068487) (lf 1062931984826941452) (lf 135804653068487) (lf 135804653068487)) (node (lf 3219847) (lf 1062968272469295172) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 11208417415) (lf 11208417415)) (node (lf 10847144907794593103878) (lf 6715299469142098378768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834057990151) (lf 954858784151945262) (lf 47834057990151) (lf 47834057990151)) (node (lf 15101321431) (lf 6789140491931134230550) (lf 15101321431) (lf 15101321431))) (node (node (lf 43433863667727) (lf 3473789) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 963849490866470928) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772246155) (lf 8265096213702441074752) (lf 15772246155) (lf 15772246155)) (node (lf 7449927719) (lf 135253218738246) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339626131) (lf 783715955829489692) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 1008889885857792024) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 118756383326216) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1103514964915290292) (lf 1062968271127117872) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84122774184073) (lf 98966985867316) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 8264925058224903012382) (lf 12953559221) (lf 12953559221)) (node (lf 5973401625) (lf 1153049057351761932) (lf 5973401625) (lf 5973401625)) (node (lf 3244303) (lf 1062968272603512902) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3473695) (lf 140753327751248) (lf 1335431)) (node (lf 1302683) (lf 900827140743299136) (lf 1302683) (lf 1302683)) (node (lf 1564831) (lf 900806791993557022) (lf 1564831) (lf 1564831)) (node (lf 8265118743802991411352) (lf 7969930266636251168782) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 110510650499205) (lf 3342675) (lf 110510650499205) (lf 110510650499205)) (node (lf 15637815461) (lf 6641539514444890226704) (lf 15637815461) (lf 15637815461)) (node (lf 48933166964745) (lf 7822320306140008218676) (lf 48933166964745) (lf 48933166964745)) (node (lf 9445746397716005191888) (lf 17181212708) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 44531361898505) (lf 107212048007184) (lf 44531361898505) (lf 44531361898505)) (node (lf 532529) (lf 7084261376612771282968) (lf 532529) (lf 532529)) (node (lf 44535523156041) (lf 1008923970718318670) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960235) (lf 2097388) (lf 16040960235) (lf 16040960235))) (node (node (lf 30238650343447) (lf 1008895937198424092) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 7822203199355556839452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 7969876220142187741192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852597305) (lf 1062963873617412152) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4630683653) (lf 3522861) (lf 140753327947880) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 963880284506996808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9445602264933595545776) (lf 7379508373079091216430) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1810587) (lf 1062939681945321492) (lf 1810587) (lf 1810587))) (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (node (lf 352267) (lf 8264925050528321617936) (lf 352267) (lf 352267)) (node (lf 128106595147973) (lf 7896071254737473241142) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990891) (lf 15839133744) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559497) (lf 783709902542848024) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282388627) (lf 7084360455804573614104) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 1933339) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 7969885243834116915238) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879239) (lf 89620801503262) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543129) (lf 8264961085922410414108) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038939215052822) (lf 9076734907762302648328) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248936159) (lf 8560181070686570725444) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 4764803079) (lf 4764803079)) (node (lf 1368227) (lf 117660831105102) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 7822284274044454305838) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241755165) (lf 91269531746326) (lf 6241755165) (lf 6241755165))) (node (node (lf 85771571798154) (lf 3252619) (lf 85771571798154) (lf 85771571798154)) (node (lf 26941189316623) (lf 7379562399781945344016) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 900825483825446976) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 114362363281476) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161207443) (lf 83568118751256) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 7822284261949826400280) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309182611) (lf 134156257230875) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 7674728336952530599984) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301653) (lf 95668451000366) (lf 31337759301653) (lf 31337759301653)) (node (lf 352283) (lf 954848888547295260) (lf 352283) (lf 352283)) (node (lf 9076798002144061571222) (lf 114358605185036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3350935) (lf 1153040265016705092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 11745419399) (lf 684626313432203280) (lf 11745419399) (lf 11745419399)) (node (lf 127008023060679) (lf 8265096203806836424750) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967038111) (lf 7969786155846221561878) (lf 14967038111) (lf 14967038111))) (node (node (lf 87420906365063) (lf 89620667195420) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 1008885487811280912) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 963880277192048712) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927463) (lf 15839395920) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339658901) (lf 819740898585133084) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508519) (lf 6420178592157042720796) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400518164) (lf 134149546344456) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798647) (lf 1099008063262588976) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307280507017) (lf 954862087988478004) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 810734799580200990) (lf 1564735) (lf 1564735)) (node (lf 48933972287513) (lf 82472901722126) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195157) (lf 1153040265150922822) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597579) (lf 3195173) (lf 9003056061838852423768) (lf 1597579)) (node (lf 10478164980977407000588) (lf 954868679756505152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028280) (lf 86866653708318) (lf 175926223028280) (lf 175926223028280)) (node (lf 1008925627771322520) (lf 1153052356020912142) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 10268844169) (lf 3473749) (lf 10268844169) (lf 10268844169)) (node (lf 12416589961) (lf 711647911062257680) (lf 12416589961) (lf 12416589961)) (node (lf 44535120437257) (lf 963869282075770932) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153045214564909264) (lf 114360350015526) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 44533509398541) (lf 954852740864573456) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879702673) (lf 7895918115857467949080) (lf 11879702673) (lf 11879702673)) (node (lf 53331750412361) (lf 10403102742) (lf 53331750412361) (lf 53331750412361)) (node (lf 15772246187) (lf 1062940782530707492) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832446984211) (lf 810737553727979550) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 7084360458003596869660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 1153029265873731592) (lf 1761367) (lf 1761367)) (node (lf 1693418338862825528) (lf 8560262128882793775160) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13221568645) (lf 3506479) (lf 1099009166800748654) (lf 13221568645)) (node (lf 105014031999119) (lf 10939383884) (lf 105014031999119) (lf 105014031999119)) (node (lf 1153027620096901296) (lf 7896017207143898185774) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1728715) (lf 1062950677061763092) (lf 1728715) (lf 1728715))) (node (node (lf 1946263563) (lf 3473761) (lf 1946263563) (lf 1946263563)) (node (lf 15771984011) (lf 810727102864588816) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614601) (lf 7896107283534492270646) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990819) (lf 17181311024) (lf 1990819) (lf 1990819))) (node (node (lf 936845489248256140) (lf 819744752580083736) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1482805) (lf 7822230218754297856024) (lf 1482805) (lf 1482805)) (node (lf 15034097864) (lf 2097307) (lf 15034097864) (lf 15034097864)) (node (lf 7449747505) (lf 1153035864956862502) (lf 7449747505) (lf 7449747505))) (node (node (lf 100615985488007) (lf 954870333990141982) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526455) (lf 7822284264148849655836) (lf 12953526455) (lf 12953526455)) (node (lf 122610110881991) (lf 1062977064535916552) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753999085758) (lf 1153030369411907652) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 4765048839) (lf 4765048839)) (node (lf 3557072901) (lf 963886874261880899) (lf 3557072901) (lf 3557072901)) (node (lf 117111478853765) (lf 900815588220796974) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832803997) (lf 108861718052886) (lf 14832803997) (lf 14832803997))) (node (node (lf 17043571204107) (lf 3449251) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026049777679) (lf 7896071233846752313360) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 105558351380544) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 134153572876356) (lf 16443547813) (lf 16443547813))) (node (node (lf 29139004497941) (lf 963853888912908312) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 7822320290746845429784) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 81372987424776) (lf 46734814781461) (lf 46734814781461)) (node (lf 958517) (lf 7674737344151785357360) (lf 958517) (lf 958517))) (node (node (lf 48932092846103) (lf 963865988708352046) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548459) (lf 8265096193911231774748) (lf 1548459) (lf 1548459)) (node (lf 1777753) (lf 17181016076) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 1099008064604766276) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205138888510980100) (lf 3375437) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 5829873768000938803216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035937878814244998) (lf 819754093328646196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 12986944728738600517712) (lf 9002983967960930648086) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96217938911367) (lf 734172510832263184) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781442908838841073806) (lf 5829873772398985314328) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249052440094493409292) (lf 1008916274136858696) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16577847527) (lf 17181573200) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136316053) (lf 900805692213452828) (lf 117110136316053) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 7379409283991684235292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 7231916385199915925512) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 7305793459875714990136) (lf 16577781975) (lf 16577781975))) (node (node (lf 119309428007061) (lf 963869282075697204) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309039) (lf 7084369466302363254814) (lf 4228309039) (lf 4228309039)) (node (lf 5973286937) (lf 108861181181966) (lf 5973286937) (lf 5973286937)) (node (lf 3211543) (lf 140753327669318) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 1106053) (lf 3440925) (lf 9076770976141740277840) (lf 1106053)) (node (lf 7969822186296669536392) (lf 100060658950198) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575583) (lf 8264961087021922041886) (lf 12953575583) (lf 12953575583)) (node (lf 123709622509721) (lf 130851414065166) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9731907719) (lf 3539277) (lf 9731907719) (lf 9731907719)) (node (lf 12416589991) (lf 7379400270195359711248) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964805) (lf 864790089602433076) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025179345) (lf 1153052356557783062) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 783713206245908614) (lf 783715955024183312) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4362477615) (lf 7379400274593406222360) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644900102929465414) (lf 117653516173388) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15503777959) (lf 17181638744) (lf 15503777959) (lf 15503777959))) (node (node (lf 6641530511650192507012) (lf 85767142006812) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 8264852999531353325596) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 7231952413996934955016) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913385) (lf 7969885253729721565240) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 872488965) (lf 3227943) (lf 140753327816792) (lf 872488965)) (node (lf 846763051944411276) (lf 109956263641155) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744825) (lf 963857187447881758) (lf 141300197744825) (lf 141300197744825)) (node (lf 778323) (lf 108861583835156) (lf 778323) (lf 778323))) (node (node (lf 1138699) (lf 3473751) (lf 1138699) (lf 1138699)) (node (lf 1044936280432230564) (lf 6641611572038928285712) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 48933703852041) (lf 7896161325630509187124) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990885) (lf 135251071254566) (lf 1990885) (lf 1990885))) (node (node (lf 97316511015053) (lf 1008885487811190800) (lf 97316511015053) (lf 97316511015053)) (node (lf 3691421747) (lf 7379481339386699038744) (lf 3691421747) (lf 3691421747)) (node (lf 5436465169) (lf 13288128539) (lf 5436465169) (lf 5436465169)) (node (lf 1941738) (lf 1062977066414964772) (lf 1941738) (lf 1941738))) (node (node (lf 87421443301523) (lf 864777994168983582) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655861) (lf 7896017197248293535772) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 9002902895471056437256) (lf 47834326425623) (lf 47834326425623)) (node (lf 3113076) (lf 9076843020541638803512) (lf 3113076) (lf 3113076)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 13221666949) (lf 13221666949)) (node (lf 8191210140077751713934) (lf 117653516156995) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 819750794927980590) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 9076770943156391444500) (lf 6510321741) (lf 6510321741))) (node (node (lf 42333143932933) (lf 3342691) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288637453) (lf 7084369458605781860368) (lf 3288637453) (lf 3288637453)) (node (lf 128107132035269) (lf 1008906378532192310) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 127555697705016) (lf 7852564549) (lf 7852564549))) (node (node (lf 3422724115) (lf 900803493190197272) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 819738700165857304) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 972886381565771846) (lf 5839167571) (lf 5839167571)) (node (lf 1657385142991847472) (lf 7674674293757002055728) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7895918115861830975622) (lf 1008913529518686238) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 7822320292945868685340) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164807) (lf 140753327161352) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248813248) (lf 9076734940747651481668) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 10134610055) (lf 10134610055)) (node (lf 1026919682161262724) (lf 5756068777307456864272) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026937276495052932) (lf 954858784151928878) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6376054863) (lf 130851950936086) (lf 6376054863) (lf 6376054863))) (node (node (lf 43433863536651) (lf 3391869) (lf 43433863536651) (lf 43433863536651)) (node (lf 91277957943850287122137102) (lf 8265042144118633463824) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302231115) (lf 963875879145553984) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 127556637229126) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321931657363) (lf 734173611149213724) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 1008889885857775640) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995510293) (lf 107761266884616) (lf 51132995510293) (lf 51132995510293)) (node (lf 134706416615636) (lf 1062963873080541232) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10330573028832560988180) (lf 819754092724666420) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466539) (lf 783713201815928862) (lf 1466539) (lf 1466539)) (node (lf 6510288983) (lf 1062968268711198732) (lf 6510288983) (lf 6510288983)) (node (lf 3293449) (lf 9076734941847163109446) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 9076843033735778336848) (lf 1597573)) (node (lf 253979) (lf 1008906378532118582) (lf 253979) (lf 253979)) (node (lf 1564855) (lf 7822284265248361283614) (lf 1564855) (lf 1564855)) (node (lf 119311307448473) (lf 1062946278612533262) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 13490004103) (lf 3457359) (lf 13490004103) (lf 13490004103)) (node (lf 15637880999) (lf 7895909104260166680592) (lf 15637880999) (lf 15637880999)) (node (lf 57729796874311) (lf 8265006135112823734324) (lf 57729796874311) (lf 57729796874311)) (node (lf 141302345474265) (lf 114360215797796) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 26939175854093) (lf 864770297789153296) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477615) (lf 6420178589958019465240) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644900102929432590) (lf 1008923970718318668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638257865) (lf 15973843054) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822230220957683957892) (lf 954870333855924252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 7379481341585722294300) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 1153022668803866632) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986815033) (lf 1153030368606601272) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 1153056759033544792) (lf 1409392645)) (node (lf 8117414155484147122316) (lf 954873077803057219) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197728433) (lf 8265105202209998159902) (lf 141300197728433) (lf 141300197728433)) (node (lf 1827037) (lf 15838904340) (lf 1827037) (lf 1827037))) (node (node (lf 11476770955) (lf 3473755) (lf 11476770955) (lf 11476770955)) (node (lf 1044936280432214152) (lf 783705505100316688) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 99135164195684672269221896) (lf 864791189114060854) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990887) (lf 114361021104176) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559503) (lf 734173610880778264) (lf 114910844559503) (lf 114910844559503)) (node (lf 12282405043) (lf 7895990173451506008088) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 14496235547) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449960527) (lf 7674638259462424887334) (lf 7449960527) (lf 7449960527))) (node (node (lf 100615985504407) (lf 89620801486878) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542169) (lf 819740899189112860) (lf 35737953542169) (lf 35737953542169)) (node (lf 103366625961301253300994070) (lf 1062963870396186632) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249001711) (lf 1153055657374416952) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1006706695) (lf 1006706695)) (node (lf 352291) (lf 116553870327875) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 7379562416274619760686) (lf 1613893) (lf 1613893)) (node (lf 761941) (lf 1099008061383540756) (lf 761941) (lf 761941))) (node (node (lf 702640716170477700) (lf 3457393) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 164929965686796) (lf 7822239221555506102288) (lf 164929965686796) (lf 164929965686796)) (node (lf 128106595131529) (lf 8265096208204882935862) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 135252279214136) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013707411) (lf 107212584878104) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741530132) (lf 7379562404179991855128) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14295916691) (lf 1044953871208480856) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 9002839867066505691184) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551422750854) (lf 864786790463569966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516139) (lf 954848888547278876) (lf 516139) (lf 516139)) (node (lf 135804116066455) (lf 96766418878476) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260675) (lf 8781623064364780814404) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 10847144912192639614982) (lf 7084234350616960499728) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 963865983540903982) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843423) (lf 1153011674626949142) (lf 1843423) (lf 1843423))) (node (node (lf 81605370723237347941498886) (lf 3506557) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 1008885487811264528) (lf 131403519221903) (lf 131403519221903)) (node (lf 128656485138570) (lf 8265105220901695832128) (lf 128656485138570) (lf 128656485138570)) (node (lf 7986798663) (lf 17181491270) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525670547) (lf 810737553593761820) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 7896161310237346398232) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 127552476479496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 9076770958549554233392) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715094462613) (lf 98961147322420) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559197) (lf 7084360459103108497438) (lf 12953559197) (lf 12953559197)) (node (lf 6510288981) (lf 1071986463082397708) (lf 6510288981) (lf 6510288981)) (node (lf 3408145) (lf 8781623065464292442182) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 9076870055333542608976) (lf 1597575)) (node (lf 1269907) (lf 105558217089088) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 7822320294045380313118) (lf 1581121) (lf 1581121)) (node (lf 1008925627905638552) (lf 1062963870798839822) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 10268778629) (lf 3375445) (lf 10268778629) (lf 10268778629)) (node (lf 12416491657) (lf 6715326490739862650896) (lf 12416491657) (lf 12416491657)) (node (lf 57729259986953) (lf 8265042163909842763828) (lf 57729259986953) (lf 57729259986953)) (node (lf 1013431976714764496) (lf 96768163708966) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 44533509398543) (lf 89619861979152) (lf 44533509398543) (lf 44533509398543)) (node (lf 401425) (lf 711652309108768792) (lf 401425) (lf 401425)) (node (lf 53331750412365) (lf 8265105231896812109908) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726091) (lf 135256305746036) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830836387863) (lf 1008892084880957468) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 7895990175650529263644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9002984002601856041108) (lf 8560172030501967134728) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852466233) (lf 8781587028970692018232) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 9076897090125446414440) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 1008916274136809507) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620231151800) (lf 810743595539005486) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827027) (lf 1153011674492731412) (lf 1827027) (lf 1827027))) (node (node (lf 13624500363) (lf 3375457) (lf 13624500363) (lf 13624500363)) (node (lf 3154468875) (lf 6715425569931664982032) (lf 3154468875) (lf 3154468875)) (node (lf 110514274869385) (lf 8265006136212335362102) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925315) (lf 130853695766576) (lf 1925315) (lf 1925315))) (node (node (lf 792713258540826760) (lf 810737553325326360) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308953267) (lf 7379508360984463310872) (lf 16308953267) (lf 16308953267)) (node (lf 5436416017) (lf 1933467) (lf 5436416017) (lf 5436416017)) (node (lf 131407344877742) (lf 7969930279830390702118) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782161559) (lf 86866653634590) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719541) (lf 7379562406379015110684) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748167) (lf 8560262102494514708488) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248936127) (lf 1062958376864497732) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1543626759) (lf 3391803) (lf 1543626759) (lf 1543626759)) (node (lf 1400995) (lf 123156241842254) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 7896071250339426730030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 761885) (lf 96767089967126) (lf 761885) (lf 761885))) (node (node (lf 85771370446980) (lf 3375481) (lf 85771370446980) (lf 85771370446980)) (node (lf 61026184060967) (lf 864770298393133072) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906121) (lf 7822320312737077985344) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676933) (lf 118760409858116) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 107212584894488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 7896071238244798824472) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 76974940848136) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 958579) (lf 7969876242132420296752) (lf 958579) (lf 958579))) (node (node (lf 48929945346069) (lf 95662746656814) (lf 48929945346069) (lf 48929945346069)) (node (lf 1414164371210584090) (lf 963856087936253980) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 9076770979996205891734) (lf 118756651761676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3416479) (lf 1062977068562448452) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40133852274697) (lf 3375433) (lf 40133852274697) (lf 40133852274697)) (node (lf 15503581351) (lf 7822104113566684741648) (lf 15503581351) (lf 15503581351)) (node (lf 118210990497927) (lf 8265105211006091182126) (lf 118210990497927) (lf 118210990497927)) (node (lf 1826975) (lf 7969930271034297679894) (lf 1826975) (lf 1826975))) (node (node (lf 96216999387271) (lf 734170311808974864) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384938639) (lf 7896161305839299887120) (lf 131403384938639) (lf 131403384938639)) (node (lf 12248998395249496195084) (lf 1008916274136842312) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577798375) (lf 130855843250256) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525703317) (lf 864780749122306076) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508503) (lf 6641539521041959993372) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530437) (lf 135249057988616) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 140753327489072) (lf 7986667575) (lf 7986667575))) (node (node (lf 119309428007063) (lf 954862082686738484) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362592311) (lf 7822230222052832739358) (lf 4362592311) (lf 4362592311)) (node (lf 5973385241) (lf 91268994875406) (lf 5973385241) (lf 5973385241)) (node (lf 3277077) (lf 1062977068696666182) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335443) (lf 3260709) (lf 9076843038133824847960) (lf 1335443)) (node (lf 1279072873654468628) (lf 954870336271843392) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 175926223028272) (lf 954849988058906654) (lf 175926223028272) (lf 175926223028272)) (node (lf 778333) (lf 82473304375316) (lf 778333) (lf 778333))) (node (node (lf 110511187435657) (lf 3539285) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637881009) (lf 711647911196475408) (lf 15637881009) (lf 15637881009)) (node (lf 57730333745221) (lf 1008905279020564532) (lf 57730333745221) (lf 57730333745221)) (node (lf 1153045214430691536) (lf 118758396592166) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 44533509398537) (lf 954842291477438480) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751783057) (lf 8264852997332330070040) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436465225) (lf 12348489755) (lf 5436465225) (lf 5436465225)) (node (lf 1071986469458493610) (lf 1062950678135504932) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 30238650327047) (lf 810734798842003486) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653868811560468630) (lf 7379508363183486566428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254343) (lf 7674737322161552801800) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862694456) (lf 1062968271663988792) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 10000375941) (lf 3522863) (lf 140753462198382) (lf 10000375941)) (node (lf 855771350710796430) (lf 5235114051) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 8264952088618760306734) (lf 565315) (lf 565315)) (node (lf 1728667) (lf 9002839851673342902292) (lf 1728667) (lf 1728667))) (node (node (lf 1946296333) (lf 3490145) (lf 1946296333) (lf 1946296333)) (node (lf 1053937981793255562) (lf 810727102998806544) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128107668906183) (lf 8265042165009354391606) (lf 128107668906183) (lf 128107668906183)) (node (lf 1597603) (lf 107764488110136) (lf 1597603) (lf 1597603))) (node (node (lf 936845489248256136) (lf 819738699561877528) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339638579237) (lf 7896017195049270280216) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027391120) (lf 1071957873766367259) (lf 14027391120) (lf 14027391120)) (node (lf 7047094321) (lf 1071986464827228198) (lf 7047094321) (lf 7047094321))) (node (node (lf 118208171532423) (lf 963857187447791646) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719513) (lf 7896071240443822080028) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610110881943) (lf 9076842994153359736840) (lf 122610110881943) (lf 122610110881943)) (node (lf 140753998954686) (lf 7969930296323065118788) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 1008922871206674499) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276696404162) (lf 7822320302841473335342) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1826911) (lf 114359276273686) (lf 1826911) (lf 1826911))) (node (node (lf 17043571204103) (lf 3539321) (lf 17043571204103) (lf 17043571204103)) (node (lf 91276186993368266130636814) (lf 8265006115321614434320) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560262138234951729288) (lf 954868679756578880) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 135253084520516) (lf 15369543845) (lf 15369543845))) (node (node (lf 46731190542357) (lf 963877532842246168) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 8265042148516679974936) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 1153002877594271752) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852433461) (lf 7969885249331675054128) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759285257) (lf 963865983540813870) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 8265105201110486532124) (lf 1548443) (lf 1548443)) (node (lf 53332287348821) (lf 1062946278478315532) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 140753327652932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 3391821) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879637157) (lf 6420169578360718196752) (lf 11879637157) (lf 11879637157)) (node (lf 8486466154191170060422) (lf 819754093462863924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1585320401457348696) (lf 1153040261929697302) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 6420178585566483398790) (lf 702640711203520528) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651726) (lf 6420169582758764707864) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232238784583) (lf 7896161336625625464904) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911047) (lf 127557845188696) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626117) (lf 89620667269148) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 711654508132024348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 7674638242969750470664) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 8560172056890246201400) (lf 16577781943) (lf 16577781943))) (node (node (lf 119309428007049) (lf 1008905279020490804) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309023) (lf 7379517371482252951582) (lf 4228309023) (lf 4228309023)) (node (lf 123709622509781) (lf 114358739402766) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408153) (lf 8560262142076933308496) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1138821) (lf 3473693) (lf 1153040265822011472) (lf 1138821)) (node (lf 972878684850667656) (lf 100060793167926) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1581247) (lf 7379562407478526738462) (lf 1581247) (lf 1581247)) (node (lf 119311441666201) (lf 134149948997646) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110510650499207) (lf 3359055) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879637129) (lf 702640711807500304) (lf 11879637129) (lf 11879637129)) (node (lf 57729259987013) (lf 864790089736650804) (lf 57729259987013) (lf 57729259987013)) (node (lf 141302345490649) (lf 96768029491236) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 783713206178758790) (lf 810737552788455440) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3288719377) (lf 702645109854011416) (lf 3288719377) (lf 3288719377)) (node (lf 100948774286038799349235726) (lf 123151745400908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1908841) (lf 15839592552) (lf 1908841) (lf 1908841))) (node (node (lf 7822122132367603810436) (lf 107212853329948) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091735) (lf 6641611578635998052380) (lf 105015777091735) (lf 105015777091735)) (node (lf 134705007206597) (lf 7305739390291907379208) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913369) (lf 8560181064089500958776) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1153052360986968152) (lf 1409359877)) (node (lf 990878240020267148) (lf 109964249628744) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744817) (lf 1008893184392675358) (lf 141300197744817) (lf 141300197744817)) (node (lf 778315) (lf 114359142055956) (lf 778315) (lf 778315))) (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 1044931881714614408) (lf 6715398548333900709904) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729796874249) (lf 8265096207105371308084) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876163) (lf 17181229094) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059469) (lf 1008913528579162128) (lf 114908697059469) (lf 114908697059469)) (node (lf 3557187603) (lf 783709903146827800) (lf 3557187603) (lf 3557187603)) (node (lf 5436448841) (lf 13288824902) (lf 5436448841) (lf 5436448841)) (node (lf 15906717924) (lf 1071986464693010468) (lf 15906717924) (lf 15906717924))) (node (node (lf 100615582834835) (lf 864780749256523806) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558553) (lf 8264952078723155656732) (lf 35737953558553) (lf 35737953558553)) (node (lf 52232641372183) (lf 1153030365385375752) (lf 52232641372183) (lf 52232641372183)) (node (lf 25502318684) (lf 1099008063799459896) (lf 25502318684) (lf 25502318684)))) (node (node (node (lf 13221798021) (lf 3522869) (lf 13221798021) (lf 13221798021)) (node (lf 1335331) (lf 123156241842252) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 7822239238048180518958) (lf 1630403) (lf 1630403)) (node (lf 794717) (lf 1153040261795479572) (lf 794717) (lf 794717))) (node (node (lf 5167620109) (lf 3285391) (lf 5167620109) (lf 5167620109)) (node (lf 164929965735972) (lf 7379517363785671557136) (lf 164929965735972) (lf 164929965735972)) (node (lf 114912455598217) (lf 954863182198456374) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 15839199288) (lf 7852564517) (lf 7852564517))) (node (node (lf 5570207763) (lf 900827138058944536) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864357) (lf 819738700300075032) (lf 64325255864357) (lf 64325255864357)) (node (lf 102158438002440724053245970) (lf 1044943975603830854) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 202317119488048) (lf 7969822198936891752496) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 7896026205551489900690) (lf 810743601377476654) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526425) (lf 7896107269240841109532) (lf 12953526425) (lf 12953526425)) (node (lf 118211661586583) (lf 78074720927756) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 1153035866970128452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 5829855753602429288464) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 963865983540887598) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 135249997512726) (lf 6376054815) (lf 6376054815))) (node (node (lf 25840603750407) (lf 3416479) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318524510351) (lf 79170072313872) (lf 97318524510351) (lf 97318524510351)) (node (lf 5167996939) (lf 1008911876090347584) (lf 5167996939) (lf 5167996939)) (node (lf 7986864231) (lf 15839313990) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516071190675) (lf 711654507528044572) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 954846689524039704) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 108860778528776) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615604) (lf 9076734929752535203888) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 84628054252196339615170568) (lf 864790095440904244) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1400987) (lf 7822203200455068467230) (lf 1400987) (lf 1400987)) (node (lf 53332287348761) (lf 1153040261258608652) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 1153035867104346182) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 1071986467645800528) (lf 1138823)) (node (lf 221195) (lf 1008913531129298998) (lf 221195) (lf 221195)) (node (lf 12819226783) (lf 7896071241543333707806) (lf 12819226783) (lf 12819226783)) (node (lf 123709622395033) (lf 9002803819577788989454) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 84122371432581) (lf 3490127) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637733513) (lf 8264843985735028801552) (lf 15637733513) (lf 15637733513)) (node (lf 44535120453641) (lf 900818886621462580) (lf 44535120453641) (lf 44535120453641)) (node (lf 141302345474257) (lf 118758262374436) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 44531361898509) (lf 89619861962768) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288719377) (lf 6641539518842936737816) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644899552838074382) (lf 963886874261880910) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15638241481) (lf 16376496244) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822230220957885309060) (lf 963859940924637212) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968418967) (lf 783712102170083356) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406084) (lf 7305793433487435923464) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986683961) (lf 7969930289725995352120) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 1071986469256413288) (lf 2483134469)) (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 6715425586424339398702) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810643) (lf 134150351650836) (lf 1810643) (lf 1810643))) (node (node (lf 13624254603) (lf 3490139) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 783705505234534416) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 864791189248278582) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 118759067680816) (lf 1892547) (lf 1892547))) (node (node (lf 114908697043081) (lf 711652308504789016) (lf 114908697043081) (lf 114908697043081)) (node (lf 12148170899) (lf 8264925054926368129048) (lf 12148170899) (lf 12148170899)) (node (lf 5436448785) (lf 14496784472) (lf 5436448785) (lf 5436448785)) (node (lf 7449731119) (lf 1153018272770555942) (lf 7449731119) (lf 7449731119))) (node (node (lf 118208171548823) (lf 86866519416862) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543157) (lf 819740899323330588) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151126) (lf 8781587002582412951560) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249001695) (lf 7674737355146901635140) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 1543577607) (lf 1543577607)) (node (lf 417827) (lf 116561319460942) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 864786791067549742) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 140753327259668) (lf 6241820701) (lf 6241820701))) (node (node (lf 702640716170477700) (lf 3482023) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 7896026197850478526480) (lf 1433647) (lf 1433647)) (node (lf 128107668971721) (lf 8265105215404137693238) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 17181376568) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161191059) (lf 83568118489112) (lf 14161191059) (lf 14161191059)) (node (lf 11363716797751741415444) (lf 864774696439644184) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 16309215443) (lf 140751985139800) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 1153022671488221232) (lf 16309182643) (lf 16309182643))) (node (node (lf 1253401) (lf 95662612267043) (lf 1253401) (lf 1253401)) (node (lf 516123) (lf 963856087936237596) (lf 516123) (lf 516123)) (node (lf 9076798002144061571270) (lf 101164465455116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293443) (lf 9002983993249698086980) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 88859811120685952352403462) (lf 7379382255796850196496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 1008901980485697582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321375) (lf 6789194535126662774806) (lf 15101321375) (lf 15101321375))) (node (node (lf 87420906365067) (lf 3539325) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 954842291477528592) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 109956397891656) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798631) (lf 118761215164496) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136283283) (lf 810733699330375708) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772796951) (lf 8265096191712208519192) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974708232082422267924) (lf 15838806024) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134705476960436) (lf 1062977067220271152) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 119307280507029) (lf 107214463926324) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058205) (lf 7379508364282998194206) (lf 12685058205) (lf 12685058205)) (node (lf 53332287332377) (lf 1099008060846669836) (lf 53332287332377) (lf 53332287332377)) (node (lf 3457297) (lf 9002983994349209714758) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 1153055658985029712) (lf 1204363)) (node (lf 1269899) (lf 105564055650368) (lf 1269899) (lf 1269899)) (node (lf 1441187619047669808) (lf 7896107270340352737310) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 977398781112287384) (lf 8781587005880947834894) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 110511187370117) (lf 3391829) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637880997) (lf 7084261372214724771856) (lf 15637880997) (lf 15637880997)) (node (lf 48933703852101) (lf 98961281613876) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153045214564942040) (lf 101166210285606) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 26939175837705) (lf 79170072240144) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477585) (lf 711652309242986520) (lf 4362477585) (lf 4362477585)) (node (lf 5436465229) (lf 10402988040) (lf 5436465229) (lf 5436465229)) (node (lf 16040943819) (lf 17181868148) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447000599) (lf 1008913529384468508) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 8264925057125391384604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 1062957273326321672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7047159865) (lf 9076734934150581715000) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 9463472261) (lf 3408175) (lf 1153055660595642472) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 1008916274136809539) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231151792) (lf 810743595673223214) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1827019) (lf 6789194534027151147028) (lf 1827019) (lf 1827019))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 7084360451406527102992) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013063) (lf 900819986133090358) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925283) (lf 134152230699056) (lf 1925283) (lf 1925283))) (node (node (lf 936828446616682632) (lf 810731500307120152) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308920467) (lf 810731500911099928) (lf 16308920467) (lf 16308920467)) (node (lf 6510223377) (lf 16375513115) (lf 6510223377) (lf 6510223377)) (node (lf 7449944145) (lf 1062963872409452582) (lf 7449944145) (lf 7449944145))) (node (node (lf 100615985488019) (lf 107212987547678) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 864776895462899740) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 1062968268442763272) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577847519) (lf 9002902928456405270596) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 2617368583) (lf 2617368583)) (node (lf 1466531) (lf 123151745400899) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 8265006131814288850990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305045) (lf 101165136543766) (lf 15101305045) (lf 15101305045))) (node (node (lf 85771571798148) (lf 3408249) (lf 85771571798148) (lf 85771571798148)) (node (lf 61026184060943) (lf 864770298527350800) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769540) (lf 7896107289032050409536) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 127556503011396) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 954852741401444376) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 8265006119719660945432) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 1062926487000285192) (lf 1744981) (lf 1744981)) (node (lf 958565) (lf 8560172052492199690288) (lf 958565) (lf 958565))) (node (node (lf 31337759301641) (lf 954858789453594670) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 1008892084881047580) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061472918) (lf 127552744914956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3449251) (lf 1153049061109858372) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9739988966106397196292) (lf 3408201) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282290311) (lf 7895891089861657165840) (lf 12282290311) (lf 12282290311)) (node (lf 1035945575462789314) (lf 7084369478396991160372) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1843297) (lf 1062963871335710742) (lf 1843297) (lf 1843297))) (node (node (lf 96217938927759) (lf 684626312694005776) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010555477762724118670) (lf 8265096187314162008080) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249052440094493458444) (lf 954873077803106376) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15638257863) (lf 134154378182736) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190661) (lf 864776894858919964) (lf 99516071190661) (lf 99516071190661)) (node (lf 30239992635415) (lf 6715326497336932417564) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771155) (lf 17180983304) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880279) (lf 1153052358302613552) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094446217) (lf 954870335466537012) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592303) (lf 7896017198347805163550) (lf 4362592303) (lf 4362592303)) (node (lf 6510288969) (lf 96766553096206) (lf 6510288969) (lf 6510288969)) (node (lf 3293461) (lf 1153049061244076102) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597587) (lf 3326245) (lf 1153049062452035672) (lf 1597587)) (node (lf 1279072873654468620) (lf 963875879145463872) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1441187619047669808) (lf 963857187447865374) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 761939) (lf 6493929535256949604372) (lf 761939) (lf 761939))) (node (node (lf 13490069641) (lf 3359063) (lf 13490069641) (lf 13490069641)) (node (lf 15637815433) (lf 7822131135164449013776) (lf 15637815433) (lf 15637815433)) (node (lf 48933166948361) (lf 954862082686828596) (lf 48933166948361) (lf 48933166948361)) (node (lf 106994141370981130044981282) (lf 127554489745446) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10035389090457605750796) (lf 954870333050617872) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953460881) (lf 6641611576436974796824) (lf 12953460881) (lf 12953460881)) (node (lf 44535523123217) (lf 12349300792) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906717924) (lf 1153022670682914852) (lf 15906717924) (lf 15906717924))) (node (node (lf 47832447049751) (lf 819744752982736926) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 810733699934355484) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 7969885227341442498568) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338057388088) (lf 9002983986652628320312) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 140753864851572) (lf 11074117765)) (node (lf 999886538786652302) (lf 13086867532) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 7084369475098456277038) (lf 581699) (lf 581699)) (node (lf 999920077649821850) (lf 7969885233938512265236) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 42333143965709) (lf 3514795) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288686629) (lf 7822230214356251344912) (lf 3288686629) (lf 3288686629)) (node (lf 119310502125705) (lf 100060793241654) (lf 119310502125705) (lf 119310502125705)) (node (lf 8929278100447367282850) (lf 108863999754296) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936845489248239752) (lf 864780748853870616) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64325255864371) (lf 8264952076524132401176) (lf 64325255864371) (lf 64325255864371)) (node (lf 15034097808) (lf 891820488761327684) (lf 15034097808) (lf 15034097808)) (node (lf 202317522337872) (lf 1099008062591500326) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 118209782210711) (lf 963877533244899358) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 8265006121918684200988) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415303) (lf 1153049057083326472) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753462083774) (lf 8560226106682844512324) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 10134560903) (lf 10134560903)) (node (lf 12148056197) (lf 1008922877850550356) (lf 12148056197) (lf 12148056197)) (node (lf 954873085387358340) (lf 7896107279136445759534) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6510338135) (lf 118757322850326) (lf 6510338135) (lf 6510338135))) (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 900799095412162576) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560262142083443769480) (lf 963875879145537600) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892455) (lf 17181474884) (lf 1892455) (lf 1892455))) (node (node (lf 46732801155093) (lf 1008895936929988632) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460757) (lf 83568118824984) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972254741) (lf 82472499068936) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 1062958375522320432) (lf 7852433461) (lf 7852433461))) (node (node (lf 48929945329673) (lf 1008901984982138926) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 6641611579735509680158) (lf 1564851) (lf 1564851)) (node (lf 48934106603593) (lf 1062950676524892172) (lf 48934106603593) (lf 48934106603593)) (node (lf 3383707) (lf 7969930297422576746566) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143287027277830) (lf 3440973) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416508069) (lf 6641530507245635469328) (lf 12416508069) (lf 12416508069)) (node (lf 1035945575395639430) (lf 7822239241346715402292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1585320401457348688) (lf 1153049058022850582) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 711647915559436422) (lf 878287698908119056) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8781505959783715618958) (lf 6641530511643681980440) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028331806791) (lf 8265096218100487585864) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911015) (lf 15839461464) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670533) (lf 85767007789084) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 711654508266242076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319253) (lf 7969786148149640167432) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577650871) (lf 1062957276547547192) (lf 16577650871) (lf 16577650871))) (node (node (lf 828746454143238280) (lf 1008913530995081268) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 819741998700740638) (lf 4228243487) (lf 4228243487)) (node (lf 119311441764553) (lf 118756785979406) (lf 119311441764553) (lf 119311441764553)) (node (lf 3424537) (lf 1062968273274601552) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p35989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6e34e862d0d35215e1ea886710ad213646d884ca30f196c824422b842208aa8c2c66f0d29460e05580fea2d3014c8b45147a0ae451a8c0c37304d945fe2018430a2fb0b3c39a517b8de23eae21f846e9f433eac3c987911f413eae7d58797205145e621f805b08e145de19683e89f371e243c38f9aa2eb094c37f86bea2e720843f0517182a616e42aa516f8eb61d6455f481b903645b647087e2a2d715d431f5169887e11bc46fc07b10df21bc46f87e0a2cf004400b80fea2cb15a48b1c8e91133236c44c5161888a132c01d8462a2bf1afc3a5863ea2bb1b4c38f515b89921c428acc3ab076632aa8abc3d510b623c4429515587ee10623eac8e50faa22dc33e515387ee106a8a8c8e911b31e743ebc7d711b1453e32387a2a29b10f422a514b91be21ba8a4c6f30e21451e1e38184a28b052c0c3514388263a7a8a0c1af0ce6091206bc67508261efa069c0d3000e035a840c40b210144ce899867ca27f19c43bf87bca27b08341fe8193046944ee10683ff01d608da89cc3f7083944de323865f226b19fc899c41d224722f445f88629d3f084c12044fb8cda3a7a27ac4f50c4213ea75cc65120c93a7e3e184070f7d3a66333820d032a08cc21dc5af031f43944084189831200240c7443988760f5c21c47cb808a117a3e4c0030f961f22729c71709d937ce05780d088ff01b423f47ff91b61ffa23fc4470b9a1c0423f4d1b88221f023fbc6cf08b90416027805100a601340258117020a37ec72d8eab1d320bac1448ee50fee1c0c775878d050a3afa3fbc2891dca094c142827b1d7e0e443c68eea820b045c084804f00a2013402584470fee346c6f98e531caa0bac382810508fe43c4339840b04811fde08b811900a2013402587f71d5a37f474d82eb051243c41428ef107223b043c68ef88fef045c0848051009a012c75c8e9f0e0a448c14291330fee0a2489a8e00a2671c14142912305d644cc89acdff0f2e37e2891c44722453ae62238e950e0a3ae2899c2eb051238023fbd0f10e0a111c08281bf08fd1f4620687ba8b0f1f443fb457b8af6161c31f500d865a0e527cbc04503153e468068f8f1f221e2c7cb500da2663ff43c7900ca2671e5c3c69004a263005c0e2512f8296072274fc04b08f23a7c74e4479888e11e274fc04b224e3a7c223913108fe1c0489751318096449c74f85cd225f1e2c7524eb9a24e447423f8eb1096e1734757878b1d7144b62a4863e8fe723843f9512b8dba011c230512991c2206a23cc5c1096e11e2893c4b9224b1bdc88e51238b8212dc23e481f829a0fa23e9c7d3103d1fe63e987f8816f085c05b5121816603fa88fc44708f14476223847aa2371bf488cc70505f14436223910c8fbb205c33f87dd1181440600b81cc901b4404406511785de0fa288ac7d91025444e17582a8a223231c471510f84f61bfc38187c0a21b1c1423d510b84a609ea884c75b0ece3d32883c151038544160a581c2a207198432485070cfe221e443910191e222d287fc17f02da008287ec16902f20082114c65b045143ee0a883e8a1f31c0487bc44708fd43d6874867ea1e7111c382847ea1e3094c382827aa1df0fb421b50e38422438a463c8f1110d1fd646387f4a1db1d243b248478fba211a875c8e110d5227e478889e911b200c45b47d98fb22232416c8e7105943a683088b6a1cf227c47888e2a1cb1f5c45150e387da08aa870c213042e03fa86fc317061a2aaa86ec7130e41433618c90cca1b7211446d88e8a1b31bd438850d787763aa286ad0d50f221e4c76150d59d8a1e5477e50d39d963c0c3cb8f08a1a3202447648cd8fb22332867d061218943361e38430a0ab0f0c82a50cb84aa095c1f450c98f121e1c76150c78f0e1e1477e509987ea4262862c65521871d6c3d350c187ea422a85fc8c9083542f642e880391ce200a85dc7a90fe3232420c47db90c6047c3ed87f0a17303ec12150b782a6090285ac449089618fa859c325069942c62f085450ad942be2a285aea15b418c3a350ab862e1072854c3130839429e1fc90a586264252851c41b214323243d4509f8caa1ea284ec0e120bd426e1fc875b2133106c46487a6a12f082c32a821ca12b0ebc3ad905988321e94464d06110b91f7e3a188c911961f7c3ea888711ca1ea430e9058a1270ecc1d78b34a1230fbc0b99048a11f08ac11383ef031542361fb83f51881422e192837ea1130efc10350878caa1e9a842c3c5210705ec1045081842606b4120507f878a1d9a83ecec3053a3bf2194c32906fd41ee3668710a0f31b6423150779032208646f8820a0e703ac83950758172047a839c72f1c09230e070866920bd040e081800f020921963ee8864907b1f7441e47c78f8e230c34f5071877e0224837c1b1040d20e64678838906b23c441a506d82960082835c213048541a62a48592a0cf097c15450658e861ea4831c8cb20c3239c472505f841a0c5c1fc841d046e417642d905b91e2203240ac8bf10294166310850aa0af0f0482ac3eb0861414e1fb820b060a107405e8863043e20263ed8808a0a3082c05e821f0fdb047c40188e70fd9413e290904d8cc219fa114c21102ea08a2825c6b30d56084c12081af035a1e0a824c2110451411e105864904394116106866307f208d2821c0a104111a0e186872f0e891a06341861d0d01107e1d383f5083d) (ReplayFast.packedGroup 6 0x3e5a92dc32d06c5496615c86be8b1b163423252578d561c7a92ac71924a702b415e5251880a10da927c6f323e9493620683e8a4970f6c1155249870a0722923c6fd21ed491632b8590a487104c920c67520d548fe0b78154a47b1b149044cbba47a305c0c98cbaa47b065c0ca8bfca477065c23852398076443a91bc3ed209148d61978154a46731b40cf8c44a46319d411f522f8c6e1a52916c66f047d41e62c69078a3a3018c88f51b989de4532887c6cf08c1435642d841aa1a702bc72950c1a0b608d285cc6e504d5423e37e847c9f371b5423048f181920082473d061213d238620588db8cde41aa467c7c30871231632c83ef045521ce32c822688af21cc22b826a917f1fd400147058e0a11f245ec6f708f922ce02891d0916308448dc48af8422423a438c6e910e122b6129910e91574354869437180b60dc2454c7851f350876105821c846308341184237841a08da12ec24904b9087e105821e8437082c10d4451887a1142229c43d08a5229e1d090c08473083411c4235841a08d2119c20d046509be125826e88e310fc238426b849609aa134c24b04d1219e20790b888db10fc23640a990ce02a2428c86710a1205e43388169017219c405483f917e20fa447c8bf1179220e45f888e90b322fc44147e790b21f9a3e7c8b30f9d2206467888090f3233c43c47ef919e1fba422c8db10891fa647387e887ab239c1ea487d91ce21f2420c8f11081212647888488f9b23843e6469f918a1a7a315c8b10c55224e455862a90ab22b43154841914e18aa41fc8af0c551fa6454862a8a8f224c2a343d590aa0f52195c84106551f3641f832a81531fa405440038f9a000a3e7c7cf0005477636991dca4571acc39052038422480a914c6fd08ed489e32c9184a39b17f48e651eb80b647aa1cdc44707351bb624986eca39f111c8e7427b84a609ea8dac251236945c62259170a2f7016c8bd514184264502729c4491ca544ee334913a8f9711143e5447980da11e23fbc4450fed055610a8154857b095415e44ed889213b2112c2110449089e1088226845b0844116426584a2099222fc44508bd1196222846488fb111c23e433984ae0ce22aac44b0aa908fe109823e848b084c122423d842608f2230c44508c11176222845ca41f1c04907513f881a44fa878c06f21e144ae222912aa44b0f941f08394a44715242e75221834a0082451c0ef00410d561aa83e890d7018c414c6fd2239159636a91fc88df0cec0c5445790b220a222ac033087e208c41488e110b221ac439845508ae11c423785650ab61994272862b114616ba8e2c7012389225e4738896a43f42f420b50f380de43ca2c4c14f0c7d15f62c4857ca43b092c16d826aa41310f422b426d849609b2438c24b24120b6c438521b8df647d290cc10b00f5463603582530722463290bc02703be01f28efc24b23bd228e45188db11554856057863ea42701a487b521180ca07228fcc7150c7d172e2e591f88af315e431f520f888e01b42e6847c88f7111c031847a86b307d41ac51e18d9e4782906c66d0d3147862c291e090a723c442983d4a2b71b3c8ad51f78dee47da905c6cb21b9482637485031f55481e359873486e30dc48f5520583f200e40514599880e415a260c4470dee130423d45958b2a18bc2cc4463888a118a901c65b044d48063518734a3ff18ec31b85cea3fb1114020846086b3170c1c681c686a70d641a983e880ff092c03f51fb8d5e1ac401051f78d9e47da8fcc5c50c7d1bb602986eca30302ac09281008ddf005c06a40818496014403fc6ef2301000603f8001010147de2598710a3eb1c4c39a512f83da44ba8f9c0b9027d478622291e0a3e3200c407516da2da21aa8f7c221031947b62c58764a3c301148f051eb84961bc413651e9882619d43de51e18992118a438c87123c209aa376c43f0dda167423851e78826479633a8e9ea3c71e0c37d84faa3c322cc41345bd8b7a16e62dc863ea3bf0b5413551dd8e421acc3b245d7887a1b142ae84568bab175431a85d6a21b01bc88651db8c0247662a485d2a0f3111483c47e591661f921cdc70100c611f21ccc39907be0e6a8ebc0370246464a469c76506621ca2412c40720a91fae41288d30fd5475600480050385474e00281c4a3a3092c135917300f911de2238476a39f01a423d436b84be060c1b4c36b07b20da28e6c657239719ac34a51c9835e19cc2e951c782ea196c2c951c58b7e11da8e1c4c50d9e1c428e0c62d237f10343de41cb839638840ef8ec2839707740f18e28838f072c00881c69d273c5c74983491c611dbe0a581848ed3195c30486948e531dbc35287688e4b1ca43518724a37b194406088330f5146ee475882f919e20ba8dcc2270296423a419c8ef0592219c41951b785620b8a8dac6dd04c915f62be863ea36714948d8c3150fbd239617188e511ce20da8d7c7490ecd46b63a486d90ecd090e1ee83d70cde090a8d5d189234d09ee205840f04f546a632c91a78cda1a528d2c4090725468e0a581c4a33f14948cf51a190fa239c444519f81c61cbc70b519d8a4a14dc2978d06a3371b5486e42418426101482b82412333052c0c5519783020d9a8cac0ab01f9464e05580d0a16f084c85b863ea32305b48c3518f84a64636381827aa3171f0c34d5189888a195c23250fb880e10da34ed0fb0481)) (q (ReplayFast.packedGroup 6 0x4c2aa19c1b9037a0082a18c5490bfe16421b0c36127e950be3229378a85b102c33981bf1d3d50ae35686a10ed550a627084d90dee43daa13c6492811509620581ad0479508e33981af047d5086283941f8fb22292a0ec673035e3a7aa0dc40b037608f2a0cc6492812223433e54178a461984a0ac6492812223433f541381c2148c11b880d0d01504631d86370ba5503e11b940d901a19f2a05c60127c9502605e821ea80f3efc6d584891fc15016326875f0f56458c9fd54038e2a13b2a00c08527ff0c6c09e53fd8b6e18fa9fdc5450bc615b29fcc65125924cea9fbc30527d94cd61ed83d704e64cd29fac6db04c90bfe29d813c85f70bfc1f082faa7e705d490153ad87de4eb29f8c64527df4c743d453ed85620b229f5c54510814fa61388398a6bb4d743d453b58efe4ed29f3c3af075231e29f2c1750b214f8e91282f88ab3156442053e181b204da9efc6d104c94f76432862aa7b710443df53d98626106296bd2d726e54f5e83092fca7ab196484853d38172055c43953d185fa0a1418053cf8636049c17e53cd8cd6181434a53cb880e1f0c9de53c98c8e430a9e3d26702794f16158830723794f0e2a88154a7830fb4866c40321992b862908ae0a77f1a5c31785d2a69319641f69049080e1f0c336934908694ef61f583c308694eee18482b1018e0b229dcc2b101d60b8a9dbd36d11d14ed60da8396a683182c9a053b38cda1a5a9d8c52117854ebe201831d08614eb60b98224907b0b8c41e850aa64f055c993538788064e1a972d2e50ebe202c477933aa53f0ac494f53ab829e4ea63a58554a5b7196496d920ca74f1d3495553a587d610d29d1d151210d4e8639584faa41b1f0c906539381724e4a9cfc85310560b1a9ced39905c54e6e29d9012a733205441d50dba1b60d2a9cbd33b0437434410d52d98cae4b628c3c3ed230d4e5627b86270cf14e4e0ab8224a72309c417c538f87b60f5c1ec827105f21eb41ca538d864a0e941a5538b8eb61e929c4c6430bda19e29c3c31d20a94e162f6856ca7070ac418482c8a70319443d4537f87a20afc1a5537d86260b241e69094a6f710641e5834ca6f3139427b537781364dd61e28208a6e717843ac879ca6e315142f085aea6df19b43e0536d913215b29b5c77506fd09e613c91a4a4cb1004932536991de4bf29b3c75b268d4d961dd8430a6c70cb41b353618fb2142a9afc09b04114d7641f88eca6b71fc43d34847908e22729acc32526af1d7c99553558c9a4d4e3ce92d70f4d4d46272934f8f524d3696884f0a6971394278534983f61a5a9a3c325265508e61fe8667033e1dd411c837f268b213440853438db211829a0c66d25bd4cfe0818e0ea67b1d6c99dc6510f4d4ce609391a6a66f15340aa533581ea0bda999c80b11394cc643288dca65f41843d3532d8cd203ac11c532b869a211447487a6a65315242e853278ea60d9a992c66b0c0a1a5a991c4e50a1548ae352922aa64314bc75c531f8eb21d6c649531d91da4c6e4478678a6331934861531786ba1ca298ac06d22094c4e3379080a623427c8dd82c6a5c7103c971530f8bca1a02986c70108ed4c2e0ad821ca6131b2c38f86ab0e214c1e86d834ca60b418486153038e3613b2980c64d25ff1d643d352fd8eb2421a903d1e30df6481a97dc18120914be62038434a5ef22642b452f5863a100c21b52f38bd23fc2978c40305f915de2bb863ea5df11a42d952ed8cb248da975c19706fd4ba61928852a5b319ac96c52e7a5aa13ca972c64b018e058410d52e381ee236a970c60b25bf195c34b52dd878e0c7c21c52db8f86101c32c83ed045604c421b52d98bfa1a5a41ec83d11214b5e3eb88e8a5ab220440352d38e0211ea968c85911d94b3e47487d70f414b363ac9022a59713b431f52c991d6220427b52c7808a3e6a962c6d324561d9a961cddf1bca1e546f752c184e20bda95fc7d90a0d4af632c90e2a577196411552b980da447a95bc401077a10d295ac05109261bc403e886f08e14ace0f591a2a56300f40c68211044618fa957c6d1229141b6032906ca55b1bc413552ab829a0ce2933c06724cd041603e810500014aa633687bca54f01a441452a5807e04fa91ec56724794a8e3ec8854a54300f48f7818d219623c294fc85310560b228bed17d04d54a3635692068a0314048b4526b804e127c93546dd8dba4a323f2c82709021f9403d446f8d9211ba94ec67320d547be01e91eea53722842d552998082117a94bc6dd008e119294ac40120a94a4e38c82bca52310a41f45219804a013490c528f82960d6c0c5528d808e118a2ddc5bb0b6a18fa40ec81d04b94a2e2c287caa5131b3c26291fca0f3011483c528789ee220442a52778d9e49da8efc6eb23bd4a0e1a39282a24b01b489252858d92453293cc6f724f14a0e363825ca3731b248dc52818dd2009408c84ff22d149fe1968396a4fb1bdc8e7481d903a058a93dc07b22e609aa93cc4b9239d49de2598460a4eb100482b527380660d1412e52718c5a174a937c1a902a918d631a8694a4db21b43e9825ca4d7157c904445788ae11c2934c03504b9130603184c0903b1fd440e446f806a482412e855708dd10963e284250f81499e17a86ff2215228e0a588a32345154e2a9874d02a915e62c18578a4cb0ef42185263880210ca930c67d24bf1fa445b525d8296) (q (ReplayFast.packedGroup 6 0x7d474f555f87f25352aaec70b0e8d556e0d984750ba9556622784f4aaaf218420b554d90060c44aa6555582f60cbcaa5555384ae531aaa8c7a921a2521a1bbc20d20b620d41bb8852a44306ac91054fba9f61072a81c1092a05553e15882c6aa9b217420e52418826036492055158cce5452aa5c1a5266d552682e8234aa8f18042a491c6aa8b0c8c429554387fe08daaa0c6552a620872a9fc607040d54f62ed8206aa1303eca84553b8f8a47a2a9cc77f072d54de3ac85f526a954d69c092d1298954ce12c8362aa634344843552f905e201aa96d529275946568ca8005232554ae3a987a6aa5341ac05594e4aa4f19d48405525a0d602c4a7255238eca0d9aa90c16b02fa0082a8fc0bf1102530aa8ec3b307522d2aa8dc3e505f1546685e841caa2f0fe41d98d4d29215456a8a841ca32f0fbc8cb5515a0ba08daa62c651298953663e294d8aa270644102551187ee0fe45f5550fa8663a7aa86c8ad00ce4902900c6a1240149661f283db07ce4962a85cb71033e2c72a84c0f90041541e0b38020aa0b3a7c85b81c8999f2d2c66781951809540e39287c50a7e467480955018ca219545e854c7865e0082688cd11298d4e7689d83ff27390dde16e8377046153263be94c8a9ef4124a7b822aa4b3432c92c83e8a9ff0c8c1f2837d04ce0c02a7ec3f907ea3012a78c3f729e153ee42e94f9a0c24c02a7bc03d01a153d61159049007a464aa79d0bd084152de18894b6a9e30fd462554ef82323732a76c33107d153ae35286a10f05309e0818c26a9d301ac4564c279bee309c63780e117d5309e06f80e3184d539e6a6913ca9cb3a7c83580650201538e82e8416a9c3010423254df802e0722688cd110f8a339c29294dd8a7e3beaa5cc05d246134461cf87c5062e108442d885d10c2416c83088cd0f52187432a864d076e0f1468891c516162ecc5eb913d0a4a52e45c24d1196de3334688913d0a4a30aca5cd4b90e85536e3e28f12a9b30c8475d54d781620af2a6ac0e10cd208daa69d1e928d6035aa68c53f233a3bea1a8c35107d1533e33a84130f8153360c0822ca9971ccc35f54c78e4a531aa64c7790d7d527632d949ca98f1f1465185250a7e404aa62c0c1298714649bc54c18182047aa5fd08702ae1d4c2ca53e58c1a4f92a5ec667046d52ee0c98230a9731cac06b54b7a70246f447783cd296b219420e54b388160fa28e2c3ef238952c60cf8667046952be29790ad270152b613082aca95702e411554a98caa5022a53d09f0caa4344a0454a581820b22a46c859106151960b983ef045944661f79048a1c3438488c5437842250daa09c6612825237e24988dea70b190c9c254498cbe5232a17c05328c94ed620693b4a8171524a05540181ea500299ac515285d4bee3339448820b009408251b9805e46e2924c1512491151e02080d08657110c2a3420f849e0caa054c20f01511f3612787cca56704b4a315285806a4a12956c05b255948f618d9334806700cc91e523980be4aca8e2c65b25f546d622391c49f43101446d4f9f9f421e143c6878b1f3d219e10988668daf0fb411443838dae0e0a2c6c6d90b191c16266923880df01bc3824047808e46d2a51c40528395286322852b0cfd511e3299446a93f19bc3058696a93b412411580ab21fd4c9e32a880320c208749939086a93719340ae821ca34b09c48d251bf8cda46faa10c653284152663e280d6a92f197c324867ca92b0ecc210443b887608d2a49c3ef045122fe053802d117d524633381950469523e18a9050a91b177485752c188124b02a45c4e50c9618aaa44c1ad08160e4aa43c655043d508605f821e870700fc132438187060f2c1c0427b84f63a7a8f7c6650a8a50842d646ef807a088437791eea173014485c458d808a1632a42c5fb0bf217ac68050e180d24382a41c31b22155206002911ca8ff01940e6547d80ca041aa3dcd231a5e121469343498d9200d41a4526d813e2462438c05b10e10d2691e834924d945f6378805b104245f2a3cc4c51f3549ce3649272a8ef51dc534815d14fd51de0b0815f14c951d6108821728e7001406a50f5a1ea1ea2a38c77f073951be37f91f4a8db06d4101523385b6140c9198be4a8bf085410b945ea8d71bec39a5217a2da485a870c12d21c151a6240807a903b1b1c1a4881ca8cf031c55d546589123eaaa31c2ed020551860028106a503019c0834d4da0ba106a6a3c82f10c135161f186390f7d350e2479280917f22fc0b14d4183b2167c95a4d3f9a7e351c243849d1a8934fe69f8d43092235026a3cd4d1a8d517e35386a90041131e36a803b098e1182698cd311a4535362428d4ca80b057ca02545d9a6a516e35386b50e45114e8b68452a8b31bd43e0545586125152a2bc8e7116d51561898aa886c3010c1b048df80a6237c376511987ce0f8c10b8213020e44648e754538fc601daa28c1070269513e36b90dca89b1c9469a51fb888a111c26e4823904609b23e9c215042e47ea34fc7d30d3d206e40d80769a63349c2438d30a29b45348b6807aa81f198ca07544b87f2106a25ac4b509660a9aa24c19504650de61bc82dea88f031c10f544582f60f1410254438a2a1914063821f25aa50ba369c6d50da6163aa20c647214550fe1fa837b083650f6426885ea8771c5c31f543984aa094c17b54378cb602cc31f54358c92) (ReplayFast.packedGroup 6 0x1940e2547f82a20fa207ec0fd28fd542eaf6950aacff0e341e44151871e0542453c3f5114d37366e68d61021637daaeec0072bb959f60f88e9e81ff001c00280fe81fb005c00880fca2bf42d48af567b8eb64e8ab3cc257003a004c0e2839c854b0a9415180a10e214f6e33893da82a305443a65677878a097c04a82a28e9b1d3419c534587fa4d12b3ac20b041a2e12b10c1a72c4159ce1d093192ce323248aa53a587824e92b37c8e3213d543e339950eac4b064cb12563f82b658fab36c67323b159ae3ac8ca6ac270b0c1a3833d2c2559a682d9490accf522417594249e5f0b6c79756658dca1bac3a056638e523c5ab30c89f0b59597e2a2844f0ad1597615883d4ab070fb49285205864a0e8cac144d189a24812b2dc3c7087159668309380acaf41843d28343905a0f541a182c6a02f404c9629016a87300640099438acab18348215653a19e2174b28c3af0841229e1d088a6ac9f006400980fcac9b1dd42f0879cac97005c0088100ac931a8c3b352e987f64ba2b23c77f23b559163a78551067158a6b229629191959161d783a519690cd619a8394ac870c941a5543f864a0e84a1f4337866e0fa2b20c75f0c9a057c995536588024d92b1fc15f17b558f6b0890d1263158ee1d690bd261558e612882530549586e1e883232c35033e01b80cea87b1954a1e5637ac5e3aeab1ac0a104091f6e3ed8420ab4f01cc12c95a69167124c37888b2ac6712042a0563181c24beab17c0d705da490aabec40d2af958b61dd8432ac5705843ae834cac530ea4640552fa70654bca23562784e24b0417d95e187ca5782a8dc23303224fa48d287ad2a3558961fe884920b60dec118826701b20bda1bbc3771009588e867885d075e106ab10c3332349587e1768320ac3b0fa4949c2f32525236647483b111b1586e1ca961984ce0b7ab0bc0d723d25856825946aac27215c47787a4ac070c54a8fceb3258a3ada172d51f11d50b8617283cd05c150f6b0190c4914f229ca1e8416ac23193c0b0821ca6af19540b09356ac1f0fd420d560da84243449c054b187fa52c2a54c7592951582e3508766ac13054419c5607900608729a2c19f0cce0dfc9a28234ac0b1b343b3560391da202498556018caa4caaaffc4bb0ba157f60898d60a9971cc4a655589ab165624068556b878a55aaafcc005030d562e007800501a155a612f9568aa3b5474afc4d1189024a1216ec2dd2b160cec0848d10ab170f0416e551daa3a562a16ec2dd2a0557ee294844f09eb13d4968d2d127010b7616e841107d60c6421855f9aa3a32d2afbc7251e2557d63ac92ceabe7187c2d755f188e6137aaf7c6d10d9a0da2af6c197032630b246ec6b30d561e0a428c85111b9098e13183688e074f6c3dd86710e061e0aaf0c7ad2bc157ae17983e8abd309c415255e784aa094c17c55e5862a0b248ddd1bb0f49578e33887c0a87303fca1c55e185e20e52aecc1bb036e0082ab5c32d2ad5571e01e803f06d10b7616e95c702125764a6c55df8f2235caaeec005020157661e082dcab9b19d4a72529381624a4aae3c3c12ba534562fa8d14ab8752e405155af90065022a9cc413037e54e2975c77525d555ce1f78c2782fa55ca16ecc2705ba1f12408c81106ef1ffc0f242ddab864714ad7830f056246f416e87251a1657643ac8ec72b8e0eac2fa8cc51dfe50b430a42ddab5e0c3c15891bd2b86101c61082b1237a0fbc10880df07fe5734471905b106a0ddc11882dd0322099cace8cc4abb3471484893ad0c82342c05c87592ba9573610687a90f4a18743a98237101e20b41ea83232b99291e5238a4b0041573e4719300984f573cae981090642309c06b91e90df65762613c109184d576e1b186db06cd57668fa8f74abaf0fbc0be8369007e0892aeac2c923761eaaa59c32d2965574e188830718ad5746ada8ce0a73b0ac49ce54c18a325302ae7d5c307de4be2ae6c36507d2096415782c6ab9717cc22795c98ad218a427855c796ca0c1c15895b4ab8b00e40c355c3a94e2e5c1588307237a2f42ab8c1772ae1570603281c2ab7f1994463889f0a1618a42d74397865a0e5aadec64f02ba17d42b955bb8f06533aadcc40520d556de0ae9368ab6b4cec8dd94a4a73b1cbc9ce55b3865a4ed2a98c807105e0b22a54d531295156c62029054ab5f31bca9a8c68ab5b06440f255ab8766258aa2cc6f328b156a618b8420a17b42f420d443b8eea1514333843aab4f1c1c154559384b2564a030c05d00c20bdaad2c53f1d5909e60d88278a7f705749fd55a3880a10d2ad0c3df0869567e2438d9cab3b0cb41c954b980be52e2aa8c6552aa1566e33a8eb59d3e01948354e959d2a37dc16d8eb4ab33458c3d155978eca0d92acac0370145564e0ab8362a6d3425c4059368ab23155431f458b8eca1afc2c590b4ab1f055c102558d80be0722ac5c3ab16ad562600481c8ab0f101482b558580c2463a857c5e3215d0e5e0df8396ab07064c1bf54cd8cb65332ac0c3f5074e106aabfc7c51d9d543633a84132a1955f63bf87c0aaf70cb420583e90cea5492abcc17b06d155de2978d0caaeb1c2c3d0437781be0ddaab9c25f06c555c612f8368aadf104439982f90e06533a3f6c0bf0fd9047e292811eaadb037c82f556b84e25222ab4c17706c5559e3958771299d55960208590aac7104c33a952caac3)))) (q (q (ReplayFast.packedGroup 6 0x111c26b84d904321a9c00f800d0d720284150809f0532061c49382dd24da1d9c0c2963d0b2a297a0c3c2190d6a1a9c00f800d0d725c8c0c3876506d21c7c92b8a432c7a27ba92bd75924ad49b649382dd13fd495e2228ed8928f11149369257116e41844a39659210e1d64521526d888e1984288844509b214dc93654bf8cc2197c52952578caa19f42888447088a136492b8a3f0a5a24642fc809d12a9495e2918515122617e404e894c945f14842958a3e928f200c83094bf212d13f65178a39128e195427e9257116e5d5433f8a27944e1454515575989de5542868d0d1213d13f64a384471dc6515c5178a390caa1a0433e84fd14555d2e4019061212e159c8434a2f928e5c8c5178759128e5c8c51786a70d72111484388ed1012425c3b2974b1e055c8e222844b0cae5c8c2c897578ea6055caa05723888a112cb914947944e251c35a86a70e3e5cbc69a8a3914661a347894a338cda42d24a3d7591466251cbab57598cca28aa4a3c6050bfa251cadb8a2eaea71a4469d9752aeaf28e4baac66114555d4e342868b2169157e2ae855f2a815d462228edea4af41844018445210e425c3a981570ac2165451743738d42495a134c37305aa09a291dc821229648ec136574f9d5e35ac0888dfeae9b191c3d4574787da5272733d7471dfa3bbc2468ee28b43399c72d85a11dd5399e2cf859d1ccd388eba58e230aba38baba5c5610abe3b6a9a1c5912686164aba4c52b0a4233baba3d7471de2124477057478946122c77257458cae1a52947c8b7209d42fe85f909ea4f7045c028927a8a07010c94740a780a2042c28180a6a7cf4f9c65583a519055d0e01f9741824a464ab9fc14b03de0722b9ec025023201eab9dc5c125715ce600784ecae6f202ca1057358d1616eab99c6d920d109ee1c4827aae63061c9de818cae5f14ac87a572d87da089237fc6f30dfe0a9ab95c15d06ee526ab94c3f7061a1072b93c3f90cc644d29cec0eb2739583e1d4960e9c8f19bc2028e9e9abb391c6dc81e11ab9391e0f181dd1c8d03b602e80a2814f029c16d80eca2f300a403d47c78de245e2374c6e90f8d5c969718734ae47195c2c7568387da5a0ab90c63b0c62163ab8fc5310a6e2b7aafcc0112bf15c761f5970108695c6e2fc8680aa1f1014a87571986264162b8bc19307fa5032834c6570bfa41a28fcc6550cf243a484346d38da647e438f51f1a12e47c411a5715a61647c4a4857138eb2194432f9389265e22dab88c40f0cea490c74f81a52a115c3e189970da1421072b85c41b22461a02b84c6f708ed5c1e3cf873908315c162908a88ac43197c2f2867ca76f4c643af93b6a7cb196c9f250e1a54e4382afec3bf2c4155c61e29570aa9705a4aa555018c8e5402a4fc657293d550e0148e8c9147019445150f58c8e43d219bc215066d11f62e0847ca4df49bc06a54739b2612646da507986ca41e41b1526f802e061a85ec00f28e53e1e2f68b809b9b42f410f4dc782ce49ba6c3c3f92921356606f954288fb01b423e410d9b9a04346ac81171b8d0456afe81151ab204746fe42bb85761c726c2cd85090e361a7becf7d09123e1ab75d6e91b265bac6da57038c7618c42c9570187be0f5c1b256ff82e60822b7ec6812df7448c21056f9802e002406856f7829e061a8bfc3eb22fd533605883e8a47f0fbca66454d8a9a48fab7ac54d03995bce2508fbca967084ca5956f1aa424122b77d327116d5ba6b748fc909123fa2b76d6e91b265bae2438d9eadd312542508fb0adcf571c8c9526f8aa249bab72c311060e2e2ab71c1b52b395b86895845d0f961b641b456df8d9e118ab6ed05d083935862f285ed1851046e08d8d60aaa70fbcaa9836706ca0944a9056db84a2094c1545655878a05ecb2a56c984a25b22b6cc6630fba08cab6bc3c502f6410ab6ac32d2da710341c9523f865e48fa937c32f24dd5b461fc841c822b57f408881151ad15b3e3b183648b033bc477b87931d8115de2c08576ad9b533c209920f1d3d541e01e9506ad974c0463256c984a60a8ab63c803288d5b167ef8ffd092a36a2b61c40d0f815b0636a845cad7f1b54a7056bd873e106a19ac40d0ef20cd26aac17700910436088810d1aa90d5e2fc8356abfb37dcafe8eaca81b198ca06823496db030405e8b7c86af17942f68b6c86a30d5c1a8524d865a4932a77d4eb21d9046e08d8dd3022e35a208dc11b023a35526b0cead29de3582b5dc5e50bda33a2b5cc1af0c0e1742b5bc30515595ad61f78211298f432ca6383e8ad67018c09e4ea385ae0b4c75156b191921082b57c5ed0bee2b8ab56c66310815aae35686a10ec9565e12882572b2d5aa62fc85ed1631565e35d86a92b2d5a9e85f9300ad4b198c1fc96a38cfe203411b56a18cc64fc2b4fc5ed18395a761b387492a47576ca91569b911e1a02b4cc3a914d55a5e32f85aaad2b0eac56254df801e537ab49c6b90d5e1e0ab48d0e728915a3e008800503190b661ff820d05b15a36293955caa335464a2353ff81364ffaa97c0c72a5d5a2e1ff9490abe757cc861568985620b7ab43c06b0ba158b61de8438ac031d6cb0042d9a0b62124429823105b20dea9d3d3a707d1534608494d0aa170fb4b164ccfaa16333a87dc3ed21f54e9620393a4ad0b1b6c3b3566b8eb659aaa05c65b28155a0e32d822aad030eec1e08338abdb) (ReplayFast.packedGroup 6 0xebc1d489ff141e06d4308949313ed1dae7e881870ed60efc936476b83fa28e43b58601077e35d23b5c33b0d4e1ae43b54e7b830e1a9c35c8edb03fa3f4419d83bf24da28e46ba86010ed7297c3b5875d1cf535d650786af088e1ae42228a630f061dd46ba8edd09123baa73dc447088a35cc73d8ee8a4db283c19d86af0d4e1ae4303860d14c61e0c52f876b0eea1d7478a507f8eb24d6a76dd26d124e288c1d7833b0d4e1ae43b3875b1d9539ee2448eda9c8b358c75e84891d7d292e19283a50eea4d12493c92713ef1ebc4cb492793ee534496e892693ef055c525972d01721b5c52f89f71472113c29384f493ef055c1f690490dae27da0c3c1571a7e28e40c380a1078e08224bcc3c72051061e5118e45138a34fc51c844b088a061c9f28a5f04324c04477886528960e7c1d78978830f34fc0c389968fe31fc498c4e45aeda0e7c0ab86a70d7211147228a5f20fe1652722c447089634fc51c96b914c61a9c35c85570eb24c043b288e90fae39142f09373035a3fbc2d48e7aad7319ccb5c576d9a7e28e4bb5c157208540a604e82089fa30f144ff4e45941e1abc35c844514c61e0c2f08775205239142b38fd0aed3596445b5767865a0ed41b3472793021ad4353800d088a006c06a8727270223b47ee8df1111e13bc3405765865a0ed42008392aec714549f85761a88e2876446868094271ebc4c6497993de27fc4cb833b13de34fc51c926d013a5bfa4a1c9ef1a7e284cbb08a23088a112c2f685f9143a250c9f287af12f15d864f786b50d4e1c7c3e2902488931ad4353844908961c7c69a863e8c7318e434b575d8a721c42b98c4072e6134c61088d30aeb303046ec488391062342b19d14b0dd9567e3e193b2a97f3e9c8188797204543462d08e5e9ccf19ac2e84d3f89021abc35387112b3e111473394bf088e34fc8689758a97f567ca5f85f70bf6258aa5fd4bf013658cabadc6710ba14a76202929cac6758cc7335759888a5d6424284911fad5d6622384451f7612747fb57538cde5c8e32c8696ab3f567c222945b2e463bf42438fcaaea318b48245723888e1c2cacf8fe8ac4f1034b1349bf8326065c4df54bf888a111ca5f959f2dd35ba424984a9093e3ecab76c6710c7d5b8e24284911b2952fe222844709021abc35394bf2dda1c446da54bf8d4e1abc24084472dc61214a5f56e38d4e1abc24084451b26111c6c784910e223652addc49d1b4152fe24e87111b41293e76a8ee3091235aa521c6af0d7206bcadd49f78aba27bc35a86a70d721f143b28a4f14be1c7c521852b1e1e3bcc3ad84cf13ee3c1c3c983c11d8d293e35c86a714671d9435a86a70e3e1d64787455d8d6a1a9c519871f0cb627bca5f96e31dfe14fc2ae8ef314be148452756e38cb61a9c35c87648abb111476c855d1e1d52fe35a86a714661c7c32d89ef297e296452785ed1dfd52fe2238445297e1ad43538a330e3e144432d89ef0d4e1ae4222975914be3b6477f855d0eca3c3a519c7af13de265c5198987aeb2261aa3dc40f20d528ce290898693df1ebc35a86a713de28cc32c871f13023bcca2ec517130d28cea2e8a3293df517435a86a70e3e27ba698c659146527be8688f128f5f111c22281870f5e27bc698947b1a4e120c2af4d319a62112422590d11cce1a1c92bc68d0c7d399e223959f1ccd4346224844b0d123a2e347863e9a6327bc2238eed2dc612142af8f0493df27bc22384451dbe3b44691848b24ae3b523d7c187088e1114b91959f0f5e3b4476b849121a2515c34047af830e567c3d784870d6a1a9c38f8f068f5f061cb91959f0902111c00a800d1dc23b94250849d1ace3b8c3d78ebf03fa028c099812f052a3aac6e882c51d151ebe0c384472b3e3b94776849d1dc6111469886a708921ae4ba887650aee1e343d78eeaaea3061c223959f1dca1e4c7745723830e5c8c22384452ea23b442468ed6aea3120c24c8ee4ae47567c0c356e3888e111476f84831dd9567e24086af0d4e1c429a6c4a12b3d434600f8015001a006cbad4a3fa1a2425a127c3b92dc50936126824f07a9247e32a934d213d13f6466873e830f5d44bb0818709fa157eba98d2b24ae3bea27ec4fd0abe111c2228539297d157e2af9723123e290a2afc6b92e461a9c3b28a3f0abe1d64781491fac1a247ab91c4fd2eba1824b915761803e0054006801b2ec223b44049447148d5d86ba8975f803e0054006801b2702291abaec00d003e006c00a97512eb7291cbaad38111da2024a235751a8ae061c27e86550d0219fc32e86630cbe19849a8c447089626dc52985f92ea94b9e05f92e6947f061c4f793512ea2061c51f97598cc243d2baad6b912a95d4632a972f2702189c9a6574b8eb247e24f7c9ef2ea21114344868f1a4642d29a8c18726a152fe04f84d8a6a3296432a801f002a003400d9351148d27be2228ed2830f061c4f752578d1a1a1c85a49ef8d6a1a9c222871f1db1251e1f58436830f13f4bac8947030e28bc5254187830e18245214947aeb213f4ba588b711ae155c35386b90eca27bc0c385db0caa56dc4a3860712c619f43308954928f4da40ab87592c7a061c2ed85110caa111c2229257128e27fc53184db0e0e1e843cc839f0ee21dd41b48a0f050610348065257a97e19f24f7c1870c1e56dc4a64947ac7a56dc936809d12c5061e4a38511088a)) (q (ReplayFast.packedGroup 6 0xb1479487951e3900561e3809b063e0054006801b080e290c222873e91ff238caa283e891f3191c9f748b38abe061c330865f136e528c529473f81aa5142391c3ed24c90bc635a86a70e463bcc2af82f08baf003400d812701a1157e00f84fa8abb12342538d8e889719342a2815f276d1126a718d86888f0fac76d422d9b3608b46d3443581ee51ea179c4ef1bb1007e1798187145e007a179c01f1a621ebca2e898085e328bc0c3407987f242a200fc7b728b6007c03c87b3086a1a343e2422d890e36fa00fc22d003e01e42ed855f030e26345098681116e418497f422d803e01e411687ad0f860bc42eb82f2886b34d485a42f3830e176c3d789692d422602178c6b50d4e1c840c380790bb61cac7888a5f2e9a23ac4769065119a223c18a873f0cf223fc48987850c4e031c9fc422d845a007c03c85db0aba061c32b8448845b19b40c387b3003e01e42ed855c803f34c41f6840700f2111c006844b0036007c116861b0c2219c417880d1044a07bc0fd85d90f5a10d2178c3ed0d6a1abc39a867100f2111c22592f5275e1eb4493422d9a62084432d86d7216a19c430c401f87da084435a86af045a007c32d90b50f664bd439a401f916634c4203822d05d2084403c86150ce242d41f68211003e1ae418f809f088a04f4b4095eb137d0ba618f83c7088908b61f68211080e1ad400d891907d20af411690cd00361ad415e82f324860bc44598d3100f2111c00f80150896185433882e90f5a17640e183bb24490ba635a86a70e46404a116cd31030e006c35a8211080e0fb448c83e9057a0bcc92189b705d201e400680d10bb6196c36b85ff216a08b43d981572a1610cc1cf86470cf622e43ff88f91346079248cc9190d6a1abc18c87349233101c00f86b92d021112459cd3107da084403c86b50d5e111c00f801508961cd445990b50a7e196c2eb92f5275e1eb41e383bb132e1852459c6b50d5e1cd418c87b321f51ede35a86a70e4f1c7c78945d78d6a1abc4aa455d8f5e1c9a236c5ed0d0111161f6843080f327bc0c38d3f00f2289c28889ef030e111c22284d9013e246203cc6b50d5e1cd41678ef900f234bc4f7853b1e0a1ecc2ae407993de1ad43578735059e3be429f81090a76061c69f86a7088e1ae4222844b2d7201e423687b30b9e25740e787b71da2359c693802b000242d43f190eb0bae3ba48f689790f891ede4f781870896111c8fd846d0f66173c4ae81cf1a7e111445980010f6e1f84b198edc9167345c2aec55d21691ede4f781870896111c3d985cf12ba1abc3538d3f0d6a1ae4029802b00f6237c3f187e11a7243ac8be90b50bae3a9478a828d23da0822236c447088a3c646bb8edf1dda00ac46f407993de1abc35a8735059e3be4b5c853f129a1eb43db9351039e01e4b498271088e11146bb8edf1dda3a9c01588b280f327bc35a86af0e6a0b3c77c853f2d721eb44a687b726a24b740e78a2b088e11142cd807905ea35dc76f8eed1d4e00ac95a40798636253408481350172112c22385d10322166c4f781872bea34fc222867f1aee3b7c77688b5116e014c015807920b621f43f0894322964114236933513614d464f78187088e007c00a844b26a22572b5cc9ef0a7e061c223801f002a112cb5c812b12ba490c33885cf26a317443bf81c29df31abc3538eef26a21c447788efb0f161eb477c53519dde111c77089ef030e34fc22284d909ae02844ae828f0b36115e74d86f100b6115a515c9ef030e34fc32e86610cc6197c9a88a2aad7314fc04e853aac3b0fe485549558e6a253607b924291f323e44a6953512a9282e6c3905d289526fe35a801b0c660af41f449a3937e282c0ca89a2abeb190452f8211216924662908537123156ae3249726ab0f191cb9354f98a7e401a4c6c6490c8626329bcc52b2e3d4dce24a8d90a26f0fd489b525fa4be19ea9a2c88111754cce1d7875b0ee24d4a988c8870cf14c16891841aa4db5b1c45b52638a2a19fa828c6791fa34c1445b4f7d8c9241424dbc6610cc626da775c40d0cea3a7c8f4838d087139ee1ff97149b130ed421a4a5f8c9219144c04a59880e0fa24aec5f90bca2572523c51709ca4b22521c6b50d5e19d4209924321023a7c07b87351485288e327875d2161283e38387a093ff5844999856c8ed71dac7be8d88932f070c2ec46bd867258720c3c6b50d4e007c00a800d003627fc523871f270223ac44086510f5e265c0c3862d21c6296405c858b8a2e4de20c3c1871c5a084435e86b50d5e1a9c35c90b50b16196c787875914bd27fe51187af132e1ae473d89ff07de5d7c47788652c1e27dc507839f2b560cb40b994932a4539ee51183af13ee2174830975e946710543e249f7862610824b1c2b106124c422ccc31f0b31061e4fb86a70d72061c32d8a3314bd165e18f9586830f055c0c389630b2e297c0af8e7a8b2f055c22584450cb6165c35386b9238a1d9a76dc3b524c539ee88c89fe9c8b57d49804d8587d65d9a6bac735299d298e3c18a39882650724e2c6750c7d249e0fa85d88ed7361424a84a11ef5061e73d89271446061c0ab876b013607fc0c88d751472181c3068a6314be39141d48a0f035a27141fc8667046a53e44074e45830e249c5118e7b0ed6055c04d81ff1aea28e43068a5f0d4e1ae42228ebd0ace1d947654d758136111c22284811c8a) (q (ReplayFast.packedGroup 6 0x5e763908eb2af37180c34d5799813e1c42bcbc3252c815e562f587750f39274e10989d28877067c21d57938816094c12b81bf28e15e46330867caf1f17b49a841398cc6192420d8dcd10b6218c05c905b111e08dc33f80d90a2204e2bc6d0612791267e1fc83f5133d5e2e33585fd0d255e2633185f92f0f191c33e578582ae41a2bbbd6a7131120462f58810ae5717d4b954e9184a609542078e90a2af0ac48ab57738bde4d42998c79d266210824f9c711054d274e20990ca92af274cbbb895693a7274cbb989f2af070b0c4294a0188364cc43cf49e386260c54485493f927e278c50083ad1275382e1848313139535663318d5885af1cac17882d705aa382a69cc4071a715df63ad899a93d71d6c4f557158a721da28a3c3c108613a4e3ad97149d2303dc17b4d39a89a34e48654e339e3a3d241628dde9a7334e48a343479c7639341a38e329a730fb41f586a90016007435d8e930d6e094c00582550d76094400c96392efa581469c80cd02463acc7638e911d423c3c17b8e03068e0b4c4e3514787da0fac35482530016007435d825105463a4e21591470ece3a4cbc0d77f2aa13a4e1288e92aeff1adc35482510e425d1abbec6b71a720944bbdd7471bb15de63ad8906aeef24d40b08928aeeb1adc35487211e195dce0ad89889db723ac477882f10ca0b241e68418949f3b6c52749ada70226b2bb8c94d0e6a035abafc09b2d91047e070811e93cf1044a1c49d382ba057c4b648118cce0654408493f93a60e8c1d0893e93a724d41d389e693335d7c4cc80e113a5430630e90c0a247448c210576f8c8e5882bb6c75b12695d9e8908300aebf037c07189b29d273a4c4b6574b84ae4ed2ba4c1db1ad55d1e74882c51d655cf635b86a90e415c9eb6e8234ada7094c12b96d2ae3f0f5c1c957158eb227cab88c3db0e395bf628b9322adf745d492156f18dee484a570c53115c14036138900cad8f5b1c7ce87871f4d5b1e3c4878f20455ae62f6974aad6b14dc2908a72ad4314842958b5ead27145c48f5681953a145454d563385ba2b92afad6e31b1d579e17e95e722e90dde1bb9096a117067c1d2877507fa422a21dc5e1087535366a68234aa9b003c002954cabd705ec83452f388d24bcaaf1c64d0fd13b367668ec30f163b12aecc40f11b5572e234850cab5f06542f3940caaaf103c07b823caaa7192cae5554d8cde46e4079823eaa8b43a49c455218d9a43b2a87c4030632415aa85c5e70cf95426077800ca98f0fb432c92bb298e4122a83d06b1d6a43eaa65c65f26a1496600b801124b153263bd87770d7d448e891867ca98f391c9cb8fa0a93b02f4aa6821ea8f717d41d9972aa8bb19b43e184070f79516e3378866a8a34d1427854338ce21ee2a04c6552c754fe633788db001a3a7a408c3f9102208d29e7c75b075e4d4a9d9c659276527fe32789fea76f14e434d49ff82c227fa698c49b1a61022e04b808b00414536015849b00a245329cbc0ab007a00323fdd06b0f9b0f5c115436f862253cca0441a380d2447a0a4c14906de1f343fd81a2a6a3190c33e48bfa12e22fca4350b7882642da99ad30111925602961c5450cbe16b2373c66b244509a63738268a56b049c8c952a1a49a1e0a93dc71520db02bc276400d801a41b293bc00d2e8d49ae0069710a4cb0034a87525d801a5bc292cc00d2aa5488600694c6a42f0034b5a51fb801a541a8f6c00d2a41474e00695d8a37300349105179801a532a8bac00d2a1143fe0069258a1fb0034a6450fb801a527285ac00d2865413600690fc9eef003487f4f2f801a4a82451c00d11453c6600691748d7f003435f4021801a0082374c43f0dd13c5688e86ab09d93be6893800524ed20e61fb88392aad140608985009dbb485c9354edb9db6359c2428d649db7127c2498ed09d4f16140f7925c9d4b19349db4ea38076117a708d2d30ba134fe39491ad0b2134e636587209a6346e48b6973c9a4f01448bc4d17acb2217267fc2d5004a49ea52fc03900be07ac0514a53829e42dc1eb90488b73084c32c92270b723a7a521c523209928be1d68a0a945715242fe858e944f0c5c29b91349427101caf149ef818e4e5a478c00d019623c2229c02b08a601ea4dfc00923a526ee68085e119fd26de298974893633e4c3c4901093473ffc6f284ef1f95265e76c85671e1d26362d48ee2930f2194b0747b7913221fa006c9ef001a1f143db4981862e1d1a4bcc5370cee1f14a6e49698a6e0c5cb7e495d87660c5c4aad6fb2e35250e29b8680924f0eb420d49198ce610d2489c66d0f711ebe20687be8d6b19c499445d78ce2173a120c0d90481157e2d48eaa802b100400a446d876a4032178ce111e5e3dda120cea31d29061eba688ed111e5c6a006c7af001a0bc4288855f130e061a00ac3b524fd0036006855f0a7e0bc2006c31f0d6a0054178800d08da19d492185d704825cb2236c55f030e0bc428886b50c8e1cfc33f846d0cc626ea459c6810e7f22dc35cd0612e991ad632d82f1042242d432e85110abe43d40c346afab5e22da353c5e52831007e86185e52639005617880150abe14fa00dc75b23f100561e3809b063e0bc42af8187003e1a9c0068015080643349c383db04ca4f3c15688b30e0e003435382650d6a1c8428886af0d721c443b384cf0c8e5d3447588ed2586233444787470cf2) (ReplayFast.packedGroup 6 0x3044f58f0e91f7006400580d0819b23d434f800b0032033447d87c5005e529c4ba48fb91f600bca6848fb8d521adc3908975017a37c247aca0b085a1c9e35486b70e4d1a7e34f88f5121610a450548f58d3e0e7c18188f507ea0fdc1fc8909120a240492191e70cea0bb41c68d1a91eb106442e90612702243a34fc3032c72242c47a869f2bc20fe44e989008d3f095c12883630d3e23ec10881811236261ca7d48f584aa00641eb801300160c0cb1c963b242e241c19086a90d6e1c8448582571d8e57841d083ad07f2242447a9667120158ee35486b70e42242c01794daac7358e42168a0b8d6e1aa43908d35141558e6b1c83eb25f158e635b86a90e421aa435d87672ef240fab0dc3ed0422282a123c3ef048d4d6e1d7935aabc3425448355978c8e5c32ac4c5490bfa174a8e5c603239555a6ba88e9ea8df0bd4a374501891e1402aa7c4c5025a14f240ec143103954ae3928f10a60b01948f351739a4e45cc9825509800a447a8a8c6470eb6454486147eb87621d6c967938a8f9b08fc11e862d0f990b6e00480050391029e16d80a70fd64ab2a82c3132d621ea29b5c67126d553fe40790610f5152d620695e09313148c4c452c38bba4b0a85bc675216d10ee1fe843a93df194c4f74a2382c2288aa44c4932dc54d3624c934ca73b0c249ce536b836a591a9b4c3092a9d4cae32b978aa60b01448ef46e78bfa1b9a92cc00924b111b6200846c9457195c515450383da140a975c6cd235d43fe1f090fea1c301a4870486b897621aa92eceb52a0948161e5961aa3cb0f7ca7f470388221c0a89cd4df2b11432e1f7925ca01b094cb3c4f4387564baa74ac6752d99386e1fe92049c2f0f14ab44e058ce253243de4df58f8a44fa6a1d1e52a12490a52cc3f70c3a188428594b511212956982867c85af0e949b542d386060b5c70d82d31e85282e12a825714b1091e1e2824693f31ac4354975c93e714e4307918493af090474a8e0505aa37d24e3c6b10d52094c128809b0c1e27ca4cfc6b10d5258e4bcc96c893271adc3589770931f270489d8a5493130c1c0718f7c927f19b43df493b8aaa4b2a494c52f0fdb1fb4a1047098aea45c20c2c0eb0e5e145c70b402f8e1224fc0178929030a25b44c483b3075224ea4c4c25304ae1a7c1eb8988830b1c2449f802f0d52002c00e86bb030926263bf8394930f0fcc86549718ea65e12494c971005d06163b3818520d224a249fc93f0e131c24017497d86061072384c97d213e23b4477880910ca521c384842092fb0e7c32a83a9075e25f44c389c707ee5c3a4c3c4151c161ac4354825304a20a94190809b2db61c4430796d72086239c0ab885d26d244e44eb497d92fa1954b8794a707f22404989890893070fe4b87497d8d621aa4129825106360a9249fc02f0caa24fc4be970f294e0fdc47a92e312612396158872f11ca427a4bec02f127e0ecc4e98655082a1ac4009801d0d7609441f8897d13c6108442e880320c2425c3d381570ea60da44c18321076e1e0c0e494cf05da48c24c1c41513c65e7a4bec4130d6e1ac400986bb25c65e84b9291e5248643dc7058783071a3aa475f8ec9024a04b40948dcf1d82350c6b1493f803a004c0e2841512fa260c1cf96d3127d260e32a898311de1e9cbbe976d07f2282cb1d89f893072194405944b212e24b40ad899a92fb25b400e8013038a1954129839f2daa267cb874971873e25b6189896bad62427a4b2c6552e1d255e473885c92533a4c4ab95408c7318cc31c48f3876e4032384c3032efd1a7e12b825106ca5d5c1b1424784ae0944a44402f805e263c123979312e20fd410989930cda261c49483b30d6e0064bbb86570a924b2a123c02f131e264c336898712520ecc4b283f92eee17f42a489892896216c82d83f91a9a44f40c889710efe174a017c987125200bca8b8964805f00bc4c3892907660c4c20c885d20c24e044be402f930e24a44c983b3079a0fdc4b592e311f60c5c210885d20c2260c017938b12d900be292898712520ecc18b842110c2233442e9061105a23cc123833b05921e944c08743058e00bc3aa87570e121cb434f825c9327261c49483b31326191c995898f2a2e58844b288c110ca108420d830307ee25ac748831111f54cae4c3899312520ecc1298257265625c4bc9840d0efe25941ce83f903225d7a995c9871252264c2fc86472b02218c447867d0cc2260a4c4c6691305261e4c4897107ea0ea4bbb973d14725cf44c4897107521aa435d8965130e1d9c4b6875b064a4ccc4c9906902ae5d2c9954987ae7a565c4c4897104a205ec1b48753130e264cba5952a930f261c8a7573d931225c435886bb0f06263c3ba973d1e215e9632687592f4717849a957a18d6e1ac49718d74aa570ea41fa960f2eee217483490612a555d7e3318d4cab2f565cba5c65112f9565e1e2898912e225b48618987930e23ba4c4c3bf13125d2c4c7548986c605ecacb53338c8e426e1d7909a9313094c12b898912ca522498981ad08160ee44c9839d12da191c2f2933293130efc4c45439a1d258829b6c5e528192626b6981910cce0fe44c4896d075e35324c4c6670d521aec128943913121d94326854526021d642f0836911d2055c9b65439ada6064412b825102f60d8c1eb83f9045e08d482d885b083a0c0c182975f287225aabcfc6b70d52))))) (q (q (q (ReplayFast.packedGroup 6 0x3a4c32b8a59234d3a4e10685391d263dde3288911213a28f2749c443088220fc47687a721861d4c9c08a452bd627b2748c20d088610fc2208e911d263ddc288853921f6286450a890d0ca2403287dc6d710ab215432a90cb8ca225fa42ac20d08861104315885510161f6485a8a3d122e50844c250b5887e11049d085049eef195c90691cd143d3a4e3348a5114321f0c96c4e91841a3a447498f770a2214e48268a5320e719a4828c7c3143141361068443087e11045208a4d123a1944334900d81c24afc42a4f779eee1f0c50d4f77887a110c3ac864d0ad222644749087239619643e189769d271f0c50f4e9194b21a6c52c843d087e3f4c2578ff29c174bdc4024d4399fe256c52c8d431c0b10f42218df78eb219346c3d1652601350e4ac8d39887a10fc7718ed5095e473267fc667041a110c21f844119fe1fa445085ab0ee208342208443107e23b43f4885d14a634e41fc87a70f12106a69cca5928ba286c32b93811a7133fe3208cfe9a7319b434b87c3142933fe52c843d087e19b434a8ee3095e3b5252cc20d0bb6180c304860f14b2256c4ac8b358cce294e3268a5294b3180c3048a59112e2cd43338cff1a7219445204d39841a110c22095e299ff199c10689e2966b176c21e844314b6298e3ac864d0ad1296630486030bb6228452c861d1476193452d4a598c12180c52c86690cce294252cc8a10bb6083451d8a5b14a710f422184410eb2224e97b88929477110c21f81950b59287633993288ae70fac8bb456f8ade187c2b94a178f5a0c02505c0e307ee148c3308a5922690916358824493f317e45a849eb8d6e49524f3c9e71fae12247fb49e7894212547dd49e38882110c3f445ef8bde4c6475288ed0c4a223cbb949df87520eac1d28b3293b701a445e49d391e2492c05b49cb82ca23c24e4c66f0d7e3a7a4e3c33b0eb61ca476549c18422294c31f472da93617bc50e46e9860e0ac4a62948d294904a617c812906011b16b198c948067092c362803310d2452c374872d22f526ce15b80b6935b26b44d98b0502c22d6a4d9c15b02be2f124d6cb9d166a0574649400b801638124d3c00b1a85267e00593969333002caa6408b8016022a4c9c00b2991263e00593f892eb002cb7d495f8016541a49ac00b298d23c600588f0801b002c0064931801649da48ac00b24d5241600592649203002c86548a38016457a40ec00b23f51c9e00591ec8d7f002c8e946bb801646e235bc00b22f11ac600591748d53002c87e469f801643ea28dc00b21690a96005904c84af002c7bb42558016228a129c00b0d7d0086005802084a31bac67f40cd844a089c1eb802f8c5a3a7a00ec1d503c239ba00cc0311039004e32385f70cc2146c828400b8016004c01780192c3603347488e0a803300bcb0d89e2801700bc128802f0026586c06689d323ce0fbc005899f2f420e3412b400b805e004c4e983ef08261aa435d87670d6e0334390866f0016095400e801929ca3dccaf3977913d61cac9904251ac36033435b86a90e42091e3e28f7480271aa435b80cd0e423acc123802f0026586c1524013819a0954128869f2c361ac435482530016004c00c86590cda382c20882f9242e0bdc4cf83c912020a9c38889f90d32472c39349018cda1964005801d024604ac4578699239a1c9e3d6900c8d3f586c4f180cd0d3e593c6fb8999122a240407589048d3f03344f342a58d6e1aa439094da848f00bc393961b019a1ac4354825304aa1aec12882a50f8a091c1df86590ece24c474989351c16278c208869f138e4ce417b49358d521adc39080cd1ee524c63548013003a182c9f981752a8e16540e68201014247f2496c659279900be0668d39125a00bc06687c506263aea017c02f125b25d406697808d3f0334129825101360a9c4fc813e84af19d420980cd1d221adc35886bb133e1cd41e48a630f81061632b8616820f04a492140cd819a0c7c0c28a17019a1adc3588107134e253439a89cb0e5e5dd2083c993045e061450b86b70d62004c00c87351396041c8394185926a24c412b892d07f225440c2895e84af24c449a8303131e1a7c1fc841d10b6217482d90611b0e03349c08a3b0cd244ec89e823503220c6c12982571392276c20694709337148439780eb14b25a9220fd13d20ba107a4c9c31b019924c6498894d019924c635b86b10e6a035c49a87c50cea084c06686b70016007400c802f2486196449849518c8e5c3a49ac951126a25444c7c0cd0606264c4e083f9083a216c82d898f0636277a4c9c3032b2e0fe44d989878cc2148487a4951819a1adc35486bb005e4f544a887670e423a4c78749518cb24fcc3058131234d2526290864720c924d606687c5132524c60968125244e21cc45784ed0af11a7e017830307661a7c05c8edb13591a7e32c800b003a21cc457815703025df434f899a830b254406683030d6e1ac400582550026007400c802f0422196449a91c507de488445789d3082204c4092892d12921cd40c28930926b00bc49a976d075e4e2c47a893fa7a63b6a48dc0b910650bce77982f31db1232621088c92715243e29b90f49217191c98e9318921345c431f4907882224fa47dc8e911de2114432937a91eb0ebc34fd0950f4a0f2c98340cd819a23d419086a90d6e1c8434f800b04aa004c35d80190822485c3b388fb1bb2) (ReplayFast.packedGroup 6 0x1da43018a39244e24ce21f84411206381498085f511c624cc4a58953118e1cbc28b8508920710f4220898b14825a4c52644c38986144421e8441120624448bcc651269d240e48191791479240e8bc8903294e25fa481c903098645e4209866f0a2210f421f86592486479c06c872529ea46c41f7872b13da1f043ad847f1ff246b47da490390aa240c4d791798ca2273252cc45b286127fe0df877f2cd9248614e829b09c1202e3ae89fe8987130c40585db0c0618243078e050896256452d83b3062e108442e9061270224824e6c43d088214bc9a7480b898629644e6844b1016489c209941d12560ecc18b842110ba382e830938112fd202e22588551bee0ecc18b842110ba41849c0880a939b130c4e68e0b0cae4612705c44b0986296442a89a10caa104ca0e94a912b20ecc1b749a193724c04b1e95b711de267449788652c1e26846a1c32d07724ed252cc4c314b2350c4e6c855139a26ba6a1c66d1a8529663378a591a871da46a14a598986382c52c8a449c17112c2618e0b296e24864908a409c1719bc3b44a59a16a29626fbc967125a24ba6a1c85514a6489c4de89211371294e4c8898b1243178470248f787525a9a405c855135d130e42a89030cde1da448e8e050bea178447b8a391241112e2258d43101610f422084c30a22247c48844c38986294c2258d430cde202c3b4891d234217842fa8921294623da6c3c9e3114216b26a1cd43101614e432a8a530cde130c3b48e470322082c221843f149a1f0ca2e869b2f361dc42ed8a5b0b6219948bd4d438a72130c6a185db2315350e3ac880b0c9e10f42218569113223a497e4a539016082c261844b10aa240c29c866d0f861da434d979b1372176c4de8a530cca26d2405c855098610f4220880b12ce196487180b9135e194451dd381121b23ac47ec88109f1202e261844b087a110c49a88fd0a7245e43268a3b0ae1130e2258855087a110c48689a90a7219bc3b48a1b098625dc91385db1bed15c63ac8d868987112c486853910aa26a433787691436193c21e844309862504307809d0eb24bf447488990ae2055c2b482010bc2350a261c44b121a14e442a89a90cde1da450d815d0c9e10f422185f525fa458c2b5444b8986202c2258977139a285244ec655087a110c705444b90aa130c40589a90cb2489c8e585db0c12183c92191e7143e286c4a0844b13d20fbc88c899f2575202e3368855087a110c21f87c328ba1dc4405920d0ed21a6c32086591316176c30189671322391c0c885b1113e1d6444a8568901751743b887c30cda21543b4869b0bb6180c405819123ce26e44d791d32e6e2272405c443087e202c8e98a4114b616c445088032841202e221843f112a227444f880b0b62508452251d38caa10f422187590ad146e644b856a9c171d64705949aa343195421e844325fa1d648b2517b93c622828bcc9350cde1da44c54a3b8bc217d44c894a31255273621e84410a5e247a442c6090d2d130e2888855087a110444284c3147a26d449a891f1309130e27d872b0f86144442a843f0882130c4d789351f4225fc06c820b0caa1424444880313c6199452294a325b2252ca4d8a408987144421e8441147613ec39587c30a2221544e68967276610f421f84c3096e3eea4e6c43d087e11047d080d90ca214248d084f0910b19b421e843f0882285450c89a90ca2104c278887b110a2204463880b11d650844bb86591d6a490c06c85090e5e273407c90c3120227a26a1c1af143d296621e84411477508432992e692fb219403c4855947614e4288897d14b2350c51e89110cd2038482f8a15276621526a1ca3b0a7214444be8a59087a11043288d430cd2245c2788885101650848bad3b3130928ee4be8a590d35205e333820d088611042f195e3147518ae1068443088218ac40b8234a0a30604834504d8766512a4bec97d209a41441fc915f876642fa84ed09d22bd41ce10684430882199c2f587e91477228451d50518f861954106844308822864334884111c64e0450a504d8cda2964826861d0cd241448398539130a43f632c8694a0e7245c1fc83172e1941364be904d20e619b4106909d0ed2457a839c20d0886110429c90fd122141363e1904d0a2241cc1fc8f7701c228f487dc31721ab1944b8650739a862852826d0730cda29641fc8f7701c20ecca8b96a71a9a06440c98a4d14a2281c3bf91d89eef0fe411b905b076643524bec97d1eee14e4826907394b21a6c106866d0f861da484e8a1aa09b296429c90730d353dde8268f77216b42d428b8525122142d651e852f122d41363348953147a245c50c93492c1a26127bbc20d088611046a18a15147a252c87d90b5209a578c4444d43841a33fe21e844308821944420887b09e125f61fc843d088233fc30e866912a628f49c088eb11de220443284f909e202e4288852f122e02744be813e99ff33fc52c820d0cda42748af97450a723ddc6a1515f8886110452090fd8ca24d7284ec44308821934749c8412b9d3a4604e82009a87083422184411082216c471944b0f2a1e9a69cc77f0ba933fe6a18cff14b23a447028d3914b63a4c4c58a4d0caa0fe41068443088219a4315881710ca202c11a94d52896425c0c8891d073e055c806c09d04093a4e32c91cb0a2214e48264d3999fe350c749866914b234e45284e939d22)) (q (ReplayFast.packedGroup 6 0x21e62568a450a26294243bc20b12fe144c4e844ab895621dc4a088750896155c21f8879041608344bb89a927aa3a544f4875f0e52352243cc8750c9a12ac2568a1f089628442ef88791352479c0c8889d10a921e643a84ad0956287c2258a110bbe2cd243bc4ab095a287c43b8977041621d4327815d087a112c50885df088615ac44a8441113a210243bc87910ea12b42558a1f089628442ef843d088610fc43b89a923ce0644326856b112a227c2d6889d8cca286243cc65910ea12ac0ab815f223227a243bc875095a12ac40b8a1e90eb12ac43a8a19095621d42258a110a3a21d4255890290eb21d444e8657095a110c21f84410cda13eca2e87c30e561dc434c86970a22176c3058877041a24ac43c86690b5614144c888890caa1fa2495c20d12b624ac333865511f921e63e186570cda1a6434b85db10ee12b452889850caa41ca43bc4fb0e5612b42258877146226f47d080d92536294243bc51128ba1dc427d872b10ee16ae221843f08821994282941f0b5521dea2e8771136a112c221843f1c8e06442d888a510f228a4288887691fb110c21f917a913b51743b8887513161954203820b113a4f2c4fa844b145a12b452d8443087e1ca42f4875b11fa26e4333917a91fb12b452d844b145a17a4336843f1d2a4c4c7f78a092ac20e947c5489d90ea262c3e1844b095a185c34d85111266290243ac4ad089621d43e193490c2e4eca43ac7c32766196490686d98d0a196491b92bd042245e427d45618ca22152256c56110ea1b6425647b78eb227ba256c5610bfa12b44dc85610bfa18144ac8875087e51743e1913f0b8616fc50481931cb512b625685610bb6468236cce470b865172256c44b0db212b44bd851d130912b643a92db0f6e12b448847b78db221d42b085fd0bb6112c3db8659257a48dc05c8157113a149c516489d887a110c220864b0ad623f444d47b78db2112c4bd851313091b662b085fd0bb6112c36c87b7131625ec441889b10f221da3dbc4ad10ea15842fe85db087a110c2208659257a48dc05c8157113a247432584f30f6e15aa44ed2db10e921de21e843f13b91b662b085db089610f421f86d9113621e44ee8a248db315842fe85db0db2220c4c546d98ac217f452088750cb248dc0ab85610bb610f4221864d0ad512b62b086050bfa176c36c889d095a2904531894a895b227436c88750ac218142fe85db087a11045028959095a21dc43e8d8713164af405c865109e5361e21e8441017e194c2794a058ac2176c3258a051136220a502c89d0db221d42b086050bb610f42208879110212b427980b9017e4af4495489d8db221d42b086050bfa176c225843d088228944a28a2d0c962274441897b1136281495e46d98896361c36c8a249b0f14a428f8a3c94c712b443b8a03912e220e21e844314c521d643a84ab0896284428e8a1890eb12ac50c84ab10ea26a42b0844b1422104c74a91e70b8647a4385927690eb12ac2b085db0c0a25042258a110cd619a421f8441249621d482d88c7227a1414501872b2af9158625585611106361c4d448838956112c2b088829b0f1584255844b142210f42218441041a361c3208a150a4e13c443d88410cd228626c3c561095619ac34a85111207294c50a45618cd615843e197228ac310f422585610f863c1476f92d90fee117c785803b095235da2b0c9030ac2112c499897a9207240c2b046d98a3228a22b0c7c3089610f47828edf25b211743e58a410db238c42b08f16940b220405c84f293a3082c4c24883942219ac38584131d2a28e497b85fb12812156221843f1b0d15be3ae856e89570c4c42a84ab24d64274210885d10be41843eb88832602252c52085fb238a27b43ad9574910712ac84e93d5271627b242ac4ab213a0ecc1d7894b27aa27b2255d09d10aa244418b84ab2c3a583c21089af140a0ecc989894a8957427442a891124d614d4385897f087a10fc42e886110f212ac2f885e9148225c45224855a4d6427442a89af24864b8c06c8a3d13a210fc220870b0a3a1cbc34188830a11215684e897f0caa2152983d60f12794bde21e843f1fd23ec4973c6cf257f516438852778cda10f421f86911f5e49dc7f0529b887e110428e924b0a12231c43a4e95a4864a9c74a5277a8b2456a935c44b213a2892932c665145125c68308803212e25c4843524b887a10fc385851d095547ee3359588831f067ca58818f0b5947b623b911f0d42001423051d388c228aa8d8c5d10e02473a8b2c43d08864c643af9164a2f7278c94d44ad887a10fc03a84aca2f3434c2bc509d9206294a6fbc4f10f6e15a2529c43d088245e24eec70b0955234642c88d093b3145c28249a1aa12117a481c44b0a4e240a499c43d0882247a481c51714512156225820d088611049ae8669145228f421e84410a4e247a261c30d0a2e46c2225c66d098614e422588550ed2240c4dc8e050bc217d44de89a11bed240e26185390cda1da421a84132486479c75a80d901de45ec48185db0c1e112c4998659120238144ec89f513ab0fdc8524933888611045298e050416195452689d914b625641fb830d0cca0ecc9ee84189207130c21a85390ed2112c9138933013a1aeca14804520520e7c529820b120627544ee86652139240e8a9885d20c24bf448151b18e5e3ae28bdd24301b2130c33684350a72) (q (ReplayFast.packedGroup 6 0x432c2258995095a259c33185aa8963198c49e44ad930a12b42258521132912b622589950d0222d4463924301b226140c7c43f0882198428340cd8896110c21f80cd132a197c0c7896723ce06442d68e0b1141063e066818f12ee101c10684b10896265432f84ad0886110442a8191033e25cc1de88fd10821dc4471927f218625ba42ac0cd0962112c4ca865f10a9063e066844b132a197c43f818f12e612c420683f9088610fca06867d12fe064445a839f113e5a5c3b8887a90ff03344b3844b019a265432f8443087e11048f39243130a064406c85ad114a1f64290850690f749fc1d7896e8963432c066c4ad019a12c443d865f10fe244444e93f090ff197c3f4887f142a224e29693f090ff197c221843f2f0e25fc45a88b7113e4184b4b8789229d21ee3f4844b124a2734524456b887a110451d44b189621fa4225843d08825cb405c856b124a292443d889309e521ee22586d710fe29722b5c4b12e5a1b5c3f4887b0ad62444b89889d8a2a245a2b5c7e90ad622742918a3c913b197c221844112d222744d74969a46e18b421f84410b621014835819101b247bc51e456b8cbe15acb96487b8cbe02e421e8443087e110448e8a410a5a13cc43d889f108216b4106819112f5224e28c8a56896305cc0ba844b112605d40b887e9087a110c21f84410cbe49846968d2109623492449c89314b92276106925e8ad714b421e844101722272066c4ad019a08a49f983d907ae032c064823d0ad61fa622586470ca229222b5c0b9089610f422184410ad629244e1820d0cce210443d84f88ad7197c2d589d08363069c0d888f0847b552c4c886bb0479033625689a9019a190430e86230c8e42443f440cd819a05940b88157087a110c4d5856b112a227c4e88173089625a4449c89313f925a60b9816502e2055c21f92c3032225a43e6c9910f9926ae4dc85699322490a066c44b088610fc2b48a5d1372290432f89d1019a06442d690e7270115a622589dd1492270c2b480cb019227844d58a208ad3112c21e8443275a27f43af856922c64cea4f0c44b087a110405c80cb01921aecaab89e109f252349fb49dd8cbe110c21f89d1275a277445085ad03220334449899c93bb10f4221889720c215a43af938113d9274605c80cb019214244dec43d088228ec4d7487f90fe226444149ab8d7616c24d4c9a9095912c6258845e9353199c106844b087a110c22089a921224eb432080b9108221ec2d584f9149126a6333820d127a1fa62258a5d0fd227f24c8c0f301de00824b4c44313723a944ce493d841a24f20c7c443087e063a49ec4410886191c93048938c9a45923f4c43d08861104326875f1125142635d91e6895b142422589610c8e12b2287c3af12d112b62258961087e110c25687712d2e439445c865f0cf214844a944ad8b3612b449e87e90322071c209850e8fd3112c4b0865f088610fc3f485ad033e2642256c44b12c2197c206850f095a16ac49747e98886110445087e9041a26468f3892e8a1f112c4b0865f088610fc22085ad10aa229410687d9125e19d4a67906b0e5603642878952925721d4205865b047a41ac0db863711e2274c40b487581e6506a2d5c44308820834930450990ea065428484ad12cd1586323897e8a1321d40ca85610cbe14242cd892b132210f422184410c8e49844bf85ab1a4234b40e985851a3126460c891e71351262e3239439218525fe221844114aa0f3c930497b8b6226e2495c1950cbe10f422084ad137226bc32d864521c602e42b7889c920710f422086450a5a227633e934509e521e628a8a4c90ef19d430948758ac210fc221865f0b5a439445c97868ac31424225899514ba21d44e1820d0cce06542258561149121d62258675238a27f43098a21075a479c0c88443087e0c4c210950510b61874b30481784ae480a309c3ed080a257a2d5c44b087a10fc6968d250b5634822d8c405005e48da2b7c44b138614544da4509902e112c2b78509138516ae25886128adf19342ab859b0896110c22086150ade34b432f92608adf112c21f844123ce490c52b81911492036428b91ee8a13197c9a88a03116d12b60c891e68957057c2b7444b895621d42ab84ad089614242d58991125616c22d5c89d10ee12ac43a8557095a112c27d945d0e561dc42d58879120624ae9a48616920712ac27d872b10ee2274a2e87710b5614244c248798a1221e48ba489d8a1221e443a844b0bb616c42ef93b312f516c62848879095a4ecc4c8450990ea12b422585b1146217c42d8889d10ea193c21e84432372142244ec4ab10ea12b40ae816112b64f2c4fd4509913a16c425684ab09f61cac43b888914a210fc22085090cd2036492189bc913b16c425684ab09f61cac105887710ea110c21f84412bc622242828a508b6316c444e866710ea193c1058903095522762f088748b6321d4225889d135617842d8489d90ea21dc25585df113a16c62558fa101b221d421f88770882391c0c891ef0c9e10f4221945d0ee216c445088970ad605740b08953279627c244ec4fb28ba1cac3b885ab136921e63e184aa90ef12ac28888770c82483243bc4ab0f8612b422588771462144434d85db0956517490687710cb225ec105926511f921de28884ab241a196443b85110d36176c2558879113a1994481d45d0ee223f244ec5271479) (ReplayFast.packedGroup 6 0x3a7c0d286b0925f196495d9049007a24ba4b3c3ef2576196488c817d125e53d489c922c925f102c4e480ab11b524769628f4c912b10041dd8444888319a439780eb22764454b7e443f925e2a8444a8adb087e29dc220861d12b522564978aa1123a24d444a491d88822be43308af092031d4c5074441925e2a8448e8af90cde110454689350cb22b6c209843f24863ad453b831312ce03e44808ac1075a23224b3c92f154224d456d831312c30c843928eb292b70ecca824955876625524acc3b314a9254e323893292974c04874978e928b0c341fb91349287433c45b494187d60cb41da96ee927b0c344cd4937a0b624da497c92f15b60fe444a970f0c9a2bd485291c5158124de42d88b511c6106cbc38795229d24ce9c090e924c524be4928af90cc62472492c7c32bed247687a852115e124461fc83052dba44ea44ec655130522562208a8c90ff02e41664443a4da528221fc4430cea420421f8ace895b152cb0244438ca22baa220d75515d510fe850960e831f0fd485f40cd888210fc066818f123a17942218a51095a03648818515148912b692184ac888724742ed84ad10fe27fc0c785f90826110c0668649087e110444a8661113a440c33f80d9118245044329307128122760c78521112b063c48e85f9095a104ca0e895290ff063c48e84ad0826225241fc70110fd158644e8862895b20fc2b04443924a03340c786490416110c22084ad24c2197c330891129462942488c18f019a19242218441041612b449e9260895b249441f80cd031e192410584ad294626d433089e3116e2442256c92f031e033452284ad126524be2f2818e924b03340c786490416249433089e3251d249648e818f0bf2254a48ec18f019a19242218441041649840c78661147a063c066852b126520fe066818f0c92198c2208443041620fc476909e921b18348064895a83a225243fd0f708fe21ee03492308fd30adc35f456f932241aa2b5c40d0ef21f0227cc3f91b99112e19283a526ad063e225818f149110f6a6785490cea48c42b785d2837b1cbc1ff93b882db056c1d890b2819b112c0b681bd14ba193406685e114c217d44b08a3913860834221844110f64c020dec16d0896265406681bd14c217ac4b08a490fd215aa0dec44b02da26540de95470dae288443f936b087a28320dec44b02da06f44e18a570cd20834524851719fd10f63a984f8837b05b422580cd12c217ec51b8671132a084432d85490c7e10f40de80070166240a27cc7e9213110f63389142831f112c0c78a5282db191c0b689850e7e413a0dec65b037a146c12b8a58840748c450e806901661ac4080416d819a10f42208647040622548e285f9126e05b4861920311d602e444084f9129505b644a91c50c8e176c2218441126e17dc2f290c3128a256c471816d125e0834b5648958bf2225243cc75b213113ce20989a68407191c066843d0882080c492890d238a4eb405c891d11d6220443c84f2923b03349c08202921b24743a982030c8e10f4220872927e602e448687a6923b080c3238443088215ac4fa891d21861d6c51c88ed1a6e26e4331883e8ad74fcc05c856a924b17b406642038406249249ec6630cc226d2492c5ed148124762f2891c84071b5c1018a148c57197c487420382ea191c2ed844308822494106866307f218ac420819110b65af41014925a7e602e411483d70c8e2494a0e89bc924b1794522423d84524fcc1ec83d70196032411e491d8bda296a1d0c3a12131245e0b98dc7275a23c40d980830401244693189ae82db19cc2a4816d02fe240ca1b851b004211d450e49038ce6152432d8211047e1fec90a851a912b17b44ac450f8cb6152428744ad8a2a29420c7c51714ad033625680cd031d220e1df93b490ff112c1cf83a9075e0ecc50689fd2b6625822b7c5d90bfe4a9a287c5ff0b25063e0c7844b14c2291452884b18cc25d8a0c7c87f096221fc28785610ade191c21e8441031e02e451d8910831f220c2b7818f24062472441c67108263ad4921856f031e24742a4943704ad063e92180d90ade220c44a88c7122e42d40c7456f9472479c0df81bd0372490c47880ef1322205c323856f2e5a08941f783c91c0a25644fa83b1138d15be21e843f02ae01140be87290ade1d647e785c11f6d15be4ac8a0913ea0ec49b34561935e15bc529450f90fe143c2b08537120626748e289b911061d6444c88e9229d240e32390c311fb5a6c47645618c8e158486188ed113b223c4a145619472104c3388647087a11042b0889d07da257c29b895914825144b8d489d93d2286c91f8a19017219844818a148ac3220c44b88b712850e5e209877f072d143e338887f1c0a143c2b0839f07520ecc44e877f081a23f493f899d210224da47ec1bf036a24ba44ec9e5238a28222b0c5610cc22274431888f0d0214b451e489d882a19c4b07841b07e622743bf8a06913b112c3e287bc90ff1fa42258e0514ba22744e1844b10fe28841fc844b238a42944fe489d889621fc7028a5d0a9219c444e892523ce06f40dc924311e250dc40b489d8896288416e89fd279e1dc4a9d487f8fd2112c3388407113a270c1068443088221fc52e91c513fa430c43dc8e310f6210244ec3ed0896257c7028a5c90ff220c3ac959890f719a452b4855a7020c14b3845ab8aa206e40b59234895b)))) (q (q (ReplayFast.packedGroup 6 0x14fc190853714a642628e4c6712afa1dfc8e450b3a1665bb2930c5ff23b110f60df877f0879497e37b85cea0373e7c80d524b8cc6252a6c4c0d903225b62178c4011b110b4e16982f0a46b198499152158b925bb28e4c2f5073146f6861914f23731d645fa4d39836a34e28d8c62f0c5a17428d0c6712af9028e2a491a122f6028a8d0c03b007216428bdc05f00c64ca28bcc2ab28b235628bad0c3170d45968c685d0a28744349698398a283136426f80410e1e11926acc2ab1ab20a8a88ac2ab255e0a8a6b9c2a70dfe442a088ce071d6e04446b95103a186326269fcd3f0b2522b633888ad21e25a1a86dc3e921661d342e950cf8412432e2c684dc9ecb44942e741cb8396356c6b181e11ad539ce7b290090e72403a40fc215103d38e671c8f4703a639ca85ac62f15424c542e750b3ac8a0fa23d5d0db0f554286254849d1b2137366e68f0aa13b03ac5de42458ce606bc12243758f320dd43d05099820637f46c6d0991b1a302a84cc0e101c62f8226bc4d70076137a78ccf19244935266a491e8a0e70fd41fb8aa692f325e433b87c50cee14fc68a8efaa01b264ca194fef8a92173c03691d89fa3511405092d28c4b1894bc74f8d87ea0fdc6224f8b8dee17527c0c6811c1717b45e94e058bee17b45e248fda5fa17b447e4ddb8efe0e626e6c4871dd9363606f8c509b0f174c2e781b3105135d692181af0ce646c48e44d598da21c425b4c5bf16d135262e191e69a6f116c26e4d2d8eba29fa692c03b008a0802690c045031929d6a3b8a8b14ea056c55f4d19935a38c268ac5210a562b9a686c4df09b21b3c2324cffad3229b2652c3b32d2931de33096fc97d301948824bbd8cc65a8a5b4d4cf254e48c257cc71715d702cc27649df95f2277c5754b3585524a5c26e4af993be2be2598c6771be92be61d983af16612bd63ac8c9895e319844a54aeb96820ec463b4adb8eb61d646444acf8bf2299a560c5ed15992a863179270951b1c74129450fa86246b42874a778bda2a7a531c5ed0bf229d22b6c7590ad92986a03934d26e63eba122c40f048917be0af85ee93cf3e046c684891f1908b64f3822c94bb18c405b4a5b802e15449654a518366294252cc5f90bda2d9a52bc673081e41ac74f81b90d6114b6291852d19b5294e18b8eac949b181caad45598bda2932278c4e50ab213c2528c1a90041293629586450eb2453c47488eb11da2264440888f0cf2189c31284f727264e12524c6610a2a4e22522c6610a2a242a520c6251d4928f61d19796947701a40104a37a5a64762518c011000a062a516c3571a2a2dc2514d4f3293528963ae87a0904f0ecc1d78b3c8f9f1f3c4134a21a73a339250fc72f236d286e3a581530aa927f63248645179d27c646088652ca127a63b78e20817f10fc18a80be938f06940b29568817f271c4f489fd017e0c643e1965a93d327a44e389fd017e10fc4f8866d09f61f0c9e5872b2642319c60f8c9b01be58f475d8e091a124acc50c49f1938e27f44f880be93d310fc50d89e9179d286e4fe89c7269202fa4f8c4050cde13ecb0a945c93df1c2ca5749c793fa02fc21f89ef138e529c50d8b8313e22f3a50dd3d514360f341fc91bd183d286e87d9095193527be4e38a1b043227ba50dd31314362f3c66193d507ea429464d4a1ba62654d45ea8cc927aa0fd484a8ca085cb195417293809433182cba24a158c9a19446844a118752454a507c75b0eb23292506c833213d266e331899a94174ea431f4a098c8e281ebb4867e8fbb198c3ee8d5893fb10fc4fe8a058a7e1c947794a038e9a27fe35686b31ae927f629b9576917f538c11840bf917e02fc21f94b716c527c61fc90fa92cf08441f7923f065a0fa405c82af059122fe05f895d087e27c421f8317117e259c4f7d4a713dd22fe45f93812716326a4fdc1c92272052c43949f582aa00824f8c31713ea0fe44f88c1e93eb107442d885d20b641849c08d0529aa307a4f8d381117f0eccb5846a98d5247a2066c0cd117d000e06680028f9f03343e747c9819a1f224f7d4b7179d27b622d859493c30fe41fb8be8817f278405f89ed12ba1f0c21f80d3017a376a4f6cbcf087e1c94069975893d354d45ea480787fa064c0ae91f0817f27845de843f19be1954a1080bf100e2204a618ce493c3257436c89e093cb13142c749e383b239a24f0c9c7087d27762fa875913a33ffc8ee9002939b4a643e5887293933b7c3488ed4938f3394a9a8cde93870fbc49749bd8e5e038c8d9495d92ba540c21f4343a0c21ea41a187a4882f0fdc20b885d2e1e0ac4b8c83438c460d0a4dcd1c51a1126d618b872f141526be3308bd492bb257421f8d132a6a34324d4c7291e0525764d4895c935719845b449a98cea10fc4d4843f1356198448749aba94e2f524d4c61306ae185429b853f1ddd269ea7692a0932b50f464d495d887e26544ae8b7119da30b416e8ca907f2249c42d905b29aa344a4cec3a729cd257621f899512fe303c4ae8b1a93371984612495d8a6e25724cac43f132a266c16e8ca90eb60c5418c951e933731d421f93c51a19265621f897f1636061e29b8186930b09c4b1380d92a3525fe331890e92f717e4a0749778c8e3f44bc449738bea1d6496792fc92df1d6c9ad46d9a5da4af432c82110cda13eca2e87c3241a4ecc86986d9275618fa4b4c40f2bb2) (q (ReplayFast.packedGroup 6 0x2f2c357971a802b0054179cd1504a319dc50241e587fe34545de87dd01d62b9a062c2b10612575200ac0c5002a261c63140158c8e031400a80e7930e2d7a00ac0e7018a00544c38c1b253a10143398e9f03722644a168cbf075606442fc86b90ffa22dc46b81e503d25c6c0ab80730a2226dc1288d030bde56dc64b85ab1795094622d85ff09c224042ca401587fe0054b50909d16bd00561ff89270bf25e24b8b940d116e32fc0c890610efe0052120c5211835005600a93c9192d031629580c50182191431340c5818a039cbaa9381141223b432e8663111e1a045318acf0c265c6c53240c581ce03141f68241262a140c2028673253a03bc74f85ab12be146c0dc80cb2e5a3e5c128812d0e4a0bca128c0e7018a4c5412083ed0a0610143398e9f253a03bc28d80cb2e5a010c115862f285a49aca868b5b0126120409f82a7099e12e42e792770f5a17e41284503930e2f92128ceaf1dde35ac74e8f01024e09446ea40c581ce4c5412092710b36140c06285f9080a415c8ba42418482140e18f80e684832d6c07385051dba0fb412084050ce64a740778e9f2b06257c22280d90a36024c065950d04565cb409f862f0a060a9c26784b90b9e1eb444392f68483039c76e83ed04224c545ad91bd0bb65aa42a491910cb65a0c39280cb11e23bcc95a84750ce25bb4701916521a609028dec0e71dba141498a8b5b080e48d434088b720c2191482b91bca46b101c10885490bfe196cb4188ad2dda032472992f69dbb48d42fc8edc910f221c52c4edd8c8a4e044768809111e19fc33092b2910f198476e872f116a231c63b4505a62a50b433891a10efe1cac91a85db2d5215242e792c308ce19842728edd110e1412990d1c516554c56331972ea593198c50452c38bf22c5a062c0c5165145d634088b720c21914bb0917496b74b2491a86770ce2176c5ad80e725864c543d68fef0a9220a42e75315863e152420391a1115a4c5294dd29b09d94c5629d82d484c71d8c0c182629deb513492642d59d5a3bd416a8e9aa60f42f409a52f79d5e3a7416a8f00a5b70c7c82b52c98cee14ec77d52c38bf217dc5925165a2ca173a959d44716114abea238a88a54303040638a7ca4d71014935529b8e360fa2947c6611db92d6e2fc85f70bda2d6a935cefb086e04b494e52638a2e49aa76ec64524c5016602c8edc96d317045b44d158a6e345291dc5dd299512ae2fa84aaa3e31b0c12e4573880215ca479c40911e541361e0872891cb0c244724d4d87f235322dcc66b0b713b76378923a97c70eacbca4a55893e3b724bdc3f707ea310a195c3f707f22f8a073c0e7065626da20fc5f907660fe43238a54865725ec8f8904d1836107c6318b5f0766198c186832b08421dfc42d88630ce2416c44790452f1e06449308d02a3e325ec20f91f118c62d7c1d983f7288147c64bd841f01ce47c4b50526d8c8e25628f8c66123e20fdc1fa8c43129610f463251f18c8e19844acc5f912b1413629080e6940f192452a497b8a56039a49ec15b23e1249e075897a883f039c168c5210a56336a0a3c6490c8a2e3a073c927028e039c16883f924d90b463318a09164d039e3238927028e039c331867f11820526432904c81cf249c0a3859b07f2198c33f88b520b608d44608865116e4184b5280e7041a561c3d3944b26660b4442b875502910cae331830d127a107c65f4147924e051c5038be306562c52503c147140e49c6b97866117c9281e4938147140e19144a24a078cc20cac58b4927828e191c4938b2317c2198c33f88b520b644f45988c3e924f2cc4323814720d619fc45a905b124e49c489e8a07181149c65fd913b195d41ae33086631815249e5a78b51162619141ff909c8c4f28249c0862725911cb6322864316c1051e396814724e2191c5938c630cc219fc45b88c120c22194ac08c43087a5b2a396c1470e5a49c493b906b296e4e0455788ef0b562194a168f8d124d49de8358b28a4e3051c5a3c3f7060a565a493c9272b0230ba396c933168e2e44594872d18d610f47c68c45074e42fa5a3c32b168d49b62fc83b32e152d1e1fb8b0911fa2d9c21e8b4719130ea485f49338c8a198449940c5818a2bf2529d44715f927e6189895486570c344aa414799120cac4fc8681116e41849e48147190d0cae64486470cc20cac33f88b720c24f246428a5325fe3372529c43d0b56294a935c72f24d549969328ad69913322466d89f9246b5da43404c898c8e19841958bb728ae19fa195c6470cc219dc3e280d724c61cac1954979a93633723fcc15d19110cae45a88c7248248d20a3c5ab12f1031610584e50cc2191447e9263116a22dc420880320c2521c84b90c3210e03140a381630eaa1fe419550e9ae5e2d3a52ec51b1d3d1f3633985490f9a50dc0798127102d292698090e91491240e1848eb88f9b196c339890301961fea2d5c6730b561f3406580c91322146c11f47cd8ce616ac0be87cd0a36264452e417d87de05f4112526b86121d0a539d5531899294e9358d1524d6294c06c8a7315aa2b5c5548ac50c8a19841fd867f116a20d4a2a8a1e94e741cca2a8a730cc249b43229134a4db2554538526b8a6e0c5433b83212b4929ce4aa8a72a4cb4f1466d506b8cc2282252ed06b07c229743fd42bb89d60aea529d2430cee14fc1908a5328aa34547564a538cee) (ReplayFast.packedGroup 6 0x3a7c75983ef2c3e2cdc68d83af071a3b1a360c3f900f25c3c852885d0c9a2cdc416896716c1179e2298a71062e2d141fa841d10ba4184a53970f160e19345b084f7a38a4e2c59b44538716114c9c088ed10121944a5b8a67288e541453283af125e0fbc5344453a70223bc43294b714d50e2e9c0829592fa23ba094cb5702522c0cbaa8b4e82532d3c32885e70e4a4e0447188eb20b622044668453162604a45a0838b081a3c4c5a8866909ca145c9a584f71de602e429c869106362614bbd8b4d1dfe0a5424f8d6e8253416c1fe94b116aa0e2c82d8f131a6619b42088b510cd2139428b8235046e210427b8ef3032203642a180b90a721a4418d85d1257604d488683db10d604a22f3d235169d114e971838b9646498c5a842bd857a19dc00a935d12b90af6282838b126600542f386c11282114c209867523ce490c4a68eb529be0b6c90b909d0579114e32384529283330c66f93351371179e499838b0c8e1b0400a934f1281114e2f3865f08a63bd44ac494199862f3c66f85f907560fd49a88a068d831664282c933083e1b0400a80bf0716197c9c4898b0a0a31ea360c6c126c619d43098a0e883f0e2c00a841f0d82479ca6f8940932b1dd48a84977857a495497b4941a48619d4209838b002a283c32d925d15f24bdc27646c19266005432393490d8124ae0cb819517fd114e8c88c08883f24ac1c58015038e24cc33b89770bce4d6c0ca841f2712114c507441f8cbe107a229c65b0aae042453192370096397c2c286191cb2120404384531abd24ae1c58933002a191c49585e7268a22dc401926b2e2e49c2495ccc3179e307c4958c9a8d8326545e74451815a03421c5c941270a0e2c8e28015184e05f405f85e70cee18543e28d1529f105f68f38875248606dc478817d13210e2e61393851266005433b9103017e179c9c487c501ae47a43bc926d059e1adc68a853f107e1b048038fe70c2a18642ab845909023f1c228886910424dcc7cc92ad07163cea936c65f131649b41fb8c34a713262c6425103a70a250434f8a0e984f4e1433a89410422490c1f68613141e0cb41da85730162309c7804a0f802a19dc30a89330bf2191c3948f03141e4d1445b90610eb2440a9c2c94126c6005433b91c50bf218549bdc7251dfd4dce1d883b319094d8e00a893312ee4d76323934e92ef307c4bb8c9aa6b7262c5f853518cc234124adc95b173e057c5e6495b82b6057464c49418c8e00544998941269e191c4ad8cdea24717e41d99122a6934d1445b9061213e4d224a0c647002a24cc4a0934f8e7e4d124a0c647179e34142fc943d0cc219f44a08c9aa693262c5cf526f807a49ba82ed05d22a54bd61f692f4927b511c5dc492b8cc624f234fc875125603bc34f881704ae0f6406588f10d7e4cda9a2c65f2a154ace18a9454984b0edcace49339266191400a8c250cea4d1405f84350bf22d1c2588c6c984b19149598645133617e44ac83f9096230929a2c65f0bce19f44608865076627da99cc3b726c54cce33a84132a494c8e1da925aa587197c502509da5264bda504c197032a2a52499c015213a2824961893319c9282600a8677141219d4309872506ae185477f509d8c8a00549599659213a5d545ea530b8f8a40aa97bc8dd299d4b26267853aa5871914959c5e70cbe5da433e527787622ada780c6bf23cd269e37d89a696630adc78047e987ca0f6c1b342cd8fd252ca090c0c1062a1d1c16695a7024127e618f889481cf0ffcad7401584a20054073452d8cfe230443290a8802b14b41288015166234542fc89550d022304432960f06222b22120c5492dd9005600a891904a214b45988ef513f20904331926c9deb0fd41fc8bfe8a5b3bd4128818715aa17e429688b29deb005448c818704a23bd46044b31830e2cc28c8c6472e2e32b2567c521179514161fa926c88af14dca0a418784a2039c00a8187123219cc20182cf0b3619dc28286132b72345429f8e9f0bf23bbc30d85c30b82120468d8ee105ea115a282c01504a2061c48c8647130e14120c3cacf04a246440c38a9aa32309445678663121e261c5734acf84a22b3c1208ef58e7e5e22567c0151dea09448c88663159e17e434088b520b644f49614ef5802a0c7495985f904a20904323971724ee17e412886470482198c33e88b720c200542908bcb218a3bd464b52b384a24acc5be94572e354ace12880150cc6191c18e867f116a22dc82d913d25664b0e4c38cbea5674acc77ac447076a0fac8d094b51de94ace830864711ce430c5cf52778a4232fa938cc7b286a2eb2935cb7d26162fc2357c6af0d0129aeb078a6aa46b2d44a9a8a6c8fbb0c4c3ee425184a248d468a4251a46a09425decaf9177a13b291aca090ce610d400a509d916e4a3a504ca092d4242748c851bd8e5646823eed519079a1f728c8d74d11da223c4c392c30d0145de2278fcaa2eb14ac128509d94125a849644f9784e20aa2780c40922ed3b760638a7a977b0ae417c4b5b81e203d40104acf863a2252531c3ed2d064644478493d83260ff449e4a09aed217e42958680940b14ac9f8495f8e5e0c244a44927a59e430a480c3fb11c9221e063883090b302e43ad80c4906314ac42c883127052166322888f10b24e523fec42b07d11f76a2380c72a611976330867a8c4f024415345ef8a6e22ca282cd1515ce))) (q (ReplayFast.packedGroup 6 0x107c51c952723ce3ad461d8c2f186e069432f852d170e23c42588c348a5b14841fa86490a59107e0a3815512aa107c58f44b1a7e612c42ee8c3882ab105433b9007028e14140aa8b36959f3264529c3a9271129261d48c7a907b479c0d284130cea3ad451c8c9717423284478852b0cbe4fcc9f885dd193d05562618b38828f25545a3883d149205540d68147171e2e241fa83a91472490c8f38b95172203640c8865f0bca1dd428a8679116a22e446095bf0fae2194b834a49907a0af45938afd238a2cac5248b28907b192441e81ad1472294c45b88c11006219410f960f018e310a529d62118ce4a3c636483d8432005415e85f9165a2c9ca4b88b71006294a41dc677200d17e62fc85e5165918869468af92b21187e2958ace8b5f179432f86210b5e14ac5e545af8cbe18845d787751422216c431889f111e16bc30f86788c431cbc290830d07ee0ac492180d9143e20f441d86212635448e2908bd2a0a70fdc82948758bca17b45ec41ada84a0ee40d6887522a126ae32f89aa8a9b06dc2a64397876e0e5a0aad091275a032c064815492ab2d1c4aa8aa50cea0c448918b1f1472420489b512392aa2d1c55283110c8e448c3308c3692ab25545a38987155d476e29b8f7c92ab2d1c209867523b654b4188935b0a4619844aa894b26414d6e59483b3084221748309301238a31aa8edd1db130e2e428edd1db0c8e505ca13949d10063e3445b8d4326b5476e20a93932dca2e448ed8afca727191ca0b836f07662ca29c4c7752f494d6eb1080bea0a70c349ad49b58bca02fa2b0c5610c92190c4da8bd28ac3414c2f685612e51414e4da905317a5476e29189549fa357748c94a1d835e19cc30091db1fa228729c2c4b1155d25263978948a6e7261c61b5137817e30dc6178523226d4d8eb7393aca6b71924899465d8a4619729a8c72b236d0e162028213070a0e3421583e92526533a46ac34b069a09640ab82ad04121c1c2ed87a088930fe4224479d8eb61e7446a88d7113e4184af9532d87fe4cb2881d3f302ea440a4fad0ff05f10cfe04781f713e90cf68fa86a121b90b1e15882c7067a584c93142c7a73e0cfc16351bb8c9a2d02163d1bb058d4b5685092d4a69f002400281cc9207145c4815349825a490a9a2c3f107d14bde18f9234a1434bdc8508940a5ef125c25184a51b293e266c58f93091e3e22898ceff1ade077c7164e1d80ca44c4a3e4d5b9c5238740ec8d5aa5df36acb6284911b394b56a398da8a5830114230439d9462468c1ce476da51a48043b652358e4a536a049c00728c1021e049808700413eb6b358fac824b0494921481d839e48d21f0c3e107ca0efc1c9423f834e49b20aac6bb0c5e18b474f823f07be03cc4c8881d02a94a7e1d9915485830f64b8f4169866605a499b42bf85820afc6e78ec707063a22938c09d0c1a0822512c5f5144949b604d9088a4d750a403684d8a4d317a4977526386124a7a92cc31f26c949560c983ab2e5548d62f58a2c933b0fd44ce515b8a3a572a423ca23108e58aa6aad06704be51648ad8d548ad74a342b5522581360802911c3bf0731344e33386691a2520461d98810a42f1c2c28e8746a3f70274a9f51c189ca31ba8c8c4e514e14546077809b02ce07fa82ed05d22753a4e1dc8e92a22305c41135103836207fa873c0b927c13966888938091a35a344688e58a18f0f14821509d855e586491250078f8a3bd27f3c3f92e193f1e9d692592dfe575c0648f998106008279dc51726953bd633a84132c2d3a4ea49832d212205cc1f7969d2381396629395589a8f1f24a29416782ce05dc0104d338322563a613c60124452d962a285e110152d7e18a94ae96a72bec0cf8b00969b1b249344b4ba5c613eca2e87c30df64a343c1831f1dd5291e9c08651148d15b62a2856c96831514749486789ca29c447142578a9217f432b866f10ce576407c8a5704ae559440b4b118cca4c04873937096072be4a674a718cca4faa533ca67270529ae06a813694cf351c8a94a658f7e1ef494686fb28d61e0c2db943a94bb19cc52e45938cae164a507c3db056e53da1c5c38b08ed281e1f7911902d623c411549b98ca6259e063944725aa162a4aec31b25812566a9590c71e061e2c78449419f7e3ff424f8daa912b44748e796b28717068c1c546d9add65ba4afa46c196062d4c0b08b3287171bf488682fa825304a41c58b650e4a5d54585938111d2211447186c1063e29e49e28319165d1b062038d3307da3acc218831506120e7c53c8b2f112a2534a878b4b163a2cfc19283fd0eb64dfc42944538e523c3a1c5c92502510a563e1945d0cda13ec1088659257a1b64b9190d327f904a6094829516ca4e0447788652e522cbca818a7900f2253458e42958252114c14a838b081a1b0458a92e3164e236c5af9729061a0fdc06c894089ef13dc42d46c187f20c4cb8786c10caa2c1a0a1c1430199250642d872f09ef20d48db438b968a0fd4b8790a90caa193442e8b0716c2418427b42958252114c14a838b0e4a250432893810bce23b41fb880914a62c340be9505075e2c7a4a0c313125f0c6c75945e78ca25c3a14ac12908a64e0447788652e520a542f3960f1641179e971960f1621114e2298a71062e179c4b0482d83221dfc8fd45e788a6179c2068a71062e19b439294a7160e1b0458a892f2bb2) (q (ReplayFast.packedGroup 6 0x41844328b1f126601e48744b1fa7022c5241fc2bd002a20fc98a8b628ef7261c5bf47338e661dec5094b13a2ce57b2584c98715952c1e3248645160d2c06b0388b68db35bac36c96e9291256ea57fc48f1fd12bf633b854126f23bea558ce3103ba35da15cc2b905f92aae1f2932121fd296652c833b01ce19dc92180f71a2a5372038c273011a01c2553c70d0e1e094a52cc67712661f124c4cf6b20421ce480c494f8ee24e8a49cc6752b7124ce19d950f01cd09d613a9066901b01b433d42f1a51e2a220aac7270449039e0f2864701ce2034b1040e7819a079407382bd02aa051c499895114b2155c1ff913b1612253c178493393f21cfc4994155857a039c1f581e5019a051c323895107fe05542ab91c51272067c9b641558c8e166c1ab8155281a067c5a485591689254632f972f162924e649c8b0105e31794323805482ab166c1ab82f10c8e503445b8b53033e41840aa4933ad6a4c3a178c65f0b360d5cbc3425187d60bc2073c1e5019a051c073825107fe197c4a890e881cf094432380e684a34d745a38b12843b257c5ea41e5819a051c0f28251262a051c06684b103ca094449983c307d6191c4f6821d01724eb45e7493383ca273a10ec2b107fe083484f88e311d623b4429882f10120c8c9b495930439094660f893304a22e0c06389ec84a3280c9d641e583ca4c5425881e5019a051c12885992a5e4f1453d42518962079412883c3131245d20f2c4b10b3207924c4cdc702e64eb406480cb11e2294404181fe83cb2624066864703c929663238663154e03ac52c8504954f0ffca07939d14b1262625880cd028e262400a408f811e3e624c4c599131129a64cf820693132a6c5348b7d1312306a534c6d72d3e17ba50fc5ef14f5280e05c89ed85620c24419974c926724cc58d42cb91c623ac429882f064654cc16549cf857a2d8a4e3d0f122c922362f685f719e10156331940f281a19f4446805492ab252c56c4949ac1e350c600490d8156008247cc94b19c5234e835894a907f0af458d483d91c623b482d8809046a34cc84b4831a0d6243a3eac2bd16a9140e604906b2e5d12c633b9234883f14dcb4040cd819a4dca0c3c6472e9a14c498e4143a70a2ab2066c0cd0b32051c2818663130e243c55741398c0e40a202ac05502860872066c147083e061c25885030cc6191c2fc85e50bee17b43ea83f929fe08d411b972f032204e40bd80cd0772243462c40cd839e01545c78c43139e583c0cc885d1006033209ccc711a8604e463547d5ae5e313a0c3c5030c8e524c4c181868bf3198c2fc465d82ce082209cc5210bee17b46298c4718ba2e4c1fc83a9013a56ac18181388bf3191c282c7d52e99061e5f086631296314a0a3c5050bf2479c92180ef0d76051c0c3865d1862528c61d9527185e1dd40c885e5186e198429086470cf222d445b889f20c24dc4934914f187230cc3a981790c1a27b232ec597107517e60a381870a0a17e461894a318762a944188b870c92509c40188b70bca197461b4831828e061c28285f918620fb420289c7294630ec109952723ce14b461783e90eea054419c922b1e2117e62fc8831080a415418194a3017e549c92191e701b2064441e4831880a528c05f905507860fac1099527248614b4a8683e9106247140b993ad26c65d0c8eb88d32bde0aa22fcd5630bf120f6324865f23b62a9c2f28775213e4e4c4768ab1111e595433c8531155520c632f88f914f917e655485371716192441f4505830e107e00a8647057a2c9c4d596a10bf25da433c4187883e061c282895f147220f46508c97018e179441848fd8612287a282c41f2486036400a86470a0a2ce44d58b3d166e5a843978c770bca4c423a2c6ad2c15061e20f8745083e061c92180d911f923e62f2853711f123f618785371efa23f241fd241291d061e33a8413030e107c0a382132102479c0d2883f07da14b41f48a03067120fe4af8c86830f107c0c389871579061e20f8187057a20fa47ec95f174122eea0b8c86830f107c0c3850514d1061e0a3841f0cea22ec59981870c2602fc59d865f2e9a14dcaa248bb883e141241fcaff13122ce23a2c95f15791a9e3ac8ba28b031014222441fa2a2160420f467b907e491ca674581878a06b420992432a1a479c07786bb0cea3ad40b3808f041259dc0928d548a5b490c33a841329ae4a4c82594ce883f454451c86a7017e104c82a91e70322490c06c83032a4e0f0c33a82132a5a5394059841f0bca19dcb2a854126f23bbc2bb95790526160220fc5e50c8e197c20f852d226e1dd457e86790a424e4c577452d8c8e197c29b867b1176233447e872f0a5a1d143c291f891fb23f44aa441f8c8e197c98d8537083e19e445a889f0eea4dc458f872f12a91a9e8a88147256628e433a84132a5a02fc32f935b0d4e252456b5151828e4e248a85393ad224bf29c4c2bd08264b6c4af8b5095e32ee45788bbaa6b7257c5dc533387820d9a990c2612d9d45468a884b0a637257c544528fab6e2bba8a8c6750826084c921818723ce3ad4999964b0ae60722296c8b5116e227c40194490a5a509c5e9513792922b2a58fc89f0cbe56fca24895495fb22d445b889f20c2512484f8a8a8a5b148c2964955a8322f4a296c0e32b7d12c633b92b329b1107e4a48bae82ab4bf45a4414792aa051c0aa84130cea) (ReplayFast.packedGroup 6 0x19d475a88f12e5a06ac41d41438036549c51c862b0a5a140c05f91e70322490c06c84130cea084c0bd952902860fb4b9683e9255605444ff414386ce050a281c6770c56006c8f381a5248626440b884130cea3ad4478972d200d0d9e2ee865f028e190c281836724ca0c2c7c6913286cf177432f83668a07177432f85031126318a281c5dd0cbe051c1b3c5231215050e2ee865f028e190c28181430cc21cfc1b38aca8cc32b24b5b96728c57006c8f381911472253405f93c10cee54ec3b8944921ca22e491d4515aa6a338a282cabf193e54d464c41ab886a555c07b862d0c6e06ac0d288f113a64444010401b82f6006c28285150cc218ac05f94a310622eea315c17b0036141428a862b0cc32afc56c94a30ac3262c05f45158a0a006c0bd85150ac21924a0b836f075e327a2b0c01b0a0a05ec28a8ba3075e0c44210978d10b914560bd8647157e22345774505803614142b086610c4a1452330c5610cc2051c312d611100622dc2f686248cc31584282801b24861ac433046258c4a202a358c0d90a6e0c447be4661835e1984b0888051006211442e83af08360f2cb1546618c8605ec55e86610bda19f446088652c1e2ad418988ba8ac31414a518af10d62051c00d85052946490c06c88632dca190c4f88a430ac22e42431c14702f629f41fb9729060a216c41a91b70e56533c6968771075e17b499846b18036190c45a83170036190c2829243035e22d43588537075e1084431888f14863e02358c17b17421ac41888661148644d446083f510ca2e6445dc421073e472245ac17b14fe2a24446c31313e2413a282c01b0a0a02fc91d93d7116d1416321801b10ea141405f45f98eba17e2418d41719c514560bd94a311762ada122c3bf27d1006e4a68a39048a145400d8d0f12be31c200dca39129a006a28ac245129a051c51c898b17b109164a681472c7a190c51c894d048a20c45ea8953179d140e32f8ad50e7e2b5a00dc147111a549c2f2865f0036140c663401b8a2a006a446d5271a123304423c5e50a0520c612291e70322490c06c81472a4e1774418873f0a062eba418d5270a062eb239fc5dd0a2a139433c88b5118e227c285956728911af629b93ee8a0b141432f93ee8d6329fc2918ba08bf30e94b2645058a6e5c12281c3a513290d9e18296728663533c168d28d0d79093e2ee890a849b0c941d28846848b197c4d741e5a69e42f488080d482f70cec0bd81e50bca0cec323817b0a0a07920bdc83f06ce0adc1b3824d082a05ec12286770f8a20fc1e2831b049e261c600424f87520c4c7a7424d82f620fc122824d270e140a126c17b049e091412682d1017e197c41f86b10dae243c53d42d1849a02fc32494572c41093641f824f02f6091419886b0840b14c49d8417b907e093c1b393870cc605ec1e2809b049a0adc16883f90bf25e1c2ed8205032220c215bc31b078a0cb413895fd04f259dc01080f1056e2572168c6470cc61cfc33e85db040a0644ba688e320b608d41fe96211965093641f836701360f14127866302f61804126820503220b441fc8831926e4112168c83f06ce4e1c12794931062198c32382d10cfd20c633188b5116e416c8309045046a0ff484f8ba886cf1cfc41f824f048a19dc1b387c506625dbc05f4367849e0d9c41f43318e4a0cc21b3d65515f90cc630083c502f60fac3998831111a55e41b3970304c20cc435b8a8c911b0c6420887630ec21adc12982f925e21c74139912090632aac3b087e88d6320c454b424f849e105425845058cbe141213ac3c507de0cb4afe827504f255cc010424f849e0914a8788d2849f20fc1278677082223e42ed86b1082a1f144469091122e3a4c31687bd29d643b41e28fc6911b093c47c86b1136a20fc1e281731a86176c33189330c8619144468cc107520284a898d4c9267176c33189332d5e028410281911a9a0ea4560493387f2198c51346b191f2176c331824f107e1ac49c389172d751ac6a8786b091f324cc41f867711f24e1c91a48f9907e093c0b983ef11f20f14196969d11e524ce323897c91f3198ca87895511f2504c1fe89328d63243c4aa424d881209322a9c6072c69093e41f8245049e154c52c938711a61ac441f9301129623bc32f899b0cc221944a4497d8cc619f42fcc97d1181154e2fc8553048a287252cc987153928762f686b1930e308a2a9c6b10aa520f605082068d63093c323883f0d6226d49c3889d2d751ac641f8d430d624e1c52c83fd130e198cb8788f88d63198c2ed883f2d5e2b0405083fd078a20f484f424f8bde093c2a9c9871c15093e2a982450bde529c7c3424d84e2093a02ac6630cfa22dc106894b049a01522a9c66308ad103e4c38aee84eb085c5984245a48620fc13a840f012a0912207c275297220fc07c81670cee543ca9d865d0cea103cb3e956b012a53ac35d86b11666154c876878306d21fa4148956e8cbb07cc8f34275907e0f1441f827524860d7e07c80fb0cb909d641f95270cee543ca9d8675081e20fcab0924306be2454ab887490f06516413a435f943a091412f957121da548488994ac86ab0d7c1aa42459b8e0912599d5550d76008404494448b5354ac72e85a91dc12c7e9c08b6296132c642ee8b1a91a7234c6064a59ae9a261c477897d195d24ce4878b08907f296415e8647107e197cb1088b71182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b041ab87f88a071a84909435782b6057c5dd42bda69e34920a3d1d1223e039e0348134803f507c2864015a16e1552009c013002a198c28182bd002620fc00f93150029007e4c58b36802b004c00f82bd002a254458d401f929a0d5c00f86750c26051a00fc013057a039c00a89ab003e140eb9785ee86af004c41f8015057a14ac4a682bd0026039c2988013057a005428183568a572c5458d852b161d14c65a7852b0c9d0d5e4d58537057a2514b978b26849f490c09280ef01e6205a0a3c013028e0af4073801516322c241278b14828f253400982bd0a6e00544d5853301ce0d5c33c88b720c2051c58f424f948a2c5a0a3c2bd0a6e00544d5814727e21774595895f16cd051e15e824f16c1007e00982bd0a6e00544d58531003d039e0738147161d1abe05c8511027d002e9ed873100151a060da926c835f06bc100467f8d7651f233ec7ad0ba519de3d68d868cbf1d4cabc464f802a1f52324c3b11449191e20493e28c8719948ad456d8c9a15b2312c64d26b105ee007817a8c3f1d6c47a45ef802a273a2f6c64f27f515862ed90a08ab30c5c4944537ad4204a2299c72d025114c615e8b068a470fb49d7450f8cc6344a281c647025103360668c3c81cf0cec07342bd839e0af2258c4111309115e08490988887196c28742ff861a105a119c62d2169081610a8a5a82f7005c4e9401b8a961d9a009c01b0466198c22184b100260814306823302f620c44c38c96846712c4009801b0cc61b5c30f90f4840b08cc102801b0cc6115c3318ae121e908ce258801b0cc60c7c1e3809b040a192417f8511027e04f405c80d9043e2004401905b116e08cc33e81912a790bfe32486630cfe22dc4019047043e055c05c81ff1b1204d2102c4b10036198c00986d7040a43d200dc01b05fe140ca5385608a0712c400986d700361dea17fc4b100261b5c00d817b05fe18341e3904302ae140c4c3875b2a822dfa17fc4b10026006c33b831f078e026c3238523055a0a8c37c87110d965dec35c88b70a620824103899f05fd14c62ed86010cfa1a0432f8531182d148e258809b078e004c0bd8523041205e41b082650da222aa291c013003605ec300852317de262c60b45238bb614c4459441f811641bc010440fa24e309a02ad6c71e21004e009840f003612c402a83ed12fe191c29b831520ca148c3978c22830f430c64f405580360154009818712fe103e02a8013081d061e54f8b81282e308a009d24b003612c402a818702f61d6432180130a661ca420f86070bda1c94811441f817e358432f86bc830f492c02a801b02f6061c20f963d1f0e287a20fd4a716e9061e53d8a9314ee058420f81868027004c2f685ee830f2904485401380aa006c009924b1531004e02a85ed0962004c00d85330cc6061a299c3ed0ab22a6a009c5ed003605ec009924b0bed004e009864300aa006c4bf85330d5e287a009c055003605ec312924b1526004c54e46258c862a1454c8ab902c220122fbc73f17dd17969a781fe828729a41044055896214842588055028617942fb86250bb61d6caa08157078e4d7a312ce0527921d6c04e88e9108a1f5c18f83c70c4a47ec0da8bb08bef17b402a45e5828601542ed84b10bca21d42fb88318eb655041e3976a828701540bd85ed130e327a02ac4b1080e0ba432384b10286006c18f83c7013601543ad93c911d223b442287d7111e1894418840708620f649da8b7718064b945ff4055828612c41e38407063e10c41ec93b50c8e073c0bd883b0cc6211c02a894b07fa31fa423ca05173d20ee323801b02f65d34476888f2f222fca418c6630cf9202e9da83d924b120163318b010cf918961d2832511a9050e25885210286006c0bd8625100a281432f8b8325ca30a2312c625100b198c5024625a5862fda291d0cd17cd050e25881430a43101c174414382f6191c258801b100a18943318143128619f20a1c01b096205ec40286250cc6191c0a18bd92246007a0a1c01b096205ec40286250cc6050c485852117a9050e00d84b102f62014312814324b20ef418f92dd271e026c3318647003e144409f80b913da2e3a0a1c6470a4614840a1462596fa1894614875b0cbe211c8fc8c0325ba0c7c92c83c7013614449c7813f14062f9a312c62516f9201632388050cc6202ca2b867c9017191c5d1930111da223cbc88ba0900b2dd45fb8bf50cbe5ae42908bf28e7f2decb1e8c148d63052c0e646618eba597a322c3f5214918ae0da90888a57197c322852b003d17de2f685f719f916be1df8f968b13081c0ff860d03191586baa8a9a82d3069c0b4450587f208dc82d885b00f1140e5ba975517e108760c682150b11006e00d82f2835724f466d4143908e2eba00dc1ab129a549c00d8143043a31244af8cc8843b006c0d5894d028e050c11e83250a060fec10e820b2792238c15888528a07253400d823d028606ac4fe8b9518ce259c6364367a5a2162a0d5c01b047a25348f381470322549c1b385030a0a06ac32389b70a47197c00f45058cbe14142f29053110e32b2282c5af1751140e1b3801b047a2534a938c451886510c5c44367929a211c0a341aba48603bc20986751d6a0a940a8c3c724e1050ea1180f301de0a940d786011d2215246ba401b828628e400d85608287006c0a1817b0a09006e00d91e7034a490c4c881710826) (ReplayFast.packedGroup 6 0x9d213cc72915b636347034275895a2fd2114d50300262b0c3ad80eb017e37d45688add15da19441d0411d802603346348c4b0ca221e2075c11d033603ac1f790cc833704749ea80eb04ea0fbc114950306150476195829504f2066c195865901d61c9415984090a7a469c30589cd0e5204741be9313122a05c443980b90a2a2b3c63d45158ca21ea447588812986327cafd8c90823b0fe42568ef31db23c3c4cb85631c5a07e46b7811d2e1912b61fc90fb1931102655d8ab927020c4c188d0632d190ace55b8c8519060c544f742798656183c0cd872505660c4413c93f30172562c8c1840906fa0fe470180e121f6325a204cabd148e2aea188c19b0656183c9d9872501d6104432c8a0f0b364c4caec945b122a036433d8171012e21cc104804109ba0a3414e82f90e561eb478883110eea46cc63e43118eea2ad213cc19b062209e21becbf32a6a2fc2188c7290e4a3bfc78785e10f2a0c4464c42b3956e3214a9a8c8684f32af45498abb157e13942b642398cde25a20d0cc092a6a302a0cdc19b052a0caa0cdc2790656196428a860b27e6469c05c84ad033620cc85386451529066e28a832b0cb2182c8d384ad04f24fcc05c80eb059e1d6c11c8a9717f6269418a95e5064a0e943ba938b079a0acc47188e911d6212442288cd06fe0df49c681a103365994135825b0f9d08e639f8409064a0e9484582391096038483090c30ca2336a39fca4b158912b619593f30c1605d4075859b2bb2516c48a853d23ae19ec0208d370b2a12b49f24515865609e428a80eb214e1d7c3bd875b075e0c5c3ea891502e21cfc3d247d598060fd482c477b8c8a2b323afc8312602055c39fc8eb10e620bc05c937c8a2b09e439f8ad90a2a337239fd30111d21f5c2fc8ac5081332b4a9a8cae8603194484d42798eb60cac13c93b30c16598a13cc32b04f20c040754279865619b40758409262619642cd82112bfa09c41df83350aaa18fc39f83d907b60e5413c87ad2ecd1cfe32c92bb209202bc0b880d08adb199c10691ba87c303640c8840904e209141f08a16860305d4305822927e60f641ed840904e20efc1ca82090f5a475c180432b81d64f04009832b2a062b0a195c0eb27820caa188c31101823b6c9c0432b8eb6004c3e294d115da2bcc29f8517202d0c1e3e2873e81d70c1c14a832b060e03ac2cd93d518622a9441d8bdf07f24f5487d8c3481d70c1c14a83070b3620ec18393d5065603ac2b6877b137a2fca228c5e108a24c022b6c0eb060e4f541958c8527aa1ba464340eb860e4f541958a93156e0c14190856d27e61ca48b7810301d6383a2b6c305152602e49fb882b106a06f455e4451a2c615b2183c01306560c1c06682dd15650c2e0098add0ebe2bda183c30724860c2c7e893ac8617004c19587d4860f004c195830706161b5c57b93c51a150c2e009830a85bb004c16e430b86160b7421dc013238a2bda185c013191a004c561877b17f10c1e195843b06560844185830707da20fc1968573275a385c228483f80261f5656193c519390c2e2ab821106160fbc0b9832d249a0ee4a9186b324a64eb2183c01315ba0c1c15887592ba11d7e0098a5315a10c2e00983f715860c2ca7d443b8ebe004c16e8aa308762b423afc013190210ec5fc43d3a45a3a7c1eb94f48657166c195883b00261f5441f8c5715660cac92183d318e63f449f943d380260c443af864d18d256d499d8c6f07a6219a41fc0130faa1b5c639864d0ebe0caca938c4b0eea0e94bd14805a6322bda3eac7d507ee20123eac32b06760844a9391e7082606943ea950307da20fc296872507d21d343ba8f10907f004c66286e919951f56009952715ba2b443ba86d7074a1f5496b8af69077479c0d284132486196433782112a5253949f980b30c7e4ea44ff85548f33120403e432b86564fcc05c8799107620ce18b83af1db64e2a3f8c7d70bd255d2195c83310761e641958be7079f308c3748c1c865719343f89301079e0fdc19588e323222f9241dc8330f32275454848338f32105495983f921291fc61d7841525661fc2402c013082a1f14a688ab3061a25bc3288aec8f331e64402883b17c21b5c976883317cd20ee3cc8295100a1e6432c92b306424e2c47188eb109223348458c3f077e20ec62981750c16410c8d38c4d0a22557241dd38b11d620bc3ad833b0aae20c439481571e9a21cc1a2887e900b1e6414a883b100a26f4605483b8f320a5440280df10764fcc19092b30e4a4654706483b900a037c19d8adb0e524acc190933e9067055c41848058f32201414a8aa8900b1e6414a8799100a2b649f992b301720ac4419938a900b1934861883111d6055c417887301724acc9f6479980261e6462b8beb0dae08343338c730a8a4c6432688e310824704634479980261e6440293c5184120c62a285e11d49201619d94d10f8a1b5c394875b01be040c70347f98bc215b23eac01321864c643288d0a8f33004c56e86d715ee151498c85e111d63a9441781572e5a02e49c1477b8cce55b239fc01329a22b72396c01319cd1af630a8e288d770eecaf446b9a7022b22179cb83172a41745ea401380260bca33cc31907764e3c9b24663912e235c3cc464f82ae15b2075c0eb01be2af22f7c6f90731177615892e88a6f017c0e2453395f218fa298c1ef2bdd14ae9ce8cae8a1b)) (q (ReplayFast.packedGroup 6 0x14cca6745018e523f3a27fc13f026e0c6ca3e446fa5c6534a08ccc3f18a22e2c6298669100d038e90f949a814f4abc573407d88224aa203dc6650a8a177c23485ac80b3358c74480291d2e0a8c15486f100b23af403d807d1bf2038c053916880fb3a246b1807d2a9e3b0203ec6f10052123c8b481090232373c055854680f7358c7448e9705460aa402c8ebd0de200a4053807b01c637e403e954f05da3b0427f8ec881c714040858ec12512373a053c2a91ac63a2474b82a300b23af4367848f1d824a24aa78ec71b9e37e405390dd1d9101ee3788d6300a63a24014807b0fc2208413582cf08de37e4aa78ec109fe038a237c87101c73b249278ec680fb04246b195dd020601f46e781191d8251e4763407da60a460202cc6f100a600a424480e31bf211bc942886910da20848a587e704d647ac3e38d2700fa0b3c1b6859b0212073c02c964b2422395a237c0e31bf2122436486f100a600a468e846f1042452c13591eb285e1f1c16783fb06da1994322807b0fc60ac48759129241209742a2948b064a215a322c4890f8e166c378942f00a6347c084851902065774760853d0a7e1c34267870f0cde3b0c6a08a550dda395c710952b001a237405994d30d1e228a237c4890d92014c01487e1103221a4693807d04ba4824060815f1b9e191471040e389121b24029802910e2038c76492090de6191c3f088191a4e01f490c825d0212073c6e7815f2df2388401e846e8c8f12244388ec922fa1c4c76340e389121bc4029886910da20848a587e704d650bc0718d268c8b00f4ba045d589ca4a8cb7e45a18cb24462256cc6325c6306a198c6f30c8d0c4698992e323ce14b40d28310821b004c086833119522f741d790c511de2194a259153185a253463a4331821a0cc42568443113a2fda256cba5214e2e0a086c10d04ea12b422184b18026429c5c244ad80262fe444e8ba6821b0434198d31325c6479c29681a507e20c46921841304260fa43a68330821b0c4408684438626594a086c311021a0c4c2218b7d1702192c2f084ad0c1e2dec330968d119a226a221d0a7062104361d7866d143214e485283f90eb60432188c31108860c4c44e8bf117ea031c2f084ad0c1e23445f744ad8e4a1ca40389022888719b41898a190a7222745f98bef213e418c90b431186260c445d185e106222e8c5cf864b0886183c5ce968d089e149c465887d26962e82221cba30e4a1ca496643118cda286429c8b9f173a0c449c0437d80d2491a15dc5a1131a54aa13cd6a7178904360868b7b0fe223a213ac94d200d08dea2c91c2830f416c258410da67a2df2027c0eb017e28e411480eb017e196441880a1009d03463d682bb132501c63ad91b8809f03ac05f82290c8a08a403880eb017e19ac32c81030822084402780d103664484b76854f0b921f043988aa6809f08a403880ff01d602fc335919310e6181432c93cd021a1ca4108804f030e06cc0f69121242a1d7a0c3c22900e203ac05f866b0cb218149e6810d0e520364103839f020a044413a83f92896216c42e905b20c20c5caaf82370c3a53ec0c342758eb60df2088c7251e1d0416394872500cf2b6c787404f845201c407f80eb017e19ac8c988730c0a196434b8103059e4f3408687290e4a120410881cf22de12b42218def2062370c3d681ed20763a04370804f020a1f84410914b217211c479f8ff900ce44842e540ad8c0a18aa038c22901d602fc32c93cd0a7a08a432c80eb017e4f34302866b00e2043439480d1015a0a340f69049053a0f5c1ed82f72566211c13c8275022102b607580bf00e203440da82290c0a19ac32c93cd09721a5c104817114a202b495d83db016e13ac8ff870f132502b63928211044237cc05696ed2166153c3da82bb154d0346114865901d602fc9e684b90c0a19ac34b87250ba2175431d854f0f5a1ec43bf80d125765c445534071845201c407580bf0c8b196441840d181d602fc3358605040205c410882210c8901c611480eb017e18143358659279a01c4086872901a221cc0f688aa8ebf20cc41d44438e521c948b794be821b05d42a4940b088612bc2e740d181d602fc11486050cb219ac34b8071036a1ca40688411141e043410493d10f5a2562256c7290e4a45bc8188f110f16408a086c65901d602fc1088171044237cc85940d1842203ac05f82290c0a1964335807101a206d40d98321055a07b48248d73054e0f5c8c687c081a3011c01f84dd1be6171cb764071845203ac05f86050cd6196434b84ad0402081c0b8817501a24aec1eb83db021a01c49e880210a2a18ec05b410da5660c84086884681a303ac05f82290c0a08040ba81710cd6196434b84ad0422088406880ad0ef620fc86d841125660c84423875f2e9d211e394872522de3dca41fc22901d602fc30290889077406c7cf8fa30f1e40d2419c75311523e7c80e87951f4920c629e93cc900b540c2b147d5836a376a3bdc7b10efe4e9a3afceb10f1654aa2b0d2d50ac21d7c4a0849b1f911d7e25396f28e7f004c3948fac8c4b189433ec0132ba51916b7c80d1015a436a312c01315ba0c14559456380262b0c1d78adc8a2b19c433e44ad82ca06a410044098ca24d1a1d0c01315863a9457b432b80262b0c568862515ed0c2e0098805158501c60d9847500e10ace62e8c330c4a310213ac75b0eb2) (q (ReplayFast.packedGroup 6 0x27f22bbc64b270223ac440934b188a294c636456987f254522b1c15d025115363ac93548a7f195c442450f8246050a1b5d0ad213d0d56a1e82dd0199047e1818319063e0d544d2811f018221d208fc36b1336269416e80cd271623ac3f7811f10d10dae4d2802f294e21c20f0cdc91bbe07846f243558f860c7c18c82950e4a034c6f892a1155a529c5c7432b9ade37640858e0284fb309413e925a85a353aca2e4245848a21e41f688d313560c94017890b07fa08349c588e3219a214c15889a4848b26ac46983a3005e242c0c9832507fa1d6c1228157069a4d1c8608842848b234c51e918712bd06ee30e932e805f0dac01784050ce63a7c0dc86131d6a4a74a16893507da08443928245123216ac4c888f125ee06ec112813f008614ec168848129d2278c3948f291ee640ec6e191731e7d09160178725126a0daca5181290ce6184c2028eb5253a50b44d5895f07561d6451e824511a65cb41e091d705bd09161088157065609143938fa701620d521f0d2cf0f450dae49a83278e4a042429f919d1de5096e4c38a3d01990916108872701620d4a0ddc039006e5cb2017c405001a02fc07581bb005e479ca6f95cc805f00bc0dd800d017e03ac92191e700ca0b9c12281c8805f06ec20283ed0b02096c01742818bc2254a017c22b005e18b475a425b850200f412d816b12e9096e12d82818376003405f80eb227216c212dc00d017e03ac01e88772332479a0ddd1e72486003405f80eb037604a449a893105025cb48eb825a85bf3b1c6b781dd1c59096e30a81cb076a096a140c1bb1262003405f80eb025224d41f6825b143a1c9a006c40507da003414082df045618b4adc8e9f025a16041c29582801b490c00680f7019603244c889770489003620283ed044a08ac31695b91d3e03bc006817105b50b7e202893507da0a04112822b0c5a4204adc8e9f04aa00e497b813e8503032c0648f00805f0894115912f005d096e30a881d13c626a2122c40507da084434e840507da18b440f923681d3238c41a909c81cb1cbc19383d126d223f4184825b01ca03a416f87c92cca208a114c1830251066e0c1819b0a9a23e2107c587041d066e1838569048a066c11482808337350c16e80bf0336223a122c3070ad215dc122877f06d60b7444e890a86d702fc18385690ac61aa4a6883f90cce55b41b590ab10b6416ca5e83e1046909162bb83070ad20e7c3b088f30ac61aa4138824507f21f540c890ab0a1e55223b0c577060e15a4206839f002620146a182dd24fe02fc4d2890b0322199c18697268d530ebc48b4577aa4e15a64e9856905ba26522b4c9d307520b744d5454d90f20ebc16e88d086d70ebc0664281875e225a131c32d01d605cc1f791c5017e496cb4e81b507320a040ff4183839e273c1d983b111760cb41cf840d05ba285c3e2913f128217ac0c1890f032a098c3e887790efa1cb42b483930a9a26fc04f861906d515a6138839110ce1cbc742454d873e15349ce88668a9b0c6c9c882a304c243fa1b5c32d204e39f4397839110ce0c6c17d939104aa0f6caed90fe84c71f1489f89410bd6073c13186151296353c3ac902b06d60fbc926871922ba40921b5d5b71165098e89f82631166073c7828619013e147c0ab8a3e84c70cb410883ef247e465c92693210ec227aa0c1c1cf139e0ecc1d888bb05ba285c0be88b30f8a56dc4a5854d293215a433a8213073e0244131818306d61aa46ae87170aed287605894b2942f0ecc4ca4a0592d24e343f84a039ce61cec39e902e867f07c419f44cd899a00ec23149ff819a219c4cb8a2f133527f63258df693e324d42d64013802654424f7c0132c7d04a600981288d8b004c36249bb802626ea4f6c013199d278e009966a93ab004cb3a49d3802658a24e7c0132a3926de00994fc936b004ca7849af80262c72491c013124526ae0098ad0934b004c559499b80262faa4cbc013165d26560098adc931b004c683498b80262bb24c3c013189526160098bb292ff004c640497d802633124b4c0131979259e0098cb492bf004c57b495d8026342a4aac0131855254e0098b6e92a3004c666494b802633aa4a4c01318e525160098d009287004c5ee4941802633b249ec013183124de0098b849267004c61049298026301248bc01317f1243e0098c109217004c55148f980262d5a47ac01319c1235e0098cd891ab004c64e48d380262b0a468c013167d23060098ca69177004c64648b980262dc245bc013161522d60098b5c9167004c5df48a980262f2244dc01317a1225e0098ba69127004c5ed488f80262a3a446c01317ad221e0098cca90ff004c5794879802629e243ac01318d121c60098b9690db004c63a4869802631ba433c01318ad218e0098b6a908f004c651483f802633ea41dc013146920c60098cf4900f004c57247f1802632523f3c01318c11f1e9f9817502d2182c06481b1011e08023d8d6ab20f51d3698694eb21b23f843488fe88e6318242ca46ed89b61a4426e43499e063a3c76a83491c51198607c86be8a53137c33084da8a3f2ac47674519a2de29d472845138a322a142898a868a3314645e0851f1795146629485191785198630492968c8f35dc0e88e308c8b35dc4f18f04830b19b434d81850d31177e0558123019d144e2948513151116b632c9091009d151e2d687710a86) (ReplayFast.packedGroup 6 0x170c812412782ba1eda091d2e300f600cc00f81290b3650140938123186d049e971807b0066007c09494051f42036401786650a8a166c326812709f608dc39582510baa082c5c3423789f6481ca2e4127986a048e27d945d04a2481a03dc7c300670acc03d92e30cde490c8f38191024600cc6298c5118aa195c2568c4d0bd61474234866501b2084c62784e50a0e222c87285470b65048e00f81288067479c0c8924301de036433784131d6a0acc97184ab095a0ecc0918c5b18be19942f582372e8a31642c08511024e13949c0872b102e238ca678b8d118e1dc48c693a3123e141c1bb8e9d0eaa00ca11bd2e3024612ac25682b318be316c33284e30bd60ecc8f38191248603644068691046e533c3b8918d0f3a30cc8e28b8d27460ddc3aa8c590b02145c2728ee11d3600cc48f42378cca490c06c823689c74b8c2568c5b24860364209866f0f7e08de395858082470acc25583b30cde195c8f3880d2486104c971821302461efc8f494d30d321a5c94686fb0f0650ec095838d0aea279a091c2b30956490c077866f08263ad48f3880d25c608dc636851d02461a44093812b18ce205c2728b95123e11345274123a5c60acc11b84ab0766048c4b68b94846f0acc255870b076612b433791e7101a104c11b812309c614742348f831fc2516438882a10d96161a271d2e309c62e42091c66f248603bc2098eb50566479c406801f0d3e205c8e2872502460f247c444e3876625b211bc70b0bf619bc92184130d2204ac52782371df912b63379714895701ec15992e318e217ac1d98c6b18ca139428b8665248603bc06c91e7101a19449c084ad09c6238c47488eb188e1cac46387d7110206dca67850726961dc4309844d0f3e31743838539010e136a159c07b003e4b8ca168129056612ac6238c65095b0fd41d38651214512ae92180ef042619bc971942d0cae47342a485fd0f9a14e49a496ed1d2a1b4c72984ed0b9e1a8c86c8989076617ec2d842b3a48603bc109866f25c6007c03d812918a6195c8e685490bfa14e49a496ed1d2a1b4c6268e5309da173c2fd89890d46436203dc07b0aee007c25582b325c6317c2ab8c67089e2cb42f991e7032219bc2098eb50c2e51ec5ca87590cb2281c4e68500856715dc03d84ab003e4b8ca1682b316422c942f883a926021d6438592ce856750b42bb807b0956479c0c88557003e4b8ca3d82b3171a2e242f9870b074e3912159c66f25c6104ca16950d248603bc52e91e703723a5475a86590b5623c44ef83c9044e055c022803905661daca2c8d590e224d2435184ed0b7112ae00f92e30a7212ac8e586030cb204a4adb855717222e3c28b89dc895719bc2098eb523ce007c9718b2d101a0ecc2fa854d26021d643b888e911da47a404f88990fae20243d0949b0e0e2e543768659140e11342558c3a80f7007c971807b1652501431693010eb230dc47489c3113217b45c8407ba3ce064403d872b095901ee03d91e72486007c97180d90cca155c09485e32dfa19cca0293010eb230d447489c3113217b45c745e3832219942ab88891116200c83090e5293642bc3b894cf251a2be42f19381171d178e33782130cb22424913458189c6316203dd1e70322490c06c866500f612b439584e39cb25bf2256d4cf0ee22c4203dc01f0252178c29c851123ce064492180d90b36155c971866f04263164256807b23de228445284e310061f64a4d8643171e1cac32c89c11416533a2bbd2e30aee3144a168c550cca16043208659189e2e2c272820b168116062bb866f08163a7c0db942d0aae4b8c62a8c510ad6155446d80ef042618fc62784ed15f21c5406b869d0d2216022bbd1e725c615dc627801f1646155c06b91e929a61a8c38986a90d3614e4626845d0be645da354c5c311b915de2bb92e3187e007c591866f0826314475a83ab0bea1d6434e868d140e2e2c9d189730eea1c2c62a860318991a769718759003e2c8c2fa864d0aae313c28b87a313a223a44758539113222045394577a5c630fc618801f25c628f4591401f93324b8c3378a392486479c07781a50cfe023c2bb8ef50f86007c29c876913e6183ca148c530cb20114863810c803f4b8c00f85771dea1f0c9898c4118ba31341d4823d0b63423485f8b8c8aef4b8c77a87c30aae15dc00f8a39262619bc34e85390b6219ca34ecc4d14a631022d8c62d0b62160632685450b02238c97f45818cca145c2728d4b108115de00f91e7034a490c077808f1472266498992e30cde31b462f85390ed2183c8c5942918ce31c462a844d0a2e15da00fca390b0212b400f462d98a2294c62244ada5c608bc256846918cd007e2c091e70322490c06c8a3925c619bc117862d25c2035c2568c6718ca1cac28e8665003e01ea316c58114721f0c31692e318ce4c4c97186739886313c5298c648c5b16042408a3923ce203498992e30cde08bc50c860b0a2212b46218c670e161dd42f4874d25e516062c0852723ce069492180ef011e4b8c51c880d08262664989866f1dea1f0c2d885870c260a94305823d04120e7c316846918a23e3485f8b908c5b31545ca818f1891184e638846918d5161e7f186910b0d16c6209837323ea533c82594eb0e3d161e7f18da31fd612a424f8ff5046e3ed22c0d2e31472149c22793131dea1f0c2bb8c5518a21d642f8854509ca)))) (q (q (ReplayFast.packedGroup 6 0x43bc3fb8627221a178c68c85799b8a125472d81d11c49151e2a3892b19850bf6201831d21de251c21b83dd07b610e4483866d0af22be417b82fd0516434c09a4579831215e496f467f8c1e17b404e850f8a1e04f2339d38111a919761dd831d26ca4e3c21c4643a87a26ba31ac8972eaa2352310c62123a518b6375921c8a1b1b2412e401d9c72007470f81db1c6d0d5e286835717351886515804520d1184e5718bc52c1a33c21b1c3c106c5016602c8ebe8c231a2c2de45198e52062428c45f38eb61fc212dc99704b625222cbc15d11810e16192926282fb1c940be434382a2253404782478e4a4bdc123417da5ee3aca0a8c4050cea25348f3924302a205f4a8683910ad60eec3e092db063e4804a37876706123c447a487891ee505f60a8802f02fa2234397834282fb101496d85f3299e0c7c0a88725070a1cbc2cb8f71235e4bac50186db02fa0a9a2f9c31f080a4b6c0a8894d005e1cac900928d21ba1d9c1a18597a13e23ac41793bb11aa0c243ad8f7286872234481889a82a30d0c383894d080a4b6c0668151285a549c43689970bd61faa1a1c94d005e21c408f924301de479c33a840525b603343ad81512a4e15ac35f83bb132e0244156815b07625a140218e3c82a32534017834310e2261c84f85f311d20c94422875b074a58acb00816d1292055c4cb815100f50d0e92180d9005e165c1a1838511190d0e39792f7061200bc3ef85110a3a00341a183fb130a427c475882f013e47cc9c1434385620c2447288fd112e0d0c41b45f38b2e490c06c894d070a25fc48080cc870b17cc1c288868be71014105894d10d259bc15892e925b6211a1c2c385129a21a21c2c309063e549c431924323ce49d47758847070a0ec475445ed813a14e409f45e39cfe36fc0e88e4a8bab16e42468db48b7316c42d984a3091636822d9c4a7094a2bfa2d8d2ef2d8a12a42498fe089c7138c60945ab897e47422c3c62f0c69160600b84ec8abb47348e584628987130c530934d0ab915de7318d6f03a238b22a8ce6103a238aa277cf7f1f2613bc6ef45479256064c60f41e383c6397a0eacd5b03aa07440ef8e5e83ab35ac0ea8d5e8a0f314c1ff8c0c8a03145c75c44f78882334a271cc59122233ba261ca610986126c2418da0898736542478fb2895746d49148912883b2ed466a8cd716ca320a1d3c10d15b50d7e318922e86232a849e642578a9219ac209825711b63ad4a1b810085674f5409442398472576404a835e84eb15242a8818a844f1f0c89f41bb8eb606b6a258d4d037621720c1c3ef25761684921899f23cd05f6095924282cf0f4441c82e2824f0c4c7ba408f86120c4c433407780a601da03dc08f00f619d4209894d2a4e543432e956125ee45e2047c07b23ce069492180ef011e14244a695272a1a4bdc093820900860a8a093c3c704e901ee019807b248603bc8f381a5011e28e44cc92e30cde3bd409381230cb21a34086816726e9049e92180ef23ce4b8c33f93132a1a28e4337823d1432060c086407ba48603bc51c92e30cde01ec30581230d1a3bd203dc0330e4a003403d924301de479c0d2808f14723a54209931325c619bc77a858702fa4d2409394cf29d643644c48491092636ea0becfff092636b2093c033248603bc8f381a5011e4b8c33f93132a1a266488a967703da0c4411383f08247479c0d292430826084c0918621299d048e109904b27524b2a03dc51d0a4e336a006c00d006601ec00f8cd30e5e240c668407b8246003400f83f7061a490c06c866f08263ad48f38033024e05f432c8a0727ce455442d8835035a069403d822791e221ca0d6c8fd16b105f60be8127024604a451c81ad197233e45298cf6835b00340918129147205f4093801f098632dc6798a5319e1060e9a4967682fb0034091924301de479c019812914720694047810d0c164212093c123001a4c4c0944123801a490c077866f08263ad48f392e30426073c091942d036e15ac35f81270cb21a7c47886170aaa089c913863f00724d2457c84ed299e1aac8c6838d1ab1049e006801f07ee049c8af8bc2824f003400f83f7061a490c06c872f09ee1072091c00d003e0fdc186924301b2048c65c872f076613dc8aa4123801a007c1fb924301b219bc2098eb51422216c42e883520c2049c0918659140e23f49c58c90824f0e9c006801f07ee42fa091ca1101cb2174830938117810036006894d0fcd003600680e5024620fa072c8d7107e130c418400d86da20ec09387f1001a22a486288e311d620d441788cd107e549c45a83b102b658041e580e4801b1fc43ad942d0d3e0034308872913764c2a093c40b035a22d40c18127056605f4454412788160fdc0934183a5b6060a159c40b217e049e96d88d68247490c06c802f115224044b4407b933219bc32c89cb02e226443fd403380f61c2c019840525b600bc72392e30f8613eca2e823725b23bd43b685c303124edc98f89ad1ca101ee20292db1f4203bc0178e4725c62d2ca51890501221f0c27d945d29a64b643b686fb08fe170c3518189276e117438886d9135a4c7c7244033863e0eec467401f80661f0c00f80330cae3e8433792d90d3204b49718eeb046d007e019802f25c6007c5c98c6b1372319200fc123006601ec39292e3003e04a40178e470956049c1598c6689572e54159d45d0bea) (q (ReplayFast.packedGroup 6 0x10aca3f41158712101ca74806b220e070c10a811524ce0bbc3fe87be822b04f408a818e83e3079c1c483c883cf0474338828d071201ac1338191073e07c41228285078e0f140f385cd1a36499c09e804f04b64734394895884b704f408a80c283cf0e2c26f8a390ce2079c9e691cd0b0e19642fb85cf0ee2096c6558cd5176a112c641425b87f2106c6a6885b0cd221241c08cb8848b19c4133910b21e2271c1e383c52be20e2c2c381e791ae1fc4a1f8968823b43cc146828b09be04740358389225e064413f81e70cda09140e3934f078e0f1450c86950e52117c32c8349083a388c0868612848b099c1cf800d244e02fc8c5824519562eac563865506dd09161cf87750702212c8308245213e2ed2122c84d10be583a0f3c38904ce06441cf894512d21dd41c0884f102a079ca868945071225a40c8839f04ce1dd41c0884f102a079c006880729a219d4426885f08220914ad488d6848b084c03583c7085656e4924911683cf52c449e415988224dba08ec28d05160e2a06dc33b01ba036c0ac89ff10da37d408e415982b2047606e8867075e0cec08e4159a85a037443380db132e50f4438875b10da50144a481e70d3e05620f3c987136a0c945f188511e85036e06e8867075e1d6c19d81e701b61e9c47488ef0fae2194122825b1472549c11e886d130e17e44a4425b83ce0cec06e8867075e1d6c06d87a711de219412288e31092026c4cd825b10da422c4c383bf22061f1439f425b81ba219c06d801312de266c106875b0f4e23a442288e3075e4dfc4298323064a220c4c3424590ce0434a258a391335079e06e8159aa06269206ec1590676037422a89870eb6073c12d943d10e2196c91b887502ae102206ec0dd02b309144cb40dd83ce2694122899706aa21c41dd8407023e111206dc65110e900c60c9832507fa0ec447188e920b6212442282311c360decb21834d01ba036c3b9826b006205643e74245880e047c1e3844510e221a44dc887483cf27e4a1e8870833b19e44384199922e190c49b418f848a030a0c3c50f027d030e44797551315000e00187c481775a9c4af4003831e242c4478003135602ec4d2811f030e234c2d880c2830f02ec08f800324ea26aa061c90b287a431443c88e3077a061a05dc18f1216223c05d88d3218a189c47140bb800626ac19683b507d6063c485888f264e203c21b4003911e000c10580bb11a643142ee88e28177063c48580030cc2223c0c7890b0006425c0ab83eb07fa082c84f88eb11de20bc158936910ae096419183628007223c0c7890b134a02ec0018a3e8177223c43c950f06fd000e1fe820b0006234c19283a50eb6431447188e911da214c422880906960b0ca434003878e0ff419d909f11c623a4aa8905b0fae02ec06194b1087e000c2d882348007073c0ab8923032206640ce85530006201c3fa870b02c61d642f88374831f079c0c7819b2afd063e0f389950a5a26ac447819b031d14b644783bf076e21e41bfd43d11a50b8e1f5932283cf079ca8781e707d6084c171957b13550b8e447924301b226941fd88e510fd079e447837f10f2234c0ad83b10caa43143ad960111c623a49a383d1079620d43ff88450fae479c92189ab069e06440df80d901ee096421f89a50bd64e8c3d081e70ee21c1c03983bb299e0ab4395830305c50dfe8f381910cea42044d594a3087e10141bf88d307d656c408f83fb059e084c105852d056223fc84f437f8eea0c941d290c50eb6238c47493a3109221143eb85e906fe0e04b21879b100e0fec13382590e0e028408f82a68cff047c4d287070d7519864008627a0b610da308c9a5023e45fa121c65910e64124aca805d0485178e29c867e86cf19541b345d58cd222322dcc8b30b675d5447a45b18cd221fa2bcd1e700ca490a235c28f05f511564c383a5019910de89d887e87bb02d41f44377839e08640ad89e884df0ff41068853055e589207dc4110d6e27d207bc0f7059e03ec08f942d2a4e02fc33c94d1088e47a4447887911a61dc41d885eb2cf503eea8180fb01ee50b433d887f111e549c8f3866123ce064443c8655041602fc1b682cf033654ecb95877107220e342f5895f1d2e3afc761837726a611ac37884690c321d5c137845b08aa3af21dcc7590bc24e8a19fc3b904c5020e041833e871716c42dc85b30baa367a18ec7c304590bf604892a4845b0c7421c83c70cba0bf49718129045a027c29c979b038e189a116c31d080610dc1ed84390af208b4145812b05ed08b618e8403086e0f6c32e923d0af2178c1c582fd07ba251c21c90ef25c61a640e391d503864b6400b80d5026a18441168d188c230a345de86110d531c9434ed13102511a66392812905fa15da2f1d11b223915e6201831d086e197417e83db087243bc2f1813f0af203c406a92e323aa04a4313c7250aed178e18e8403087210dc1ed865d0af20bf41ec92e301222d6c2f192d9038e4cda2f1c403086e1a6c1ec84390c2e4f0c1ac945c8af30bdc145813c8717100c18e90ef0716027c29c813d027e03c402080d487170e2c32e846108be1a9435092d90f0651721c5c65d063a100c17e843707ba10e4971800701224754020813f026a04a439281d50d161a1431392d90aea0e2c31f8bbd051a178c2bc8cbb1cd1189e18e865d0806024417e92e323aa04a43928947008e) (ReplayFast.packedGroup 6 0xed406183ef24ea0c0c8e2895f0422493415782630c9a1d6443c80e90bea10fc3d395d511d202e444c864f2e5903a6061802f1216063c0b983b507de0844926913f0efe4684a5a872b134a07041ff895f26020c240744173831e030c21d8173132a26ac1fa819b2d4d05ce0c783c10186063c21d80c3005e242c4d5817310f20ff413587710eea02fc509872b041a101c164844506064c0415888e310a620d41bc41739356030c017890b07fa08340c783ef0dae0f0c0b9895f05924eb498082b101720b2a164c611031d096e0598a3a831f063c4ca831311a61d6c0c7899511a6030c0278879075a5c643d283cb11f63b6cb2081570172480c4af423d8172299a0c7c0c3038208f405f895f005e242c0c788d323421dfc185872b11c623a441a88450fae096c43c8723077a1f54181811f04ce0ffcb44425b8eba10041d8815f0c9259041a78259077619fc1849204847b234c4af80c301d615142f0887902be0e820e0c98b018621fc32d83ed2702194447588812956162a072d0e3009d01e648b83b11c6500c62fd800380f2000c66981c1006226e407241c1800601e46684003924a000a006c7c32749000e00188b50382201c006893d047a096c164880f06fe44f2164c031071108f60e0803101ca201c006893d0cba1f9c00188b5287a1fc41f583b5065a4c9c407913b107d070600188b500620394084943d0d89000e0e093cb0382000c1458729263e3c5a0e0c0030382534440341c1a5ba000e11e87c300620394a5181c104b600344a2909f0006238c47580bd062a212441793830592047c1e683d12b62479c3f8819105ad08f60e0825b006203943e1893d07fa427ca53955111c623a44038845080e4b6c12d803101ca082c3f885f3140a0c94bc141c18f8600c4072820b213e529ca9388e311d6201c51f893d105e19740ab87e707fe0ac49b4885304b20d0417187f082434e2c3ad88d880630704418807911ae00bc49e8121038201e446b950f006104863f38441107d00c60e087f100f2235c017893d2716238c2f98031100e4bdc090865d0806148c12d839f064a09bc45a87250dae08f2090c07911ae0fb43f3840708620e7c03c88d7005e24f44fc82e904b622d4192819305b100c60e0883100624f143f3403183824e2c47588cd00f2235c017893d105e1fbc1f6883b059e048412d8031219a22d2090c8310a5e01e446b82710776048211ec729263e3c3a0e0c92500f2334411e8c4d03821ba466941c180f208f462681c119a108f6afb807919a208f4569872519a601e49c088eb1102238c1b78c07041a194432c86690a2e13942c5934b10823bcc05c844d0a861a44439822b1dfe0fbc2788cd502fe163c18d93f52e8d0dd62a486d2847b01e411e8cd086df01e41b7823daa6a334a0e0c36f09ee301a03cc07901ca5d541c0800d047a138a03cc381001a0dd4189837b00f20fe442e90d520c207049c58c8e8713418484f80e48703105411e90df12c1038e1d980e2847b0c4c11e8725125d08f611e83810c3a194456f905f01c233ba1c0c983047b08f41bdc37b01ca1f74609437b86ea0c4c1bd88ef10ca10841d783b305662fba1bdd381182508f61ba92e3047a0394a2d95d901b203e41898375030610540279093084221843f7885d20c24c049c58ab91922324c2929075102d08f61ba92e3294e0dd44b2896d07ea0ecc12d931314dd048e92180ef0cde10d451c8659047a048a1bac41506ea003449e83f906f60e0407290a92e1e21743209061212217cc3d24381801a227449e437b916a003449e837b070228cc89f4381916a096c006893d133a0dfe334883e86f7545c4a24375aa06201a13bc375206e09dc820437586ea1e143c8902c86eb40e43c3901e84ef1e2c81541c1a38a0acc0e0825b266a583c68b8cf083830dd41fc8659140e471415995172d4e33f40e0840d04ee30921bac3b305650dbe0068ad286c729fc0608b9e86ab02f4a33434d96da3b7454d434ba23e003c008893a8693075409443018c6e1a5a177c2ef116e23440b0895285df27bc2cb889685871c6478c428b8f864d02142c667032a17ac1d8879c84ff1f0c12842798dba41e2135c3ab2a6d039645480e5124a2ed2072c0e504fe0fd41fc825b285a2dea072cbc704f22a1418b826b160a0ecc072842084d722a413c8a8504d62dec989825b07ea43ec5e042798516096c454827926260a145bd42b98c0a1a0213cc8a90516096c3368b0507660ae43bf91a1285a2dec1fc82790bfa1b9c7f7882885732c145e39517001a2dea145cbc107ea179a142c3f9113a09fe18990d5178109ae3338a8520be03845e1425b84b632ac13f8bfd04d62d0c8ac944b10ba41849c08cb684ff003413f425b996e25a414a825a84ff09fc6558969050a0a545d54285958e583465b427f958e52dc65b426b996e096c4b493d5060231e212dcbab137232e2122c5f515b1079e276871705710476230973308bd045608e838903ce09141458114848b19c4035950d138e054c0e1411583ce0e240358115220a1aa20f8c0d5027d045608a8389023a19c420881e7051a084c21a924324ce0bbca6783530b9a0e2c26f81f105ba201a0f8c671086a473491381290c2617d47778e2902ba144a08ac1e7023a19c41c481f1080e53a4142918b022a084c21a9243031e499c17794d1299e))) (q (ReplayFast.packedGroup 6 0x27549c588e3078e214c15f8ea8858f06744c2830f112e0c941fd83a113aa24dcb2e82c687430b74340430f880e0fac16e80bb25ee451a16ec30f059e047c16e88970eb6580a187c3a110e106760ce867910e106760ce857302125344074889707621d6c187842f1d964b14763430f8ae604240ce80e9112e0ec418790d68ae702ec16184010ae64b6c44b457385620c2449b83ff13aa595c163c837037b06f4446419d858624dc4ea88b7077a067497b865d252a21c444b83ff06120b1c754419d817653440ce80bb074326f444642c3911a0544a9380bb116e0e8416183b124ea225a1d0c9bd023d0b0e1d08151017619d41dd8213058603dcb1342c3911a21c42b5830f0e5e3d2c3d69201058615cc8848896874305441d046bb893a12147fa46b786861aec35b83432eaa24ca35dc1930686070435bc985032624da354c863111a50f442346998e520bbc0c489e31c5d19ee406887b0cf51a0e7708ed3090e3bc2340c343017519e632e80bb0cf2534233fc5b729d5198615883091419193e396965311191676757859d1d550ddeaee837689a31344aff46499b7e12746cd4643893a359231bcd67090a3592316d6ab0ebd189e8648ecb0f1e3c0a312d52b1d9a1e3c3c68efc8c3b41a4b7a859281d703ac05f46159f8a3f942448db28c273bc42508ed28b2317cc2c846119b4a120c6d845fba9d643622fcc5f31aed0f4615582ad00de0f422cacdfb092a38022c8cd651ada121c6b3425babbe35b208bcd6b022e375206ec6570a924ca412d863e819b0374066401b8c1e195c152845b0b22006c2ca45f7862e2b6a2f9c5f31dae122477245f3892a128476845f19ba212546eb45e98bd2129421a8d7a8bd335f40018f528b9302ac8c18a57020116c601d84610b2f1a8423d4561820604040328e468abb47440d1813c8aa7540c05d454d8a72183c87e45358682138c341453386821d02204c409037914b67648d7103ae39921e7c15d08a10abe85e8136847b358c76181d91cad08b61158a9f079e08b46068be70806047c1158a9f12aa08f45c092ed257a0fb401e80b920ae4334038818b2bca0abc40f441789be0d044c0422d84562a7c18b822d16320ecc210885d20c24e0460e422d882a08ac54f895508d2529c5c0422b84562fd44aa822d17ce0c2429687c3181a0ebc20b452d845601c4b31422d92aa08ac5fa822d0e5613ec6068313075e4e2c221852d0c3d08b61158bf512aa08b43e18071181a4e2c2218313075e23ec296cedb27a62e02116c955045a30346118c1d06261402115c22b0b323032115c955183a4e0447588cd062614b42918659140e0fbc115853928022f9a296cb81047b30744dc8c2284570acc11583b30479149e28b8bb88a470b8c1a087468a3b521426d88b88a27479c06b91e924861154299450f934e1efa1a6c0d3069913de27b8ee51dfa121476b44f789ee124424e8ed089ef3b8c2438ed489e343ec5e543118cae4d0a180c66b0b0e384418841fd8c620c020fbcb5b1365020e0fb865920920f6443981fd025e03242c38082890312049044471890211c2000c4810001127e2408faa8007127c00144a18942000a24ec49d0005138e28e800289c317c400144df8a6a000a24dc49b0005126624c8002894b129400144db8bd2000a24ac4950005124e249800289231244001448f891e000a246c48d0005122e2458002891312240014487890e000a242c4850005120e2418002895312a400144a7894e000a251c4a3000506ee1d781ba862318141884239878a08e2266c02f2a0509ae13586c0871713241c540e5a8ca0392261c6510b1505561f78154821b105408641bd861206f202bc0570c59125e08489f088d304242d644558b92286a227c6cf099900ce0198342803f007c1a1444b81662ef221dc6cf258110de184831318a910d624b8002883b245c4d79409126d106e32686551125036e06d80cc88134e6499643d18dba063a1e5d1d90a923d921d6c30906262f82089cd6d1de2044c70043a1a9a202ea10fc5390b0e027449691c702e21194935416d8336063c30185fd08b901e64d78937294e02ec84f88e9108a23b4404807925b6245a03cc65506761d6c1d8815b043e4bdc1a7816d01720b1412c89290776247403c42bb857643421c5c1290c161fda1c4d29b0c7d01d603a8002869b1c941a68dd886c7280c1b18f6e870346242ae43639ce61cdc7b8435586aa0d8a1bfc3b324ed0dee1d98ad486f30244042802080bf017cac688e103890dbe10481cb02510d26100834886af49ec27680b302690d063858002867f02cc09d41df9b1638ec0ef8f9c86171584270800285c7149c00142d99d663bcc39e8f0685af000c6e68ede859b1b548b042cb833e2502164c469000509f616e960d11a909ae0e7835684c70eac5d4425f994a33fa0e0d75512f9066e26f838b0005063e26d84c3000505ce36c800281d30b7405d40c3889e000a05dc173031e07040c780bb076e05ca05dc0e9033626540c780c304be242c1fc91c50175097e061818f07de05cc196826324b6103443c80e9238a54e430a881d04be09ac8d2827d0c4a007212fc25f031d09ae0c7817301860fbc074819b059a18941908f4684c721e4061818f0302257c2fa815702e61034074819b2602153447487710ffe56b493f41c1867e030a074c173031e) (q (ReplayFast.packedGroup 6 0x5d4305824f0aa6063c2fd85330d0e026c0c787b1063e0a4c39285d50f825c041d381668bab026c0c7831b0ae748048a4416782ce40422a9c0e302524bdc096809b02ea182c12786910a6735dc76f84ff89123bb2259cdc51ff612247ee441da5ee05d418d82110cb2107409886850d224aec1eb8a6488fb3d0470c903d1ff648cc741441da5ee038c094812d013605d4305824f031e17ec0c7835f8f624c241af89b10c290d7e0c7930902ce3c443c4841c82eb04b4094809b25ee038c103836f02960734007817509fe46a485e41758252026c096831b0e4a04c4288836f063e0c0c0b8908327e604340ba831f06be1cbc5c583cbaeaa313a1afc31f17725d5466d417588fa3ae45db412d8252026c97b8605040e0dbc392812d25b21a6c29c87cb02e244942598dc4825b04a418d809b0e4a34d497b8605040e0dbc09681b30cd60c7c0ba865721065c5415281790a9218fc1f889c7016a1dec37383cb223a0aa4350826482eb04a4392831b01364bdc302820703660dbc0ba835f0f9605c4892850d896636dc6cb849d1b7512ce2598fcb09523f52259c4a1000640621afc72502520c6c04d8f1125ee1814103836f025a06a433580e3021214e42c3835f138e173c0bd830b052612cc00087e30fc244a4410850d06760634958800709fd143629980811e363cc4014850c8a673dfc5a68f1c89671c946db878f1b1505ee94b84b3055105d61b7918f0b9a05c429c8b3509b21c3c02291aa82e31f2c287412d83664bdc302866b01361964496817502e2272c95d93250a7204b4392845f14a20f5c0bd863b0cee1f042e6850e87bb0f7431f450f89e6368c6db84851b2d13ce2778fcb09263ed2277c00309123faa258c49b094a3f2a20ecd8b09363dfa20cc5ab041d0fee35d8fd486973f6c6e1849b20210b86343868d04cf542488f81a308ee003c09b86ad0d560354108834a849f117c3e585e482cf059c7db848f1b31059e24d861082ab081c1b7830b02963482092c3b706d10416a6f82db01a9038e0718341020a4bdc03d924301b2104c00f866f060604a41fb83b300621064500885b0ee220d4083d3510f81038e97b8105020e0554256924301b2007c1fb8303025204941d9841910b620d447e8d0301c62f2a092d2f7020a041c0aa81250251055692180ef14721424307810d02ee4dda092c105003e0c0c68b929e820f4d2497b84ad248603bc06c812523ce041c2bc8105129a007c33782130cb2489c0aa812310e6472c75381570cf65cfc0c7856b053a2a9c8b881290e4a50ec0b383b309dd059e0b6872f07ee0c0c1d993d91a7a059c8ab416d9a0a11446814105a6924bdc0b684ad020a107418f865524860364083801f06060424392909f049e238c4758835105e23349dd8cdd19b64da43ac872f11ca0964364906505c21d041fd914d04ce1c1c6568dc305520edc394424f820a107497b866f063e427c47488eb113220bc00f93bb19ba336c3ac88e52b7a0fec0949081195905b697b924301de479c20981070cde084c03d8e95049e4b9c0cd816d132229740a986170cae18fc230846f8d4613b20b6c10725ee3a543378413049e4b9c0cd807b020a490c07791e7042605b435286a30e1213b492b846e88fb427c47588cd0a6505b608392f71d2a066c23e924301de479c2098579063e19bc1098725025205b422e82df05b6195c2ba83b724920fc41c4447d808a13ca127ce95063e041c082841d0606063c383836b09c60b8c66d4105a5ee0c7c0c1824f0209107618f801f06062ee43978501176d0f5628787bc87430d04785430f8c2635a2183c15d02be2dd2182cfff1fc611f473b42dd9ada190c6b542c79dbe3bec2418eec857f0c7c94a42b78bd23d547b0849b1afd09bebb2920f08d9083e341820f1dae120c772420f89321234768402d888e0512009c36d0332073c2dc9527056e083c009819d04de00b4a8c8874841f16e415b819d2eaa083a15bc5b92a0602ec0cc8df5056e0432016c19d05620c14b94891110ba193c016426f933609bc182965284df004c4cd9729056200b442e420f860a21d20a2c725011e3dd2016c20b100641841ea9097290e421c97e802d028a058c3aa820e833306642a941bd8682136c3cf419984de06f40ce894d0332227447c943d117509be11487c5076e3b3a0dec229033a06f41a18307068602ec33e842110ba200c84b812902b609f20dec1bd033a37d4137890f00261072137c65512da23e443388bb1cf625020dec19d01d237d41a1896d11f2219c4a0890f2d16239c407419d857e225c1378985033a22cc07481bd10e237d44a68943126e0b1ca8b88b6858f0afc44b826f130a03a40de82b710e106f615f889704de26141db8343126e4bdc0ce88b3060a1f147a78229058e20d40de42c7857e225c41588e326d24c043d282590cbe224a15fc2bf033a22cc1a184b0857f02ec0ce88b3075e0c4c15f924301b2223421088610fde530444d42bf81760674459893711862232137c19d11660ea40ce88b306260fd4a8090ba833b06744c282dd01760b1c438894d126e09bc44b9387116e064c18788e3057d0c3e1fe905b0baa08d215fd381113509be0ce8985064a0b7405d82c710e2253449b840325ee0e9415f88b704de238c9c542bf833a261416e80bb25ee0b1c438894d126e0e94192833b07fa) (ReplayFast.packedGroup 6 0x57dc02c868f0e4a4bdc32b86590c82000418f8ef305121ea447688090356145c4bc8bb685134bdc32b86590c8200040718303051208ac3d488ed1012526c5be851716fd0a263208fe682f74b042be86a108de003c88e4059a5ee19ac02c86950a721c940bd4267800200c41a0907c847f3bfc6b784a90006124c7838ed91df23b9a0d9c64d2a0905ee000816502f506c62fa8ce282f700c41a08f9d053a40620b8cd65093235b202cd2f70c0605940b8829d03620a4c144829f068201648fb817b1ac6126c75e41b1a5ee1a447674171a5ee180c2fe81b103660d0400081710f963bc42a8848f0b823b920f7c49b1dad06ce97b8691074106c697b860306820594762829b25ee180c1a08d6c82f73b0414e8ef082cb0004071831f07660ec418d816517da30c49ce8c8682cb0c6c00083b30266038c18f816502eb303c5108c5482cb0c6c0b2800107560c7c1d98c3f01c614ac5fd4165881a05920b8ced70936184a0b2c32d06360e7c3bf91a1072a49fc143828902c9059e32c8a0682cb4bdc1cf830302ca232c83087a50f121e4c4198f111b7a180c2e0919b0be5059639587410f1a0cf4788415587660002099c1330002038c18f92f702aa05945bc83cf0cda08acb8a80e3063e0c0c1a0836b09c6302a0b2c1550266000418183b312d6038c5be885506362dca0aac001060605940008155063e0c6c84f88e320b65a2c1e54155863e04cc0aa831b1715055618f8133000206542048bb88267055418180010266059497b86590bd6038c18f938b0fd60484a0288e311d60d043b88775106a20bc29c91a70c1232c4336840d0636027c3e08c530a0e1cac8db90e7270505561818001026605940ca8155063e0c6c6188409190d05961d984488267055409980e302ca059c18d8bde82cf4bdc33680010766038c18183f722aa42ec430864d119a08acb8a853517e5059697b866d000217ac07192f70fd650141a09715045504ce18f80e302aa2fb497b80010bd619b4099822b0fd65c541a0415581c64bdc8e28155045a16840ab845082ab4bdc46280b90b42055c8e280011022114418f8cdd270223ac44084c319c504ce00080e3063e50145f6410d82e63e6c10f40559a5e348c00182dc8003000497b812901360efc08682b300aa183c30596e1026605540c782890c1e19b4b6a840d0a624afa0aad2f70d2204cc1df860b0c1e5b8404d853282674bdc307809b015a0efc037817508f246d41cc40558002043497b8129013602b41df907126ee49b48418177026614e43928d0d285204a41df858d02f60e4402a4133a5ee026c056926d26ee4ae41df90830f9605cc9848170821b4bdc0948001013602b41df866d021a4b843d7813320e20dbc34d92470e4a14e40b84133a5ee04a43078001021a46fc33687af25c2026c056831b0956486c900845d0965043697b80010252026c056831f0e4a0434099860f0c161a443948adb05c240446e1838b094e40c2099d2f70252000404d80ad021a1c94206866d077e0c6c838823f06de04cc05a856b043e581421d84f31b1636dc3ca8dc28267026c97b836f0e4a34d418f85392e2a43f43948adb1e5e05540c690111b8637bc1448293008a3cfc7948fdb00a234c2086d2f70cda04a4086854d25ee0004094810d0f8e1964108840d0cda0efc04d813305124afc19a86a302ce06c40ff839302ca0f642aa92bb0c7e032427641b183de06c4439416782664bdc0948001021a1f1c39283bf013641c41b788bd02e104ce97b8129000204343e389cd013604cc838911f02e504ce97b8129000204343e389cd0cb219b404d869104ce063a098d009093636ea096c499094236b204ec651018615142b84001800204a497b860f025a0a74392808386823c1a000c12d25ee04a40008083013a14e4098887327e61f2c392829d0a1902d6914930d0f81027600091a925ed0006096872500020a747834001825a4bdc0b380b50a7204a49e68641036604cc392866b2e2a027408487072be20c2c0cd929708ea520c00041b391c61ea2000c2af0e6e35446e08f271e7a000436180290dca06ca157d00f1a9636b4aa18e8d1e6e1b8400086c3036701443f187e12252208412e90b90bba09b20d1c527176d04ce97b8539279a5e6c31985870cd60c7c3da85150f5a06a42e7847306364a3439a83c506721c649a240b5a5ee059c335812d073e04a4071831f060602d48e6872501360a741e2821f06161ca43e59299040204dc0c8920f01b24a9c3e083f3026601c445f8ada8267404481884a3204502d697b8167025a04a418f81330e4a0a741e283f11a6a143410f81a3016a06cc88e86a10e8a188422e40b58cd608042e992c10f964b642be877b016a11ba0d1c5490b8e1f2c1004167825a04a40b381a302660a74157847723da0dcc28642af8266093e392821f868236ec80c84931fe9068e04d829d033605d688f81a3055d059e97b8539025a04a4071892102ea0af40b34175825204b497b8539013a0a740cd86a121ee484c1574167a3564bda096d2f70252038c04d812d02ce14e43079043040e093c0a5934f09b2066c0e686cf0b1a003c032821f14d5059e09681290136059c0ba824e85c31ca4392831f15b60d2a127c0e3040e0dbc03686b082eb05d425592f682eb4bdc04d860b0d220b820b3c41d01c604a497b812d0136))))) (q (q (q (ReplayFast.packedGroup 6 0xa0400c841121b215cc3dc428180324afa137d45d0f86567c13783591cd109f61fc96228183253ca2e40bd818202f45e5422587fa52ea0ccc0c712650546097822481ef03dc21a849d1ec503de7a984a31ead03a60cc83bb02a203dc05d802f0586549c094827d0cea56e48f383b1017603a41bb827c81ef0664017867501ee56e20ccc19900261a7c1574201814216220ccc34301761334a9381992a4e0d0c074802f03120bbca1682810d79059e1648fe8826f059c7e981371b7101a6000813f019604f410089cb00d23432140c81d050228b2061c0c32b910b763ac822c85a3252c4b389410eea0ee2137c7c325f1020603f8691010101be037826e84ff09fc05d42b787ba0e22159c29501750abe26680ba8527196433783d283b7372c6f281db1bbd06ae0d584d3047f1bcc0fdc0190e2106ae435809f1db23c1c2438ee6830f000409f4107805251a2040c081020e3fd42419008820f12642438fe281033f547da848d1f8101fe03f86bb07f612447da407f9f9640642438fea80af3b642428ee68033041c11f86cf0e1e0064886828f03f500d60c38ed280330abc3688107047e3a3400c86cf0d961b3438786a11f263f048088f37006a4a0c40c882100fe11ec8e78dad1c2a020402b87ad1e2101fe00c8107047e1b2c7c986cd20221b4474686cf1f8200d4941881910423cdc38781ab1fc60a7c02d92ad00fe477c149405780ae36bc7ca8081000640548da900080ff3d147a98f2d1eb6121402d837123d63d8403f8e7106da3d9c2e194ea855f041c11f86cb20250a4e1679201201d08fe387853d0d961b4411f829f025e5dea11fc23f0e1e0a4c36782af0bb61a444e4910d09fe35da157c70f052644343678288853700a440d928285271a8400c870f1ab2000429e4289851235ac4e484891dc50a2631b800309263b420b3c1670926000c7dd41679b4e12146cd413789123fca00cc0190d9e1b2c76c40198e1e006409b853c80330a8408386cf0d961c3c0d581070d9e1b2c7e0828908ce059c2ed86d1020e3a3436586cd0e1e1a841499011060a00647204293820e0a843658dac8513041c15086cf0d961c3c6d68fc100063ffa133c2671f7a36442498fae84cf099c00184891fbd099e6ce84851b51059e0b3810705421b3c38781fb8d9606ae0d58fc082cf041c38781fb02ce041c69541678e1e1a8c350816683f707ec2c1861b0d1a3bea00cc56703a2006211fc70f0a7508ae2fb916e82cf5c2488e97390b7505963508894826f041c0b2870f05421b2c0d581650e1e0a7415086a1026d05960b2870f053a0a8436586a30d42059c93c8d350a764474892800f09da05ac1158691047d08ae3358d352e6a4efa0b5c66b236a17147459723260d059e15086cf0d961c3c0b5853a82cb059415081070d9e1b2c38781672e1206ac0b5c16b0d2212ca0d5cfe3091236b20c3cd6909123b820bac69100f905ae2778da3090a36da0b3c1070d961c3c3e2939a82cb041c3878033078e0eec09481c702ca1864a4289ed0a7639d20b2c3bb05a105563ad892680fb244c03e9200826f473c09e41339aca123c76841279db2120c77341078266000438782e30d9604dc08388f50f8a049a083c1370266000438785110d9e1b2c0aa8129013604f408392a713b6181425882b70e7637020aac00109c60b8c66d831307663d647a4849b0542360209bc1330e1e138c17186d10d9e1b2c3668033026e26345158511052a00040aa816702ca026c302818682cf5c0496d4165825206244ad8e4d068e2bd20aac00105420f041dd83c7027e04f40c48129015615dc8ea80d4826f1c3c27182e3131a04cc288870f0f864b740c241338e1e048e27182e309be2b9a083c1070906123c6cb41079f6a126c6d140e3841e1a4427b4059852a038c02c8cde81c71c94000810680b3194402c80e302661c9414a866d27161d6c4758123110210dc20881370252114c9f980b90b16339209bc1372e2a0d0401887ea826f0ec40e7875b0e5233a47d3815f2c8254dc1e48e4d06461dc4138839c824719b4000938111d623343ad85231ee65c54394405982460162099c2950002038c6458c9b17ee0c4c9c0865107f223ac85d88cd073e209c2f1852281c71c9414a800101c6337c083c3131d65038e46280c90172471450a8659223205ac0b393d50cda000407190fd0c2e4e0404388eb027a20bc44080f52706162c63640e3918a02e48e285110a72291c27a80c31a1d016692180d9129a060c14a801f00b2339421b872f0a02337a02cc827003e0fdc186915510b620d417f88fd1941000600092f70cda5c5418180e302aa04cc02c81070682108443088cd10ba418484f874709c62f52083c0e302aa00048e280e300b204cc181842110ba418408393811935041e18188c901c704cc02c831f19ca038c607939d06363152000c13300b20c7c1158ce92602238c41a8165000254dc3b8875925ee073c0d586170a7219340718c0f02ea0c0c336831b013e31541ff80c501724aec09b83d701b2041a115c0e30266016413381550456307c32580e302660164181907f06362782133c3f900b204cc181826721aa3422133c3f9060653ea0d5c16504ce4bdc29c92f7235205d60b2831b00b204cc071831f02ea0164099800101c60c0c21082f310b628a482d8c711a1e44ec1154059a5ee) (ReplayFast.packedGroup 6 0x23c02186f900321c4419380bb00520004025840720aa0a341748077221610c40fc813924e20a9439281e5133e0344338840f27fd04e619380bb02aa1bbc09c415583f20792047c0430df200643888029064e02ec20382e9051a000482a828f03fe081c0ab84cf0c1a04fc4f180b9033a106c10b407780220014035820080970c9c05d92dd0053010c14781cf03f20c9c00c828d0506012c123827302aa023c3e2802921e635e47368f1f1e4607340a0814b1c6a009c03b87e30fe6274c19d836902c6155c3b2922b1e5500a60258155011e091c20880190052078c741408f83f20c4c48782cb12cd00a6021828f005237141238411009600640f140298086012c1238411051a006401481e31f5100a60fc8043048e09cc02581cd029605040aa84110032023c0148e4f03c7482c10d8720811f010c025824721e6010c0478ffa80530d140148249039e07e4193805300ee351c3f187f302c60c4c48789410e5a13a42b64155848e1f1419380bb00023dd4021808fa41648ac381404b80860a0c1468019051e073c37c83270176000433880790e221f14878910b011e181c5268d831e9e012c0358e872652548414d8f78828b07e44db80fba17e067203cc7c50015010e02181f9064e02ec06d80790032027c38881930d561bcc1b9827f201a284c3e24079808601e419380bb00320a8404f825e80f3010c06d81f9064e02ec03c87c5081a0064150809f2292064c50980fa80f301e402183270176000400c82a1013e1c440c9833081b70c9c04d80ba80f3064403c8327017600040a2407983f20c9c05d80010cba1004223962d21de036c03c84090d5103ee1ca83330a6d0316162955080871c1c02180fb04fa0a2c15483c1077607e406286410c461944871893311aa25f405c83ff070903161e3812907820e7c0aa85f5018a257446a88592d05031619380bb0e4a0f041dd839f0002078c3d188e311d22114062904d118225447b98d5326fe4ba2062d683017203120f1c75b03c61104423415587c205544f186732d060c24158891a855309f402180fb033a0a2c3838309064e02ec00086610d5e0daa145c3c101b509f607d82468017104400540fb84fa3c4c19380bb0002513400c804304fa1c1c0fc84110f8a19741e3842b051603ec154833705f20bdc1f48b5b2b821cac3d9874f089604a431f85770c8200f43d4813f11d6144427e42a98032010c13e832701761f141e3828b0e22000407d950f07ca0aa42a786710eee1d442128729252617fc7f7813d224e173a154c04304fa0c9c05d87c5078e19740fc82a393da071c731428b864e02ec32e81f90e1a1ccc13fc61913da14740e38e7884fb1b2c1b983270176000491580fa848f023c19382470175010e19380bb0002010c15142298f8a08a4767426f864e166405d40438da20c9c05d8001246a101c21883eb04ca010c17e92c906dd0876000813c843723743dd41e383f20b743ad81e2842f086c84342158002024416141f9864e1a0201bc007000a00dc40b41e3a38a245a0dacd5f2e9208f20d6c3b1075625fa021c2a30556010c9ef415b8bd602fa089c073047a075c0f1407b9296337403d8ad908d22eec1728ce280f7338c4a5800100f614e430785ed19ba489c05c8367177503a6303883c808f011c30380a10c55039610b8215004102b695b8439050e0b02023c0ad227e011c07487c510161502056d13f008e06d433586050d1e0ae405683bf228651b49948e670072350c31d821d01ca4a6427b83bf0032097a001c4a900063f5a063c6491b71011e89f81ad0c0a03a4023809b02b606b4302860101d2011c0fc87c51b0a031c4f18ef681d30ef43e24047835a18143e281ad0c0a09bc30081b501d25d941548399008e16fc0c740e981d24434138818f0dba0ab400080bb02060d04089426f847e468212fc1930bde1c42113c4a5091610d46c741ad9a7206d4886877f2445064e00c90d882b74dac6a18728818f137c05d40c1801a086405d80d30e4a031c3e18df0801b003454d80c11576056c56a82b3150e02ec9e5812907d609fc564925503262ba432b826e82b7056c543800d113a2a6a0adc0c1157602ec9ea812907660fbc32c8211001a2a6c1fc866d035a2b24196840d2a2e5a9c21f8ae90a920ada060c0c115aa003454d80bb02b62a1c2d68129044e2ba40d68ac92a2e06ec416843e849b14548d0422781822b541d7800d15360fe4b53415b801a2a6c060827d15a903060608129056650f454340c1817603041458ae8818302ec0608295150d030605d80c115924c0447488991446089c21f40c181760c941d2829526ae2a1a006c15b159250b421f800d1576093409480bb04be2b540178a8707621d6c2f580c082b7003455d824d02520e8c192825f15aa00bc543815b2c01003605d825f001a2b5212fc0bb04be2b24989812905922aec0c182e1150d097e12f824d0251097e17080bb150e097c54d818305922aea12fca87035b06b405f80eb2a2e04a20d6c3f5082a0db405d85ad04be5a9c0948ae9032606b40dd875320a22aea170c41506f625b2126c0bb082650740758a8726262b2405f82e115aa1f0c9e5949f1576093457442e18176104ca0e80eb150e4c4c56483f519110b26852841501760fd4564931302520dec18980bb08864e2c30f893f150d0b0e020813e855f)) (q (ReplayFast.packedGroup 6 0x14bc28b8ad686eb07e41ba439383f207ec0c9925e87230fd447b438b8a920d2a1c4c1fb03263e2a1bac1b506e90e160e082e487030c0c055813c868f026c000806322560ab415383bf068e087a1bdc0db0f810d1e04d80011f360dccb6092c701ce513400480051a4a442c4a68347039a07e42bd43779daa3b8c2418eee86e30dc424584351ea10dc67ad84851ea5037624e80dc86d71c0431640f781ee3da21b3cf5d1ec2120c7aa431186223ef47d8848d1f910c461888fdf090e3ff2188c48309323fa2144c6b50a9207ac188400b8512002a0b5c16b00150d86745800a85270a4c005417582ea002a03ec07d00150206040800a86b327ec005405980b2002a1abc8c50015038e071800a8037006c00543118622002a1a5d24500150d1e30e800a868b567c00543438ac2002a19ec5ad00150ce61c5800a80bf017c00543018602002a19bc593001507f60fe800a866b18e4005411d823a002a199c92d00150cc6310800a8487090c005431d863a002a196c5e300150c9e255800a84af095c00543258702002a191c58700150c7e8d5800a863714fc0054309ae2a002a182c4ad00150c0e2f6800a85ff4c940054237846e002a0c1c183001508e611c800a85f3125c00542f38b42002a177c6ed00150ba6398800a830b061400542e5a316002a171c52900150b86234800a85bb273400542d19392002a165c91300150b264b8800a8587472c00542c1a656002a15fd45d00150ae69d9800a8567263c00542b1aea6002a155ca2b00150aa6834800a85474bb4005429b9c8e002a14ad49f00150a2e8df800a85074f54005427fa79a002a13ed3cb001509ce906800a84e34aec005426fa5b2002a12cd1a70015091e439800a846b489c0054233a39a002a114d1e30015088e8c4800a8437461400542178ed2002a100c4fb001507e6335800a83ef1a1c00541e78d0a002a0f2c5fd0015078e305800a83bf182400541c18c0a002a0dec603001506d632b800a835b183c005419d8cde002a0ccc7c3001505f629c800a82e71a6c00541698d2e002a0b1c69500150566349800a82ab1a4400541518d1e002a0a2c68d001504e6345800a82271a2400541118cb2002a083c1071dc212147694107891610d476840fb9dc2128c77240f18916124477840e78e2a0d5a06ec0010b623d6206dc66d001503360ac800a818b002c33680c4819334448b68106818b104414040bb96a22c5c8538b38811f45bc2294079ac0a279203bcec31cae167c75f406389ba05ca026c1130369012e005866b0bfa0372023c9070015010e14a800a805b1bf4009d11d0002018c073400b801606740fc95510332002c0168327017648d432e80130d6e067484f81c111c623b41fe905b101208d4a2386691319002e19380bb005a004c0e781f9246a197439282a3064e02ec91a802d08060004a2680470192002c531865b048203d40f3400b864e02ec39280011d660c9c05d9235005a011c2cd8001080611140059237262e04441e089e280171c940058f07246a0c9c05d802d25ea088c065872507da1ce4021853b256a05447168013064e3c348988e031ade1eb425b804d004e3c4477394690dc621bc23840478ce248d419380bb005a4bd439280010806111432e800b2e5a5a0c871863100ee37a46ee873d0e72378c6f6853b0f5a011c0254077873e0c9c392800b0176000403b8f6f00f20b14792407980160d6c1b089e3206101de1a086410c62055c3388327005a100c05d865d008e012c3b88013064e02eca9b895125b64d9c460404b8c5e004c0e781f9064e02ec00082330bb212dc25f813e808f004c0e781f9064e02ec00091d517d2052c0fb80870269010e00583270176000416c402d848e00b4184826f019900b6193817d017500a67ba903d0e7240ca009c72529b60c9c00980bb0a4204a2009c129064e02ec0008013104a18d40ce801300520c9c05d865d03820674009800b064e02ec0008325074a19543ad87ab04b2026c1e382ac8053067400983270176002c00080cd01360f1c156825912c5004e00980290b7207e44db89d301f500a6123802900f2002c19380bb0002026c1e294ac805300a40ce909f028a0b444748967128259543eb8775037900a60ce8029075216ca014c19d03f224a444e89668017010c146828303f200b4014800b038e27b40258047025206b47358327017600047378407088a03140ce400b80861be40fd8047009600b4147828d005207e419380bb0002101c22286990bfe15244568273001644140948725035a077a005c019008e101c01680430df207ec014804b051a0c9c05d8001088a1a642ff8549115a002c3389261265214543bb8993235e47dc87f97210e4a1c72025c26f008f010c1468029045100b619380bb0002011c93a8047008609c419380bb00021f140164047808609c41238327017627e40148129033a50f431a402980861be401481fb04e200a419380bb0002091c15f80430506036c0258e87064e011c05d82bf077a000402581cf21e61c947a48d811ebe014c14d8f730e520ef419380bb00021c8c15f816924e205e430687250b123dac7a4918d0f1e3c42025c309019900a619380bb0052010c14786f900020a0c203905500320a34174871100ee442c0258135027e03c4267872506de0a944f187291e523dcc1628dee8097) (q (ReplayFast.packedGroup 6 0x2e005800306e20c42008cefd091a3bba007c5492ded002e0058003001e1bdc083400f83f6002e005800300220c2a005c00301d2003c000800b1ec2384c7fe92a70051002e00587250649003e0078001000600b407486fd00260dcc4c4400f800600b4007847b01d100b60fd802d0026000c00086f70de6099c39d8fed09063f32016c00f0026000c01680470d561bd48028fff05423e3c3c4915d2005011e0fd802d8006004c00780e908f6000c0008f611ffa1bf4014c7392001003e06c800e802703640018001027a004604d8010801f000c10e400b8006000407b84991ea9000e007800302fa0004005802908ce1304009814710d609a41b981e500222622014c02902fa002c38284c7010500a60be802901c6002c392800300020a64bbd4029801604ac0be8001005a011c01480f503f61be41f0817d001e0004014800b05420154042809103f61aac0f381e3289a09bc09581b500ae07142c0805e80af07ec37c86a104be11f2023c17d06e607ec0be82d6805b01f4005c00102fa002c0018135008e015c01681fb06e6055425940578e4a143a016c003000204d4023800b005a018a023c00f000605f40008013028e43843558aeb018d00b6005810d001d002e016817d0002002c35086cf0daa004c10f81550051002e0168003000204d4007817d258211840038005289a0184063804723da015c00581fa80c32bac78a94030d5601840aa81fb00510186b81907b043d015e0be824e808f06d40f3916a805b05f411f802d0006000409a817d00ae0bd4153912b289e011a02bc02d0006000409a817d24024374023912b08c21bfc002812f0125011e0be804700fd003e007837302fa07ec030400f80c20374789815502fa003c22e80571dfd03d67fd8fdd090a409206ec0030002130493c813480c31c940308f0681030554819407f9b763f542448ff480fb1c940d5406182fa003c22e8725008f05f402381ab0a1a055401685f8808f05f4000804702aa0204286898907120372023d03d0e723dd2007c00301b6003c35080610f7e0f5c000817d00fa00643928d4501ea01fc13881390f5e011c06b82010d4653ac33f81c10c7e04a457581352b0a3acc00083ad06260b4c08c40f58d461a840be8001239e11ec986911d2e7205aa03fc07f0fee3a8c10f406182fa00040aa8725002607ec4c48347002300c4094400f801e0554008400f801e04e4008c02d02e9003e000817d240204dc07a800f1ca601f4008841101b61a94001827b02ea04d403083e507b60f9c15b85b70aa909ee886922905ee0f9c2e5413782fa08fc414817502aa04dc16b4175826e05f411f84f6826f036c0be845f000e0014729944d105205d431f8139026d05d60be845f00121a942aa81370b6e05d209bc17d1d461fdcb60821e805b000c0be802c825f067415382ad04f6442a009c00302fa004a086c003000205f40f2814702aa17e2063c1f9036a44b2005c003000204d437a86f702fa533c16580c501260554887800a80ab0004095846a800705f402a81e7021a04bc0fc80032e12044c09b400380aa044c0f3800280ab015409c8151021a04bc0be80c702ee04da063c13902a2000e086812f02fa031c001901f09423f4a02ac17d00aa41b435582af02aa07ec086812f02fa0b0678582c11aed0abe83686ab025e04340be82af03f6018a157d06d0d561a8c000812f01ce02bc086817d1e2a11dc036941121b2143202ac0550e4a05f41ee8155055d0f760be81fb0dee0434097850e80ab015431e810d025e05f41ee81550b2216ec19343e185a6007a1eec725021a04bc0be850c80ab18fc1ee83e3021a04bc0be828100a90f7631f81551a750b062508ede821b05f48fe929900821a8c0da906d021a079c2ba863f042242f4a2f410da51205f41608041025e04321e9c0db0af90b068fe86a320da1a8494c911d23da07e4137854928ea0d820c2c17303c6077c1608184878b3c1c779848d1dcd017e0f9863f0b7a054c02f89910a6d0dde20581b70add0cfe000927b067e500a1b8c1b504b1005631d922b00290d9e10a8f9a86231fdc22e8ea308be1a84a40819a814707e40da80a281d303a4188426786e20d9a113c267044e099c1e28d930906367a083c10706ed0f3e37a82be878b099c247849b1f610ee60e084d305c90c8e29e81728513070404d8289072614f4191428983823a8c134846709ed09a613480a1012a0704230845f0b2e0a221c4c49d0e723f62134c26901420e2496981c10772028423d862512b20f14a1543cb814214f21dcc0a1038207e42a4834b03d628da1d3c19908710e2613480a1038213da134c2a1003202840e0871103261bdc1348fb91ef61e3c7d842698142006438886f703261bcc0e0838903d60a3c1508299053e09a4a95878f1d7d09a67ae8f331f0a3c8471f8fed1fe249cc83b8268874b07e431894110f5a0562192c73d203103a619284a301d10c96192848b086a3eca192c3251f7d0e8e6f38de10f2e37aa1cec3af14910c962428fe081d30c44248849d1f5d022e0e0872501160c941e280e90b9a54ac77f878f1d8d0c9604581778dee07ea045c1770466070404590c70fed022e00c81f903820c8c2e781731b8e1c940688393011613620bbc1c103f205dc19185d103d60c9426c8392864b1b3c1924399873200342928cda8733) (ReplayFast.packedGroup 6 0x468e88010816f0f64ad0406d80da026c1e5406d829a02dc000806d085e0c8a05bc06d018201e410392b9000214f40cd406d833203040368063016e04e41e193bd252e433cb8040b7866a000405b9527053624e42028295034a02c4089962f2bb9044e060806d00c601e400080eb08ca063435282092c124a4205bc1fd018201b40318079000203ac08983bd256e082410380d307b601140d3841f016e0c640814113818201b40318079057e53ac1a282bd044501b603c800101d6044c0b984af029601b40a482bf078601e487c80db06365a3a0a9c6b32c9101b62118429077a0f0c19a8079018207b4036847f21ee1ab4b0483e9016224e40e68153069650ac13b40b1800202c417383428297044c03c90f301820824103814b00da11fc87b815b039a0a541b5415b88020e541ec92b6822701e4217820700da43dc35586ad08fe08240a5842d084e43cc060815b0616044c0a88169039a084c49c8aeb0c7e155409c82a5255653320b4c0c108da1d143af415b885e081c000808f08fe03042578f9081830afc060814d8332596a060c14d2a4e0b94001819306321c9403c80eb01a6040c05f80db0332080413e831b0eda0cac8b780c12045053603c8319046d01e60a68079079e07ea03cc14d0382056c0da81390466152425c84c500f2175c3a482aa82b707040ad800305c9056e1e387250382056c317834482b707040a683b9040e06a410481f902b6034c01e8df305064ac20adc14d03820e1425c85d72a4205341dc94a30332080413e843928c60cac8b7903e829b05340ad826908ce07040fc81b50272152461386b503d634fa0adc14d01420a240a6c3c7029905663ad86a6829b0704103814d00c6173415f414d8382081c104814b029a053e0da8344829b01140cc80432e61052605083488273595409c414781b605a209cc1e3001614f409bc1b503c6096209ac001065a002a099c3b30762321a02cc059017d017602e85c880ef00c403b80db061101de11e8031026612ec03b86b5017d04ce119815a81db002c29e4039848600e452f80ed2461028e0f280a2825f185c005410fad7e077c2b2406b821e06f400f94e100021a8413094ad054e0edc03581c7129a442a087c0030c2e170494c818e81f70d4c0c440f1825e54aa008c0fb01e2004207dc0fb1dc5024e1098512806b024c01a40cd835a0704023970901e9029e00081870276091c138809101de0f5c159408f819a043c04780cd0a2e048c28881330a5e2a7454480a70732036c0cc95b715de06d40ef81588267023c06685170a5e2a7405380430731029e9c0814911dd023e06681230a22029c11a81df03061c94297808e814f029c1cc80cd0a2e14bc3ee8a88814f029c094819d019a145c0918511005e085c29782f0814f029c066410f814e04a2066c123019a0e6400685250a22010c0cc8bcb026a05ca066c00d0a4a048c2888415062e043c08882e1025204cc60d83f92da2216c82d9491017e06f408c81f9082a0b8409483172da2216c424905b07f2044410894fb0766340c2a48241026e036406f8c63082204e406691a10ee232fc8f28e1b056e0fbc64b4139874a434c0c8923f0376325a09bc231044a06441268cbe821f00342928317179604cc60d83f92da221744019487021e15a405f82c929f6340a099c00d0a4a14440918133179604d409b81290436549c0da8cbf0722340a09bc00d062e255ca4a413583be06f40d68d030ac605b2099c2f9046a04a40ef8d0302630ecc0d940a78a2e14bc9c088ed10121444053833301d503d618780f502e104be2af8e54825b0c1c116412b82ba2dd208ec40b06ee3a7a060c5e101822a2a08cc1f9037a0562086c3411de23b942478d6c820f2c0c92140f7ae76063a07ac30f094e07ba074c1b50422480c31f80411be5038e06d83d48027004c071848f1b7d038e246801281bb07942ae40938266120c24d8d668053000c0144083800600041e8408180060854231407f80020e9a03ec00300020efc9e340618002000c09e93df04ca140c17140579c4e0774760401f803e015a003c003021212f4003405780023aca00fcf13003e06b40ef8a310312027c001818711e205340a78221022234d40fb819900ae0f2420682b680af06b40ef801f0312027c0018187000204f469a81f7146223c40a781110c7e2be402f81bd007a0954779873b0a59007e02f809f0006061c00f8057013e34d40d68003000204f416f857701560f24b3f806500420e1c0a98f13028a07dc31f8af90f81015e04f800300020a8c09e80338156035200fc0cb013e06f40d6801f0066018200fc1df0e52027c0de81ad00ae393456d830d003e01864df857680bf06b40944057862609aa003cee700a6009c003805728d2001c094805f037a055c00087e11042061c09e8eb30aee0b7c779828d0e763a8478692ad15f247ac167836d1c3a067411d925d0222041202fc1572261015e0008007035a0c0c26c86cf00820c7a003c00700ae35bc2478ef2800f001c77340579ade001c02b8ee709263bfa02bc1551e25001e003844d02ee143402b81551b8a1284040405782ee001c0968130800f34d40038ed880ab000c29e4007a3da07e402a811d000e001488e8f150d4211742bd833080ab05ec3e5404783c607044d0402d89963a8a014c1f70309004e7fb84a71b4d)))) (q (q (ReplayFast.packedGroup 6 0x54005802700120c140008003028a044c09e808b042a06f4b559213031e548414540278002000c0048015028a044c09f91e7001606f40168027020900568f3800b013e490c0018001027e267c392802d0d390026001821b0016002400a801e801300f40048017004e0004001802903e100f6001800b05860c140168001007a15e48f39243020e0724077899115d60e343bc80870d461d94ae3813e807b000c00582c304362534182819d042600b42bc91e7138a45c42b581c8802b000c00582c3060a0cfc10980151389009e0ce800b000600040888235014e032c04f813d01e6264450389c101ce007a007c00f2eb5008e0118029000635a2011c081001600b4001800100e600f402b81df027e008c013818f021e01aa013c00b037a0a3414b800300e6000409f813d1d361bc4125806501720364029800b005a0424aa19469004e1f8c3f0836d1042452c0e492ad08e2127c0a086650f9213a415a80a91122142c39582d48047008c0018e5c80af008c0018e5d007a000c039819b0102002c000805700c206d48a0813e80c3002c016800304360b0c0e34057800604541b6838d00ae0a5caa14057800604240138f3511be3ce2013c05300160424013403d805a04a401180031cba01cc0018001027a04fc4cf80568047000c011809103ae3b02013c7e523d5008e0398003007a008caa1802700c20a5c0cd406180e6002c0de800b0006389c1ad8060807b00f4048c02d025100f600181d91dde01cc0018001007a04fa042d14b10421bc4086403d83a202040018e270172002c0ef81bd00a60424a3487e3225243ac0168003007a021400f818903165afc1c18059028234a47698e8d0b4e169436480c90492120432587c909ce4a1a042c00b00060cec1ae835b1d1a47c412e86c90d8e402c2648fc28103000c7704029813e002e040811300160514042809101ba00a400180010aba22542da87d30c7e03d41bc80b3015d03d600180010016020408980dd112a1aac2ae814500520812040c081000603d406e8001000649f409e40dd81ba07ec1b980810006049c779411d8e763c3206ec0810006083a057c0af02750206040800306cd0206040811d00060f12014c00b005a07e4014812e8103002c001800101ba000c0008165010104760018215221d044e04f80fc821b09b40cb847081fb03f438383a081fb01e478540f78c8e39a2078c06d0251035e06d87ae81ab036c31f40399a92004c01c815503ca07e4209828116d20b740c7403b8076570a066c00b01b6044429e81628183036c07440ad815a13da05bc749045102b6107815505ad026e17a9280812b057c0b08afa8117067408e408981b65b0a041c66701c258c474c88130c524d8203fc4d9044d01f600194a72eaa0032034d4cf2486035c22a80b302a22712023c59d2a5500460f58010805b004c001809b005a0c2c023929700160004181819b2d7e04d425a807d06c5011e0018136805b004c00183710026002c0008303005a489401e8003013601a41c080d4805b004c04d80010006002c1c0813d026a0c0c036899f022a00b40d7827f0e4a0ccc0458a510c82085417e8729008e2b6c6e18f2920463f6c79f8e4d00a21b2452a40478e52004c09a839f0016000418180b9008e01c427c8158808f00041898f72805b000c009800b00020c0c04d813d2de24502009c013035a078c0e0807f005a011c11f81932dbe533c9a7403585d6543407e402d802606b401a8155005a07d40f18083032605dc1af4083802606b401a8155005a03da03fc03502aa07dc01681ad081a0a0407a806d03c6004c0fa81ad038200d40fb840d050200b404186dd0b5e0c841564035806a00b40d6807f035a01e201ac013035a5cea009c047035a07ec37c81770032064c11f802d03c600d403c80c523ce05540818013015a0a740ff40358006020401a4047805a06b40448155012a0b040d68046812b02240aa802d035a01fe03f8d76811306b401681e3038204344d080f4805b07cc016407f9e1612547764013835a07040098155006a03348f0810c802706b42ed8d7700264a2c168853309425c247854013835a00d477d80cd23c2004a008c0a10022119c13491d08023026c29e802d060201fc0c9801080ff026c0168301057602fa016c09b23ce00b40e081e3035a05540fb814523a201fc10781fb012a022435687d3016e44848b39590816f06b404d81c123a200b40aa807f041e0a3c0c9829f047e02b617d81c1017e06b407885a913ae0c542718aae80ff07040d6802d02aa078c16691d1089e0f12016c0a1005a026c29e402d80fe00b40b9407f838209a417f8467236100b605085ab005a0b1a03cc193047e0b2a016c1e3005901b603c806d035a05240cc843900fe02b401a829f083102b603f8149033210e403681ad015a0a7c16b80ad10d60802056c06d00fe06640d68079015a0c9c2c840ad80da01fc0cc81ad03f61bdc299407f80da073c19c80790182052c03681e3035a05240cc80b7029a1ca403f80ad25321b74060928b03fe5cec0818112829b0fac13c41139aee044cb8e85f10b2a042c8b740ad80da06640a480c100f207cc0568236806b00d40bb80f48297549c11b414981820ef403c823680ff0f1c03f41139e123ba424a8d7681830c7403681ad02461c94779806d035a14f2036c06d05c9) (q (ReplayFast.packedGroup 6 0x5546b5407d86823c2c1a08efd02aa0582006c081001a01f205cc12f01f901f6040807d045e02e45e980ab0eb202ec08f831901be00840b340bb9d66477475b40b9808602060a6804f01762d4405580810362338c98088eb119a02e405f8163068204fc3a340b9a60223a444c87590ff203d40ab80b9048d020605d80ab029a013c5a8807d238a321c099875b0f4a238c47488eb20b61ffc4668165010217ac0ca80f525f6032c0f44165a38a04cc047816481770534027822f07f20274a7d8169017647145b34169813a5b4443088cd07f253ec2f3814d2a2e0ecc05f808f02ca340a07ac7a501ea238c1e69668829b01f45dc83f90299059e0cc8e0882cb013c8e287250e863b1c39591a10791058e0de937a817b077c1a2407d80fa058c10c80bd011e374a0b1c21901a505861a0813f1de1042e7578ead02aa3aea080c4eb01a9015e027810b0202070a003c057000d036ea62800680a7014c00340359186001a005c00b000d0006000803480bb000402e40838106001a060c001018100ee000803a8127036c049415f96be001a05ec0bd000d0576000829282b700041ac4159800208aa0a6c4f1000d045e08b80068297000406d84d08293036c140414580022c4a0a1c7ed000d0506000834c827f137c003407580ea001a09ed4b7000d04ee0008354826b000412b412f81b60c6a095c001141d049e5b68006824b115c003412381b645ea07fc00101fd04763ed800682370004aee41158ab2001a05fc001017d044e0008202821f46cc003410d8002587a085c0012df1042608d8006820b036c45141038002459a067c001019d0406000958a81eb579400340f381b64972077d535000d03aea53800681d300048c940e7a33e001a070c0012241037e06f800681bb038400340d38002034a065c10b000d032600081008187000419040ab862a001a04ec317000d026e2928006812f0684003409581b6000408880a70ff6205c07c8320811f0004047408981b6004c04b809b09ae11541b0406d81b6490c209810720962baa031c0db0026018c865809502a61ca4575857a800f001c00680870002001c021819900da1462006c0db033206d418d805504e5001e000809d001a2b5c05580c90196231c00380c3000210fc09485eb0cca027400691e70306490c2bc8ab701b20d6409096fd0ee21cac04440cb800200344719380800f000404e8a97041a03240948ad7015610fc332800d0ca21394463884914e2210456c80cb238a2adc8458285158a1dc42d180070111032e000800d013a030a064c001013a2b5c055800d01d6030e4dc8a8281570004006809d0ca22b5c272839901562a0c9c0891f11c628fc000844d04160034272809d02ae01cc56c815d0ab629b44208a390cd22a5a055c001001a02743288ad7067a04a40618ad9048a1d643d188e911d6226444080ab0b1606f405c872520460d5c39440c3800202742a481e5067a04a4006865115ae4e0447488eb108a22042c58f3b0172113491f82ab06962adc1bf875302ae0d3c9a382c5158a46f428040ab800200343288123018502761898001013a04a41d9800d1a2e108204ec001001a032c329820b01ba549c00980c907e60fd4839941d122a10fc565809d0d721394055866502f2116c47188410a860d2a064c0010196037411780e7147210fc04e8139019242fa04ec00101ba549c35c88e9113200340658acd144602742288ab502ae0252073c3a9217e032e00080dd2a4e105419e8a8107ea032a06ec001082a0cf406e800114f60fe42f3800c81bb00043ee800c81970004006938111de21941d493d8819300041d483af1526549c55a40098002002205ac1bd015f036c1a0828109c63c2c0aa8ef08157036c1a0828109b602d40b340a9833203f201fc1e5029d006e2cd803e800b001400d406980d2479a053c1111161028e0f28374813b138404e409f8026050a04dc1df1a6d025600990c68123004c821407b80da01ea008c0112b89022e0098238810f06649d2408580260822040c05917a901de036803880e707941c5406b83ca1ad2030c0130435013e000828300da013a02fc1b50b1d016e06d80010aea161407440579772222443e94c480a700040478053270223bc432805b00ae23aa02dc3171722525450881292a4e2eba02bc8cd13021c1c4408413270223bc43283170ca24d2c2268417292a04a4a0e80a10cf6004c031405397721ba45c5400f85520aac0f2845b095e1dbc0074041a87a0cec0ac872903323c5a01fc0011cd2151c0cb8a09032a58345bb403d80ee3b0a01cc001001a0b84a538bb6805b0fac999402b8026185a014c013038e39a407e81df045a06540cf8b48804f02540954023822222ba010c0010205007e020890c802b02640468020801700042a481e5039e01d4018834101460e4c6da4009837a00e2003c72b09ca2762001c0db042d00063928001000e3bfa000c0010122000c0ec8e62800700a46b740018052000c0488007000204fc09e899f2261001e001800105b2002c00084bd0046001c08e8eb2800f002c26a8d6f0002000c00584d5027a04fc055800901360004001800b09aa04fc09e84c9097a017c0848ed91d423b9c003802b00b638b4a34899f0fc2021473140098e4a00040018009002a0514089813f004e022c01f813d23ce267c005801f024a) (ReplayFast.packedGroup 6 0x2400681df0006002c00882a3001d002e004800b037a0032005c0150022002c00181cf038e066407b4009800e000c00882a30282002c00881cb00060a8c00b804101a60f040044017800624e4109800b002207540e581b5028e10ac00b8019066e00ec06a4019836a000c2028015039e18ec2a480f2802f06d400184052b36084c00a81cf007e0b6c07994df2606488200ac0110016000c1dd80170a3d004600181990022073c00a80b90311005602180028023000c0218011002a04bc0088019017e000c1da81cf2bf244bc14d801a8033000c1f595a3002200540e7812f2bf249bc8d180070016049c3928dcb1aae075c6ef4015802a00ac2c280bf00f2000c1f583c12b4600ac2ab80ad00de00a2008c01101f9005603a8031001636e2008c12f00060fac0e795f900220054ad18251220900560e795f900060fac1da9105042624e42029251016203ea008c1bd0c8a002e0038003039e002c0068099003200440de8015003a0f0400b82b924de1c94093914503b5007600a80110032003404c808d039e46640c482750222052c16140178332000a00ac00d002206f40058019011a000c00a81cf002e0fac016933907820da4883829101560072008c00700160064006808d0132039400180150022008c0388e2f000e000c0058015001a023404c80e50022008c02180190259008e1f5802d07821fa41ef819901c500460018043003200540e78023031200441f5832f06ca066420382910865008e00c8003039e0f040218188803300340ef814f0005005e00380030546002c11685f5002a073c03880271c8500560038035001a008c0de80190e92002c00181cf078200dc3b1803d002a005c0b780cf0e4a00ba00ac549036a023404c80e5002a01240808252809311cc3c081c300d500f60c082a2806f000c01a83c100460064006800b2a42066400381bd0572049c06983a2806b000c01180190e5206d42a4800d037a048c04c91ad0696066400681bd039e046415c876f0295008e0068003004606d405e402f824e0782011c003003202dc200872907d6008cbb283b503320a1c21940238006006439483eb016e1d24005838f24720e34a914019857e000a006c0a90005002600480028017000c14d8939005e073c0cc82bf0016170c00685df001f01040438008801b04bc01a4009833200bc004400b8006066449c802f068a177c0da8041010e0026392813b1be1000e0e780090046000c09a91e7017e490c2bc85eb001a002c01b80e9012a02ac757400d8826077c02d81491d2a02b2005c0cd056215e492191e7026a47140ad867b036e00341778019001e05fc00582e8801f03a408b80951d5d003611a851108b6007c04a81170215002e3b3854b0695000e39280090046000c21e80bf0bd6002c0ef8efe8007002401181b5039e000c209924301e62bac46e8106800700240058023039e00340018213018e003c921803b82a62baa006c02304260024051803d1d8e002400580230076034c10980a3018e104c083924323ce2bac05981b90e36146c00a800d06a20d4c024403d81d60ecc131403b801204bc005c0230826073c01880750292002c01a8341027e36d46d581551b7d00d62098149007652e4056908f0736533a005c00b0011008e0038097000e03ac1d989f710ba4184011938116f9008e1d989f710c22334004809d0046073c01a804b007a0fbc1eb87250e861cac1bd877f00c9012e0ef81b50a22096201ac009238a00d401ec0bf0bd60274004802303be4dea01ac3b3013a27dc43088cd006a4684395808f0e8500d60e783c90766002404e802303be00f402b82708013001c004822d0262025a004c08f006a00243928111012605547794009801200d40ae8725039e060c921804d009617ac02c81bf13be01961e48ec6809b02648eb80a6809700d49218183001205740e7804d0186043417594cf2cfe11fc7618b350e0e012a026c7291e060564085404b87660ec40af8c84801300d400480ed04690026004802a806b03ac01a83b3036604f45e6403581d62eec0d1930111d6233405587432ace03ac3ac85f50c9a4d4c1d58ba902422e6c98088e91132238c44f8397017e1fe40e993710cca2ee2011c13f00ea00c41d9807d00460a8414f8ea8804702046bb400d8426031c0ef845b08b2044c068851a800f03ac0068035000e003409480ef00ed001e00382010e56003406e810e800f02ec006804b004619a45db80070e5646845d4913d101e21f406d404b817e073c00685eb032a013404d804a809b00340ca80dd039e08bc73481451c11008e027802300b201742f5819500ca019c041804b801a0374117804b028a0132033c09b001901960118059001a01740ca85eb009e08bc0e38e690136012a02ec04f025101366ff81551bf9012e72f81551cb9008e025804f0252003404d8043022208bc05d8023058609640928411015d008e05d8043001a03740118e0902aa37fc2fa800d01de3372011c04300ca013c006822f0042040c07f84110316008c02e80b5133e10441088111009a04ac1a94065801a037433482f30e4a1ca428280668097152402580c100e5012e10880a3018e003406e817f1c0608bc08180e100ca012a05dc00d01ba19a47bb4007801a037433480072df9020e006913f0516035c02c87710e5617ac04140819ad2))) (q (ReplayFast.packedGroup 4 0x1c00788dd29d61c7c8d780bf11563bfc1cf85e100f627dc42e90612702000e0078007002202ac03d8bcd2ca63262000c007289a004c00780150156000c05091e72486007c00088dd29d61c7c8d7801b01b206440da81370a2219ec036808905de0414284891507a61b7c0528085073e3a8477f824b04b60144010807712f604744fb802510b61e6442487e30fc21f24410832904d9008600380ab248603640a180070022002c029401f802a02ac46e94eb2f390076009944d000e15e4921867b023603240348d0c8037005400380ab23d22374b1b94d28033054403680d4802f00540038013001e04e400b81510012003405094ef0cf655c46864017800e003c00980ab289a002c09c91e7034a490c209806d01aa4ea41bd810d1ed900160038015001e02fc26d91e7034a490c48a80f92a5653ac9d48139000900560079527000d004e009800e8023013c0074007800601740038140801f000c094400d8012018405081b52486479c2bc94cf06fa06940cd807f1a1a007c0228109053a0242004c161032608fca678007001204fc006822d09c23bba006c003026e04a2004c0090bb601f2004c003000e004c0c9823f018a533c58b80210011002e00180f08013039c5864003802a000c00882a3039e00240058939053600340de82db0066) (q (ReplayFast.packedGroup 3 0x14004817301421eb4045801c800b0054003800f000204e400191e7034a4ea446e800f000e006404594d28007004c0078007000204e48f381a5082647a41bd800d0032005c2aa800525190006a95800100aa0022000c007001e00540098011003e2374a75871f235e006c92180d923ce06940c880bf0142000438386f5053a1e0c1b7874b02ae00840c6800b008a006401285e1004604540014025801e001c00980152486027c76189a307390066a2680070032003a010c00f002604dc262805e8017001c007800b017e00e403d8adb0bc2192c33190b0800300040104023802a00440558bb1114e2e8a010c0150026) (ReplayFast.packedGroup 2 0x40038a39001d00060038013001e513420992430af200043b8837b001a491c02a80a10006018c4ac4003a89a003c00380ab002600043b8800d2486104c1bd80550142041c8f4815101aa15e492391e7034a02fc02382ed053a4a341b786270afe1552000c013001e001c00081390006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35989 : (runProg 6 (evenMask 217) (s35989,get4 s35989 0) p35989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h22 h56 h60 h62 h64 h80 h84 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u22 Z1509 22) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u22 Z2749 22) 56) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s35989 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,Z7799,(R u1 Z3 1)⟩,⟨(R Z613 u80 80),Z4470,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5250 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2272,(R (R Z7076 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨(R Z167 u20 20),Z3675,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1018 84),Z4756,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1818,Z5593,Z1818,Z1818⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7389 u54 54),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z349 u103 103),Z3982,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1200,Z4909,Z1200,Z1200⟩,⟨Z1984,Z5774,Z1984,Z1984⟩,⟨(R u113 Z2615 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z504,(R Z4156 u102 102),Z504,Z504⟩,⟨Z1384,Z5066,Z1384,Z1384⟩,⟨Z2174,(R Z6824 u54 54),Z2174,Z2174⟩,⟨Z3045,(R Z7696 u64 64),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R Z7823 u54 54),(R u65 Z34 65)⟩,⟨Z714,Z4535,Z714,Z714⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),(R Z5280 u102 102),(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2299 45),(R (R Z7191 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3718,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1035 84),Z4778,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1834,(R Z5626 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2506 113),(R (R (R Z7418 u16 16) u54 54) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4027,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1251 u86 86) u120 120),Z4967,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u56 Z2038 56),(R (R Z6309 u16 16) u80 80),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),Z7532,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z532,Z4207,Z532,Z532⟩,⟨Z1414,(R Z5119 u103 103),Z1414,Z1414⟩,⟨Z2199,Z6850,Z2199,Z2199⟩,⟨(R (R u60 Z3078 60) u64 64),Z7716,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3560,(R Z7852 u64 64),(R u65 Z68 65)⟩,⟨(R Z773 u80 80),(R Z4595 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5522,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2329,(R Z7267 u54 54),Z2329,Z2329⟩⟩,⟨⟨(R u22 Z263 22),Z3764,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u22 Z1098 22),Z4832,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1854,(R Z5673 u102 102),Z1854,Z1854⟩,⟨Z2522,(R (R Z7436 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z406,Z4079,Z406,Z406⟩,⟨Z1315,Z4991,Z1315,Z1315⟩,⟨(R (R Z2081 u103 103) u120 120),Z6542,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R Z7626 u54 54) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨Z558,Z4234,Z558,Z558⟩,⟨(R u84 Z1450 84),(R Z5148 u102 102),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2224,(R Z6874 u54 54),Z2224,Z2224⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7743 u54 54),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z924 84),Z4675,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1761 u102 102),Z5546,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u45 Z2384 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z309,Z3868,Z309,Z309⟩,⟨Z1171,(R Z4860 u103 103),Z1171,Z1171⟩,⟨Z1870,(R Z5720 u102 102),Z1870,Z1870⟩,⟨(R u49 Z2576 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z478,Z4103,Z478,Z478⟩,⟨Z1353,(R Z5022 u102 102),Z1353,Z1353⟩,⟨Z2152,(R (R Z6781 u16 16) u80 80),Z2152,Z2152⟩,⟨Z2982,Z7660,Z2982,Z2982⟩⟩,⟨⟨Z581,Z4403,Z581,Z581⟩,⟨(R u93 Z1490 93),Z5224,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2245 60),(R Z6991 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3351,Z7770,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R Z7803 u54 54),(R u65 Z21 65)⟩,⟨(R Z617 u80 80),Z4487,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5259 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2279,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2279,Z2279⟩⟩,⟨⟨(R u84 Z175 84),Z3682,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1022 84),(R Z4760 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1822,Z5601,Z1822,Z1822⟩,⟨Z2469,(R (R Z7400 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z353,Z4002,Z353,Z353⟩,⟨(R u56 (R u22 Z1205 22) 56),(R Z4913 u103 103),(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z2000,(R Z5796 u102 102),Z2000,Z2000⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7476 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z508,Z4162,Z508,Z508⟩,⟨Z1394,Z5103,Z1394,Z1394⟩,⟨Z2180,Z6833,Z2180,Z2180⟩,⟨(R u60 Z3056 60),(R Z7700 u54 54),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,Z7830,(R u1 Z38 1)⟩,⟨(R Z720 u80 80),(R Z4559 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1643,Z5292,Z1643,Z1643⟩,⟨(R u45 Z2306 45),(R (R Z7195 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z218,Z3735,Z218,Z218⟩,⟨(R u84 Z1039 84),Z4815,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1838,Z5638,Z1838,Z1838⟩,⟨(R u113 Z2510 113),(R (R Z7423 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z385,Z4050,Z385,Z385⟩,⟨(R u29 Z1266 29),(R Z4971 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2043,(R (R Z6317 u16 16) u80 80),Z2043,Z2043⟩,⟨(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126),(R Z7558 u54 54),(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z542,Z4211,Z542,Z542⟩,⟨(R u60 Z1420 60),Z5127,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2209,Z6856,Z2209,Z2209⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64),(R (R Z7726 u54 54) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3572,Z87,Z87⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4603 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5526,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2333 45),Z7280,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z275,Z3826,Z275,Z275⟩,⟨(R (R (R u22 Z1119 22) u30 30) u54 54),(R Z4840 u102 102),(R (R (R u22 Z1119 22) u30 30) u54 54),(R (R (R u22 Z1119 22) u30 30) u54 54)⟩,⟨Z1858,(R Z5681 u103 103),Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4086 u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1327,Z4995,Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z6589,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),(R Z7638 u54 54),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z562,Z4374,Z562,Z562⟩,⟨(R Z1462 u124 124),Z5152,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2231,(R Z6912 u54 54),Z2231,Z2231⟩,⟨Z3319,Z7748,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z958 u20 20),Z4738,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1770,(R Z5554 u102 102),Z1770,Z1770⟩,⟨(R u45 Z2397 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z319,Z3876,Z319,Z319⟩,⟨Z1178,(R Z4869 u102 102),Z1178,Z1178⟩,⟨(R u45 Z1886 45),Z5732,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2587 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z489,Z4124,Z489,Z489⟩,⟨Z1357,(R Z5030 u103 103),Z1357,Z1357⟩,⟨Z2157,(R (R Z6785 u16 16) u80 80),Z2157,Z2157⟩,⟨(R (R Z2995 u124 124) u126 126),Z7667,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4427,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5229,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 Z2250 60),(R Z7022 u54 54),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3370,Z7776,Z3370,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R Z7809 u54 54),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4515,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5263,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2289 u124 124),(R Z7117 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u84 Z179 84),Z3688,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1027 84),Z4770,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1826,(R Z5609 u103 103),Z1826,Z1826⟩,⟨Z2478,(R (R (R Z7406 u16 16) u54 54) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z359,(R Z4015 u102 102),Z359,Z359⟩,⟨(R u22 Z1215 22),Z4925,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2030,(R Z5818 u103 103),Z2030,Z2030⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7481 u16 16) u54 54) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,⟨Z1406,(R Z5107 u103 103),Z1406,Z1406⟩,⟨Z2184,Z6840,Z2184,Z2184⟩,⟨(R u60 Z3066 60),Z7706,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,(R Z7834 u54 54),(R u1 Z43 1)⟩,⟨(R Z745 u16 16),Z4567,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1653 u80 80),Z5510,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2315 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3741,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 (R u22 Z1044 22) 29),Z4819,(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨Z1846,Z5656,Z1846,Z1846⟩,⟨(R u113 Z2514 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z395,Z4066,Z395,Z395⟩,⟨(R u93 Z1287 93),Z4979,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2047 56),(R (R Z6326 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 Z2828 127),(R Z7592 u54 54),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z546,(R Z4220 u102 102),Z546,Z546⟩,⟨(R u60 Z1429 60),Z5131,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2213,Z6860,Z2213,Z2213⟩,⟨(R u127 Z3244 127),Z7734,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4627 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,(R Z5534 u103 103),Z1733,Z1733⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7291 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3831,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1151,Z4844,Z1151,Z1151⟩,⟨Z1862,(R Z5708 u102 102),Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4090 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,(R Z5004 u103 103),Z1335,Z1335⟩,⟨(R u109 Z2122 109),(R Z6673 u54 54),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2942 u125 125),Z7643,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z567,(R Z4387 u102 102),Z567,Z567⟩,⟨(R u29 Z1477 29),(R Z5160 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2237,(R (R Z6937 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3326,Z7752,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z139,Z3649,Z139,Z139⟩,⟨(R u84 Z967 84),(R Z4742 u102 102),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1789,Z5566,Z1789,Z1789⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7335,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z329,Z3881,Z329,Z329⟩,⟨Z1187,(R Z4877 u103 103),Z1187,Z1187⟩,⟨(R Z1945 u54 54),(R Z5754 u102 102),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u49 Z2591 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z496,Z4142,Z496,Z496⟩,⟨Z1368,Z5042,Z1368,Z1368⟩,⟨Z2161,(R (R Z6789 u16 16) u80 80),Z2161,Z2161⟩,⟨Z2999,(R Z7678 u54 54),Z2999,Z2999⟩⟩,⟨⟨Z599,(R Z4439 u103 103),Z599,Z599⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5238 u102 102),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u60 Z2256 60),(R (R Z7030 u54 54) u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3397,Z7780,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3488,(R Z7818 u54 54),(R u65 Z29 65)⟩,⟨Z671,(R Z4523 u103 103),Z671,Z671⟩,⟨(R (R Z1628 u30 30) u64 64),Z5272,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨(R Z2293 u124 124),(R (R Z7166 u54 54) u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u84 Z183 84),Z3710,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1031 84),Z4774,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1830,(R Z5618 u102 102),Z1830,Z1830⟩,⟨(R Z2485 u80 80),(R (R Z7414 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z366,(R Z4020 u103 103),Z366,Z366⟩,⟨(R u84 Z1232 84),Z4930,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2034,(R (R Z6173 u16 16) u80 80),Z2034,Z2034⟩,⟨(R u113 Z2720 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z524,Z4198,Z524,Z524⟩,⟨Z1410,Z5115,Z1410,Z1410⟩,⟨Z2188,Z6845,Z2188,Z2188⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7711 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,(R Z7842 u64 64),(R u65 Z63 65)⟩,⟨Z750,Z4572,Z750,Z750⟩,⟨(R Z1657 u80 80),Z5514,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2321 109),Z7231,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z247,Z3760,Z247,Z247⟩,⟨(R u93 Z1083 93),Z4828,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,(R Z5664 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2518 113),(R (R Z7432 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z402,Z4073,Z402,Z402⟩,⟨Z1304,(R Z4983 u103 103),Z1304,Z1304⟩,⟨Z2074,(R (R Z6342 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u56 Z2847 56),Z7610,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z551,Z4227,Z551,Z551⟩,⟨Z1442,(R Z5140 u103 103),Z1442,Z1442⟩,⟨Z2219,(R Z6868 u64 64),Z2219,Z2219⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7739,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z883,(R Z4632 u103 103),Z883,Z883⟩,⟨Z1752,(R Z5542 u102 102),Z1752,Z1752⟩,⟨(R u109 Z2359 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨Z1160,Z4852,Z1160,Z1160⟩,⟨Z1866,Z5712,Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R (R (R Z7448 u16 16) u54 54) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z462,Z4095,Z462,Z462⟩,⟨Z1345,(R Z5013 u103 103),Z1345,Z1345⟩,⟨Z2138,(R (R Z6733 u16 16) u80 80),Z2138,Z2138⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7647 u54 54),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z574,Z4395,Z574,Z574⟩,⟨(R u93 Z1485 93),Z5172,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2241,(R (R (R Z6941 u16 16) u54 54) u80 80),Z2241,Z2241⟩,⟨Z3335,(R Z7759 u54 54),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z163,Z3656,Z163,Z163⟩,⟨Z979,Z4746,Z979,Z979⟩,⟨(R Z1813 u103 103),Z5588,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2456 u64 64),(R Z7378 u54 54),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z340,Z3976,Z340,Z340⟩,⟨Z1196,Z4889,Z1196,Z1196⟩,⟨(R Z1949 u54 54),(R Z5762 u103 103),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u113 Z2605 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z500,Z4148,Z500,Z500⟩,⟨Z1375,Z5062,Z1375,Z1375⟩,⟨Z2166,(R Z6805 u64 64),Z2166,Z2166⟩,⟨(R u127 Z3038 127),(R Z7686 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z606,Z4446,Z606,Z606⟩,⟨(R u29 Z1556 29),Z5242,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u60 Z2261 60),(R (R Z7071 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3420,(R Z7788 u54 54),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z7800,(R u1 Z18 1)⟩,⟨(R Z614 u80 80),Z4471,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1581 93),Z5251,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2273,(R (R (R Z7077 u16 16) u54 54) u80 80),Z2273,Z2273⟩⟩,⟨⟨Z172,Z3677,Z172,Z172⟩,⟨(R u84 Z1019 84),Z4757,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1819,Z5598,Z1819,Z1819⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7391 u54 54) u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z350 u103 103),Z3983,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1201,Z4910,Z1201,Z1201⟩,⟨Z1996,(R (R Z5789 u102 102) u103 103),Z1996,Z1996⟩,⟨(R u113 Z2616 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z505,(R Z4158 u103 103),Z505,Z505⟩,⟨Z1385,Z5067,Z1385,Z1385⟩,⟨Z2175,(R Z6828 u64 64),Z2175,Z2175⟩,⟨(R Z3049 u124 124),Z7697,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R Z7824 u54 54),Z35⟩,⟨Z715,Z4536,Z715,Z715⟩,⟨Z1637,(R Z5285 u103 103),Z1637,Z1637⟩,⟨(R u45 Z2301 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z189,Z3719,Z189,Z189⟩,⟨(R u84 Z1036 84),Z4779,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1835,(R Z5627 u103 103),Z1835,Z1835⟩,⟨(R u113 Z2507 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z380,Z4029,Z380,Z380⟩,⟨Z1254,Z4968,Z1254,Z1254⟩,⟨Z2039,(R (R Z6310 u16 16) u80 80),Z2039,Z2039⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),(R Z7538 u64 64),(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z536,Z4208,Z536,Z536⟩,⟨Z1416,Z5120,Z1416,Z1416⟩,⟨Z2203,(R Z6851 u54 54),Z2203,Z2203⟩,⟨(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),Z7720,(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z774 u80 80),(R Z4596 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5523 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2330 45),Z7275,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u22 Z264 22),Z3765,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u22 Z1101 22),Z4833,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1855,(R Z5674 u102 102),Z1855,Z1855⟩,⟨(R u49 Z2526 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4080,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,Z4992,Z1316,Z1316⟩,⟨Z2083,Z6546,Z2083,Z2083⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),(R Z7629 u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨Z559,Z4235,Z559,Z559⟩,⟨Z1451,(R Z5149 u103 103),Z1451,Z1451⟩,⟨Z2225,(R Z6875 u54 54),Z2225,Z2225⟩,⟨(R u127 Z3300 127),Z7745,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z929,Z4676,Z929,Z929⟩,⟨Z1762,(R (R Z5551 u102 102) u103 103),Z1762,Z1762⟩,⟨(R u45 Z2386 45),(R (R (R Z7302 u16 16) u54 54) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z310,Z3873,Z310,Z310⟩,⟨Z1172,Z4861,Z1172,Z1172⟩,⟨Z1871,(R Z5725 u103 103),Z1871,Z1871⟩,⟨(R u49 Z2577 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z483,Z4104,Z483,Z483⟩,⟨Z1354,(R Z5023 u102 102),Z1354,Z1354⟩,⟨Z2153,(R (R Z6782 u16 16) u80 80),Z2153,Z2153⟩,⟨Z2992,Z7661,Z2992,Z2992⟩⟩,⟨⟨Z585,Z4422,Z585,Z585⟩,⟨(R u93 Z1491 93),(R Z5226 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2246,(R Z7011 u54 54),Z2246,Z2246⟩,⟨Z3352,(R Z7771 u54 54),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,Z7805,(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4492,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1591 93),(R Z5260 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2281,(R Z7106 u64 64),Z2281,Z2281⟩⟩,⟨⟨Z176,Z3683,Z176,Z176⟩,⟨(R u84 Z1023 84),Z4761,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1823,Z5602,Z1823,Z1823⟩,⟨Z2472,(R (R Z7402 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z354,Z4006,Z354,Z354⟩,⟨Z1209,Z4916,Z1209,Z1209⟩,⟨Z2001,(R Z5797 u102 102),Z2001,Z2001⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z509,Z4163,Z509,Z509⟩,⟨Z1395,Z5104,Z1395,Z1395⟩,⟨Z2181,(R Z6834 u54 54),Z2181,Z2181⟩,⟨(R u60 Z3060 60),Z7702,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3527,(R Z7831 u64 64),(R u1 Z39 1)⟩,⟨(R Z721 u80 80),(R Z4560 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1645,Z5293,Z1645,Z1645⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7196 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u65 Z221 65),Z3737,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1040 84),Z4816,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1839,Z5653,Z1839,Z1839⟩,⟨(R u113 Z2511 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z386,Z4051,Z386,Z386⟩,⟨Z1278,Z4972,Z1278,Z1278⟩,⟨(R u56 Z2044 56),(R (R Z6318 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2787,(R (R Z7560 u54 54) u64 64),Z2787,Z2787⟩⟩,⟨⟨Z543,Z4215,Z543,Z543⟩,⟨(R u60 Z1423 60),Z5128,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2210,Z6857,Z2210,Z2210⟩,⟨(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62),Z7730,(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62)⟩⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4604 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5527,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2334 45),(R Z7282 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z284,Z3827,Z284,Z284⟩,⟨(R (R (R u22 Z1120 22) u30 30) u54 54),(R Z4841 u103 103),(R (R (R u22 Z1120 22) u30 30) u54 54),(R (R (R u22 Z1120 22) u30 30) u54 54)⟩,⟨Z1859,(R Z5682 u103 103),Z1859,Z1859⟩,⟨(R u113 Z2549 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4087 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1329 u30 30),Z4997,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u109 Z2115 109),(R Z6609 u54 54),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),Z7639,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z563,Z4378,Z563,Z563⟩,⟨(R u29 Z1473 29),(R (R Z5157 u102 102) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2232,(R Z6927 u54 54),Z2232,Z2232⟩,⟨Z3320,(R Z7749 u54 54),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z959 u20 20),Z4739,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1783,(R Z5559 u103 103),Z1783,Z1783⟩,⟨(R u109 Z2409 109),Z7309,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z320,Z3877,Z320,Z320⟩,⟨Z1180,(R Z4870 u102 102),Z1180,Z1180⟩,⟨(R u109 Z1917 109),Z5733,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2588 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z491,Z4134,Z491,Z491⟩,⟨Z1359,(R Z5031 u103 103),Z1359,Z1359⟩,⟨Z2158,(R (R Z6786 u16 16) u80 80),Z2158,Z2158⟩,⟨(R Z2996 u124 124),(R Z7668 u54 54),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z593,(R Z4434 u102 102),Z593,Z593⟩,⟨(R u93 Z1527 93),Z5230,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2252 60),(R Z7026 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3385,(R Z7777 u54 54),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3464,(R (R Z7811 u54 54) u64 64),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4516,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5268 u102 102),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2290,Z7145,Z2290,Z2290⟩⟩,⟨⟨Z180,Z3706,Z180,Z180⟩,⟨(R u84 Z1028 84),Z4771,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1827,Z5610,Z1827,Z1827⟩,⟨Z2482,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z360,(R Z4016 u102 102),Z360,Z360⟩,⟨(R u56 (R u22 Z1216 22) 56),Z4926,(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨Z2031,(R Z5823 u103 103),Z2031,Z2031⟩,⟨(R u113 Z2708 113),(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z518,Z4170,Z518,Z518⟩,⟨Z1407,Z5108,Z1407,Z1407⟩,⟨Z2185,Z6841,Z2185,Z2185⟩,⟨(R u60 Z3067 60),(R Z7707 u54 54),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3534,(R (R Z7836 u54 54) u64 64),(R u1 Z44 1)⟩,⟨(R Z746 u16 16),Z4568,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1654,Z5511,Z1654,Z1654⟩,⟨(R u109 Z2317 109),(R Z7210 u54 54),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 (R u22 Z1050 22) 29),Z4821,(R u29 (R u22 Z1050 22) 29),(R u29 (R u22 Z1050 22) 29)⟩,⟨Z1847,Z5657,Z1847,Z1847⟩,⟨(R u113 Z2515 113),(R (R (R Z7429 u16 16) u54 54) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z398,Z4067,Z398,Z398⟩,⟨(R u93 Z1292 93),Z4980,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,(R (R (R Z6329 u16 16) u54 54) u80 80),Z2048,Z2048⟩,⟨(R u127 Z2831 127),Z7598,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z547,(R Z4222 u103 103),Z547,Z547⟩,⟨(R u60 Z1432 60),Z5133,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2214,Z6861,Z2214,Z2214⟩,⟨(R u127 Z3245 127),Z7735,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4628 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,Z5535,Z1734,Z1734⟩,⟨(R u45 Z2338 45),(R (R Z7294 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3854,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1154,Z4849,Z1154,Z1154⟩,⟨Z1863,(R Z5709 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2553 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4091 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1336,Z5005,Z1336,Z1336⟩,⟨(R u109 Z2128 109),(R Z6677 u54 54),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,Z7644,Z2946,Z2946⟩⟩,⟨⟨Z568,(R Z4390 u103 103),Z568,Z568⟩,⟨(R u29 Z1480 29),(R Z5165 u103 103),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2238,(R (R Z6938 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3328,(R Z7753 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨(R u84 Z968 84),(R Z4743 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1799,Z5567,Z1799,Z1799⟩,⟨(R u109 Z2421 109),Z7336,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z331,Z3903,Z331,Z331⟩,⟨Z1190,(R Z4878 u103 103),Z1190,Z1190⟩,⟨Z1946,(R Z5755 u102 102),Z1946,Z1946⟩,⟨(R u113 Z2602 113),(R (R (R Z7463 u16 16) u54 54) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z497,Z4143,Z497,Z497⟩,⟨Z1369,Z5059,Z1369,Z1369⟩,⟨Z2162,(R (R Z6790 u16 16) u80 80),Z2162,Z2162⟩,⟨(R u60 Z3008 60),(R Z7679 u54 54),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z600,Z4442,Z600,Z600⟩,⟨Z1553,(R Z5239 u103 103),Z1553,Z1553⟩,⟨Z2257,(R (R Z7053 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3413,(R Z7781 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3489,Z7820,(R u65 Z30 65)⟩,⟨(R Z693 u16 16),Z4527,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R Z5277 u102 102) u103 103),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R Z2294 u124 124),(R Z7169 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u84 Z184 84),Z3712,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1032 84),(R Z4775 u102 102),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1831,(R Z5619 u102 102),Z1831,Z1831⟩,⟨(R Z2486 u80 80),(R (R Z7415 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z369,Z4022,Z369,Z369⟩,⟨(R u84 Z1233 84),Z4931,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2035,(R (R Z6234 u16 16) u80 80),Z2035,Z2035⟩,⟨(R u113 Z2726 113),(R Z7496 u54 54),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z528,Z4202,Z528,Z528⟩,⟨Z1411,Z5116,Z1411,Z1411⟩,⟨Z2189,(R Z6847 u64 64),Z2189,Z2189⟩,⟨(R (R u60 Z3074 60) u64 64),Z7712,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3542,(R Z7843 u54 54),(R u65 Z65 65)⟩,⟨Z767,(R (R Z4590 u102 102) u103 103),Z767,Z767⟩,⟨(R Z1658 u80 80),Z5515,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2322 109),(R Z7243 u54 54),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u22 Z255 22),Z3761,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u93 Z1088 93),(R Z4829 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1851,Z5666,Z1851,Z1851⟩,⟨(R u113 Z2519 113),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4074,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1307,Z4984,Z1307,Z1307⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2850 56),(R Z7611 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z555,Z4228,Z555,Z555⟩,⟨(R u84 Z1444 84),Z5141,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2220,(R Z6869 u54 54),Z2220,Z2220⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7740 u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z900 22),Z4651,(R u22 Z900 22),(R u22 Z900 22)⟩,⟨Z1753,(R Z5543 u103 103),Z1753,Z1753⟩,⟨(R u109 Z2362 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z302,Z3861,Z302,Z302⟩,⟨Z1167,Z4853,Z1167,Z1167⟩,⟨Z1867,(R (R Z5717 u102 102) u103 103),Z1867,Z1867⟩,⟨(R u113 Z2557 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z471,Z4099,Z471,Z471⟩,⟨Z1347,Z5014,Z1347,Z1347⟩,⟨Z2145,(R (R Z6749 u16 16) u80 80),Z2145,Z2145⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7652,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z575,Z4398,Z575,Z575⟩,⟨(R u93 Z1486 93),Z5173,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2242,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2242,Z2242⟩,⟨Z3337,(R Z7760 u54 54),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3671,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z988,Z4751,Z988,Z988⟩,⟨(R Z1814 u103 103),(R Z5589 u102 102),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2457 u16 16),Z7380,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z343,Z3978,Z343,Z343⟩,⟨Z1197,Z4904,Z1197,Z1197⟩,⟨(R Z1950 u54 54),(R Z5763 u103 103),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2612 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z501,Z4151,Z501,Z501⟩,⟨Z1381,Z5063,Z1381,Z1381⟩,⟨Z2170,Z6819,Z2170,Z2170⟩,⟨(R u127 Z3042 127),Z7688,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z607,Z4447,Z607,Z607⟩,⟨(R u29 Z1564 29),Z5247,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u60 Z2262 60),(R (R Z7073 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3424,(R (R Z7790 u54 54) u64 64),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3454,Z7801,(R u65 Z19 65)⟩,⟨Z615,(R Z4479 u102 102),Z615,Z615⟩,⟨(R u93 Z1582 93),Z5253,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2275,(R (R Z7078 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨(R u84 Z173 84),Z3679,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1020 84),Z4758,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1820,(R Z5599 u102 102),Z1820,Z1820⟩,⟨Z2466,(R Z7394 u64 64),Z2466,Z2466⟩⟩,⟨⟨(R Z351 u103 103),Z3994,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u22 Z1203 22),Z4911,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z1998,(R (R Z5790 u102 102) u103 103),Z1998,Z1998⟩,⟨(R u113 Z2617 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z506,(R Z4159 u103 103),Z506,Z506⟩,⟨Z1389,Z5068,Z1389,Z1389⟩,⟨Z2177,Z6829,Z2177,Z2177⟩,⟨(R u60 Z3054 60),Z7698,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R (R Z7826 u54 54) u64 64),(R u1 Z36 1)⟩,⟨(R Z718 u80 80),(R Z4555 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1639,(R Z5286 u103 103),Z1639,Z1639⟩,⟨(R u45 Z2302 45),(R (R Z7193 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z194,Z3721,Z194,Z194⟩,⟨(R u84 Z1037 84),Z4813,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1836,Z5632,Z1836,Z1836⟩,⟨(R u113 Z2508 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z382,Z4031,Z382,Z382⟩,⟨(R u29 Z1255 29),Z4969,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2040 56),(R (R Z6313 u16 16) u80 80),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126),(R Z7552 u54 54),(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z539,Z4209,Z539,Z539⟩,⟨(R u60 Z1417 60),Z5121,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2204,Z6853,Z2204,Z2204⟩,⟨(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64),Z7721,(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z776,(R Z4599 u102 102),Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5524 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2331 45),Z7276,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z265,Z3774,Z265,Z265⟩,⟨(R u22 Z1107 22),Z4838,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1856,(R Z5675 u102 102),Z1856,Z1856⟩,⟨(R u49 Z2530 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4083,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1321,(R Z4993 u102 102),Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z6574,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7635,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z560,Z4236,Z560,Z560⟩,⟨(R u84 Z1453 84),Z5150,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2229,(R (R Z6877 u54 54) u64 64),Z2229,Z2229⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7746,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z934 u86 86),Z4733,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1763 u102 102),(R Z5552 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u45 Z2393 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z316,Z3874,Z316,Z316⟩,⟨Z1173,Z4863,Z1173,Z1173⟩,⟨(R u45 Z1873 45),(R Z5726 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2579 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z486,Z4122,Z486,Z486⟩,⟨Z1355,(R Z5024 u102 102),Z1355,Z1355⟩,⟨Z2154,(R (R Z6783 u16 16) u80 80),Z2154,Z2154⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7662 u54 54),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4423,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5227 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2248 60),(R Z7017 u54 54),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3357,Z7774,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,Z7806,(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4495,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5261,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2283,(R Z7113 u54 54),Z2283,Z2283⟩⟩,⟨⟨(R u84 Z177 84),Z3684,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1024 84),Z4762,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1824,Z5603,Z1824,Z1824⟩,⟨Z2473,(R (R Z7403 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z356,Z4007,Z356,Z356⟩,⟨(R u56 Z1210 56),Z4923,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2002,(R Z5802 u102 102),Z2002,Z2002⟩,⟨(R u84 Z2664 84),(R (R (R Z7479 u16 16) u54 54) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z510,Z4164,Z510,Z510⟩,⟨Z1396,Z5105,Z1396,Z1396⟩,⟨Z2182,(R Z6838 u64 64),Z2182,Z2182⟩,⟨(R u60 Z3061 60),(R Z7704 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,(R Z7832 u64 64),(R u1 Z40 1)⟩,⟨Z722,Z4563,Z722,Z722⟩,⟨Z1647,Z5298,Z1647,Z1647⟩,⟨(R u109 Z2313 109),(R (R (R Z7197 u16 16) u54 54) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3738,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1041 84),(R Z4817 u102 102),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1840,(R Z5654 u102 102),Z1840,Z1840⟩,⟨(R u113 Z2512 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z389,Z4054,Z389,Z389⟩,⟨(R u93 Z1281 93),Z4973,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2045,(R (R Z6321 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u56 Z2790 56),Z7570,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z544,(R Z4218 u102 102),Z544,Z544⟩,⟨Z1425,(R Z5129 u102 102),Z1425,Z1425⟩,⟨Z2211,(R Z6858 u54 54),Z2211,Z2211⟩,⟨(R u127 Z3242 127),(R Z7731 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4623 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z5532,Z1712,Z1712⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7284 u54 54),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R Z294 u86 86),Z3829,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R (R u22 Z1121 22) u30 30) u54 54),Z4842,(R (R (R u22 Z1121 22) u30 30) u54 54),(R (R (R u22 Z1121 22) u30 30) u54 54)⟩,⟨Z1860,Z5688,Z1860,Z1860⟩,⟨(R u113 Z2550 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4088 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1330 u30 30),Z5002,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2116 109),Z6630,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),Z7640,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z564,Z4379,Z564,Z564⟩,⟨(R u29 Z1474 29),(R Z5158 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2235,(R (R Z6934 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3323,Z7750,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z960 u20 20),Z4740,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1787,(R Z5560 u103 103),Z1787,Z1787⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7319 u64 64),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z323,Z3878,Z323,Z323⟩,⟨Z1184,(R Z4871 u102 102),Z1184,Z1184⟩,⟨(R (R Z1920 u102 102) u103 103),Z5738,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u49 Z2589 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z492,Z4138,Z492,Z492⟩,⟨Z1360,Z5036,Z1360,Z1360⟩,⟨Z2159,(R (R Z6787 u16 16) u80 80),Z2159,Z2159⟩,⟨(R Z2997 u126 126),Z7671,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z594,(R Z4435 u102 102),Z594,Z594⟩,⟨(R u93 Z1529 93),Z5236,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u60 Z2254 60),(R Z7027 u54 54),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3393,Z7778,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,Z7813,(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4519 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z5270,Z1606,Z1606⟩,⟨(R Z2291 u124 124),(R Z7147 u54 54),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u84 Z181 84),Z3707,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1029 84),Z4772,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1828,Z5612,Z1828,Z1828⟩,⟨(R Z2483 u80 80),(R (R Z7411 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z363,(R Z4018 u103 103),Z363,Z363⟩,⟨(R u56 (R u22 Z1217 22) 56),(R Z4928 u102 102),(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨Z2032,Z5838,Z2032,Z2032⟩,⟨(R u113 Z2713 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z519,Z4171,Z519,Z519⟩,⟨Z1408,Z5109,Z1408,Z1408⟩,⟨Z2186,Z6842,Z2186,Z2186⟩,⟨(R u60 Z3068 60),Z7708,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,Z7840,(R u1 Z45 1)⟩,⟨(R Z747 u16 16),Z4569,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1655 u80 80),(R Z5512 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2318 109),(R Z7214 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3758,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1056 29),Z4826,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1848,Z5658,Z1848,Z1848⟩,⟨(R u113 Z2516 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4070,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1293 93),Z4981,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2049 56),(R (R (R Z6330 u16 16) u54 54) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7605,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z548,(R Z4223 u103 103),Z548,Z548⟩,⟨Z1440,Z5138,Z1440,Z1440⟩,⟨Z2217,Z6863,Z2217,Z2217⟩,⟨(R u127 Z3246 127),(R Z7736 u54 54),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4630 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5536,Z1735,Z1735⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7295 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3858,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1155,(R Z4850 u102 102),Z1155,Z1155⟩,⟨Z1864,Z5710,Z1864,Z1864⟩,⟨(R u113 Z2554 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z455,(R Z4092 u103 103),Z455,Z455⟩,⟨Z1343,Z5006,Z1343,Z1343⟩,⟨Z2133,(R (R Z6716 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7645,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z569,(R Z4391 u103 103),Z569,Z569⟩,⟨(R (R (R u29 Z1483 29) u30 30) u61 61),(R Z5166 u103 103),(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R (R u29 Z1483 29) u30 30) u61 61)⟩,⟨Z2239,(R (R Z6939 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3331,(R Z7754 u54 54),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z159,Z3652,Z159,Z159⟩,⟨(R u84 Z969 84),Z4744,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1800,Z5572,Z1800,Z1800⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7370,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z332,Z3974,Z332,Z332⟩,⟨Z1193,Z4883,Z1193,Z1193⟩,⟨(R Z1947 u54 54),(R Z5756 u102 102),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u113 Z2603 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z498,Z4146,Z498,Z498⟩,⟨Z1370,Z5060,Z1370,Z1370⟩,⟨Z2164,(R (R Z6791 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u60 Z3009 60),(R (R Z7681 u54 54) u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z601,Z4443,Z601,Z601⟩,⟨(R u29 Z1554 29),Z5240,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u60 Z2258 60),(R (R Z7069 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3417,(R Z7782 u54 54),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3493,Z7821,(R u65 Z31 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4528,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5278 u102 102),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2297 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z185,Z3715,Z185,Z185⟩,⟨(R u84 Z1033 84),(R Z4776 u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1832,(R Z5620 u102 102),Z1832,Z1832⟩,⟨(R Z2487 u80 80),(R (R Z7416 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z372,Z4023,Z372,Z372⟩,⟨Z1235,Z4932,Z1235,Z1235⟩,⟨(R u56 Z2036 56),(R (R Z6305 u16 16) u80 80),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z2731 u125 125),(R Z7517 u54 54),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z529,Z4203,Z529,Z529⟩,⟨Z1412,Z5117,Z1412,Z1412⟩,⟨Z2197,Z6848,Z2197,Z2197⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7713 u54 54),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3543,(R (R Z7845 u54 54) u64 64),(R u65 Z66 65)⟩,⟨(R Z771 u80 80),(R (R Z4591 u102 102) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5516,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2324 109),Z7245,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u22 Z261 22),Z3762,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1091 u86 86),(R Z4830 u103 103),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1852,Z5667,Z1852,Z1852⟩,⟨(R u113 Z2520 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4075,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1309,Z4985,Z1309,Z1309⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6517,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2859 56),(R Z7623 u54 54),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z556,Z4231,Z556,Z556⟩,⟨Z1445,Z5142,Z1445,Z1445⟩,⟨Z2222,Z6872,Z2222,Z2222⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7741,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z907 u20 20),Z4655,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1759 u102 102),Z5544,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2382,(R (R Z7299 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z305,Z3864,Z305,Z305⟩,⟨Z1169,Z4854,Z1169,Z1169⟩,⟨Z1868,(R Z5718 u102 102),Z1868,Z1868⟩,⟨(R u113 Z2558 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z472,Z4100,Z472,Z472⟩,⟨Z1349,Z5016,Z1349,Z1349⟩,⟨Z2150,(R Z6763 u64 64),Z2150,Z2150⟩,⟨(R u60 Z2962 60),Z7653,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z579,Z4399,Z579,Z579⟩,⟨(R u93 Z1487 93),Z5178,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2243,(R Z6977 u54 54),Z2243,Z2243⟩,⟨Z3339,(R (R Z7762 u54 54) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3672,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1016 84),Z4754,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1815,(R Z5590 u103 103),Z1815,Z1815⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7382 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z347,Z3979,Z347,Z347⟩,⟨Z1198,Z4907,Z1198,Z1198⟩,⟨Z1982,Z5768,Z1982,Z1982⟩,⟨(R u113 Z2613 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z502,(R Z4154 u102 102),Z502,Z502⟩,⟨Z1382,(R Z5064 u102 102),Z1382,Z1382⟩,⟨Z2171,Z6821,Z2171,Z2171⟩,⟨(R u127 Z3043 127),Z7691,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z611,Z4451,Z611,Z611⟩,⟨(R u29 Z1565 29),Z5248,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2269,(R (R Z7074 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3433,Z7797,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3455,(R Z7802 u64 64),(R u65 Z20 65)⟩,⟨(R Z616 u80 80),(R Z4483 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5258,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2277,(R (R Z7079 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z174,Z3680,Z174,Z174⟩,⟨(R u84 Z1021 84),(R Z4759 u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1821,(R Z5600 u103 103),Z1821,Z1821⟩,⟨Z2467,(R (R Z7399 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R Z352 u103 103),Z3998,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u22 Z1204 22),(R Z4912 u102 102),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z1999,(R (R Z5791 u102 102) u103 103),Z1999,Z1999⟩,⟨Z2628,(R (R (R Z7474 u16 16) u54 54) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z507,(R Z4160 u103 103),Z507,Z507⟩,⟨Z1392,Z5102,Z1392,Z1392⟩,⟨Z2179,Z6830,Z2179,Z2179⟩,⟨(R u60 Z3055 60),Z7699,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R Z7829 u64 64),(R u1 Z37 1)⟩,⟨(R Z719 u80 80),(R Z4556 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1641,(R Z5287 u103 103),Z1641,Z1641⟩,⟨(R u45 Z2303 45),(R (R Z7194 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1038 84),Z4814,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1837,Z5633,Z1837,Z1837⟩,⟨(R u113 Z2509 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z383,Z4032,Z383,Z383⟩,⟨(R u29 Z1260 29),(R Z4970 u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u56 Z2042 56),(R (R Z6314 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R Z7557 u54 54),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z541,Z4210,Z541,Z541⟩,⟨Z1419,Z5122,Z1419,Z1419⟩,⟨Z2207,(R Z6855 u64 64),Z2207,Z2207⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R Z7724 u54 54),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3570,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z830,(R Z4602 u102 102),Z830,Z830⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5525,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7277 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u22 Z267 22),Z3823,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R (R (R u22 Z1117 22) u30 30) u54 54),Z4839,(R (R (R u22 Z1117 22) u30 30) u54 54),(R (R (R u22 Z1117 22) u30 30) u54 54)⟩,⟨Z1857,(R Z5680 u103 103),Z1857,Z1857⟩,⟨(R u49 Z2531 49),(R (R (R Z7439 u16 16) u54 54) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4084,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1322,(R Z4994 u103 103),Z1322,Z1322⟩,⟨Z2107,Z6578,Z2107,Z2107⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),Z7636,(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨Z561,Z4370,Z561,Z561⟩,⟨(R u84 Z1456 84),Z5151,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2230,(R (R Z6886 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3318,(R Z7747 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,Z4734,Z936,Z936⟩,⟨Z1765,(R Z5553 u102 102),Z1765,Z1765⟩,⟨(R u45 Z2395 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z317,Z3875,Z317,Z317⟩,⟨Z1177,(R (R Z4868 u102 102) u103 103),Z1177,Z1177⟩,⟨(R u45 Z1880 45),(R Z5727 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2586 49),(R (R (R Z7456 u16 16) u54 54) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z488,Z4123,Z488,Z488⟩,⟨Z1356,(R Z5029 u103 103),Z1356,Z1356⟩,⟨Z2156,(R (R Z6784 u16 16) u80 80),Z2156,Z2156⟩,⟨(R (R Z2994 u124 124) u126 126),Z7665,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z589,Z4426,Z589,Z589⟩,⟨(R u93 Z1496 93),Z5228,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2249,(R Z7021 u64 64),Z2249,Z2249⟩,⟨Z3359,(R Z7775 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R Z7808 u54 54),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4496,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1593 93),Z5262,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2286,Z7115,Z2286,Z2286⟩⟩,⟨⟨Z178,Z3686,Z178,Z178⟩,⟨(R u84 Z1025 84),Z4763,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1825,(R Z5608 u102 102),Z1825,Z1825⟩,⟨Z2475,(R (R Z7404 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z357,(R Z4014 u102 102),Z357,Z357⟩,⟨(R u56 Z1211 56),Z4924,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2003,(R Z5817 u103 103),Z2003,Z2003⟩,⟨(R u84 Z2670 84),(R (R (R Z7480 u16 16) u54 54) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z511,Z4166,Z511,Z511⟩,⟨Z1402,(R Z5106 u102 102),Z1402,Z1402⟩,⟨Z2183,Z6839,Z2183,Z2183⟩,⟨(R u60 Z3062 60),Z7705,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R Z7833 u54 54),(R u1 Z41 1)⟩,⟨Z724,Z4564,Z724,Z724⟩,⟨Z1650,Z5509,Z1650,Z1650⟩,⟨(R u109 Z2314 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3739,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,(R Z4818 u103 103),Z1042,Z1042⟩,⟨Z1845,(R Z5655 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2513 113),(R (R Z7427 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z392,Z4055,Z392,Z392⟩,⟨(R u93 Z1286 93),Z4974,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2046 56),(R (R Z6322 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 Z2797 56),(R Z7577 u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z545,(R Z4219 u102 102),Z545,Z545⟩,⟨(R u60 Z1426 60),(R Z5130 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2212,Z6859,Z2212,Z2212⟩,⟨(R u127 Z3243 127),Z7733,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4624 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R Z5533 u102 102),Z1723,Z1723⟩,⟨(R u45 Z2336 45),(R (R Z7286 u54 54) u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z295 u102 102),Z3830,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1148,Z4843,Z1148,Z1148⟩,⟨Z1861,Z5693,Z1861,Z1861⟩,⟨(R u113 Z2551 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4089 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1333 u30 30),(R Z5003 u102 102),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 Z2121 109),(R Z6650 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),(R Z7642 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z565,(R Z4385 u102 102),Z565,Z565⟩,⟨(R u29 Z1475 29),(R Z5159 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2236,(R (R Z6935 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3325,Z7751,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z962,Z4741,Z962,Z962⟩,⟨Z1788,(R Z5561 u103 103),Z1788,Z1788⟩,⟨(R u109 Z2412 109),Z7332,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z328,Z3879,Z328,Z328⟩,⟨Z1186,(R Z4876 u103 103),Z1186,Z1186⟩,⟨Z1937,(R (R Z5753 u102 102) u103 103),Z1937,Z1937⟩,⟨(R u49 Z2590 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z495,Z4139,Z495,Z495⟩,⟨Z1363,Z5037,Z1363,Z1363⟩,⟨Z2160,(R (R (R Z6788 u16 16) u54 54) u80 80),Z2160,Z2160⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7673 u54 54),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z595,(R Z4436 u102 102),Z595,Z595⟩,⟨(R u93 Z1532 93),Z5237,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2255,(R Z7028 u54 54),Z2255,Z2255⟩,⟨Z3395,Z7779,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,(R Z7816 u64 64),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4522 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1627 u16 16) u30 30),Z5271,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R Z2292 u124 124),Z7148,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z182,Z3708,Z182,Z182⟩,⟨(R u84 Z1030 84),Z4773,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1829,(R (R Z5617 u102 102) u103 103),Z1829,Z1829⟩,⟨(R Z2484 u80 80),(R (R Z7412 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z365,(R Z4019 u103 103),Z365,Z365⟩,⟨(R u56 Z1221 56),(R Z4929 u103 103),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2033 56),(R (R Z5970 u16 16) u80 80),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u113 Z2719 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z522,Z4172,Z522,Z522⟩,⟨Z1409,Z5110,Z1409,Z1409⟩,⟨Z2187,(R Z6843 u54 54),Z2187,Z2187⟩,⟨(R u60 Z3072 60),Z7710,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3538,(R Z7841 u64 64),(R u65 Z62 65)⟩,⟨(R Z748 u16 16),Z4571,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1656 u80 80),(R Z5513 u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2319 109),Z7227,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z244,Z3759,Z244,Z244⟩,⟨(R u93 Z1082 93),Z4827,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1849,(R Z5663 u102 102),Z1849,Z1849⟩,⟨(R u113 Z2517 113),(R (R Z7431 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4071,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1299 93),(R Z4982 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2050 56),(R (R Z6337 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 Z2846 56),(R Z7607 u54 54),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z550,(R Z4224 u103 103),Z550,Z550⟩,⟨(R u84 Z1441 84),(R Z5139 u102 102),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2218,(R Z6864 u54 54),Z2218,Z2218⟩,⟨(R u127 Z3254 127),Z7738,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4631 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5537,Z1736,Z1736⟩,⟨(R u109 Z2356 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3859,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1158,(R Z4851 u103 103),Z1158,Z1158⟩,⟨Z1865,Z5711,Z1865,Z1865⟩,⟨(R u113 Z2555 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z4094,Z459,Z459⟩,⟨Z1344,Z5007,Z1344,Z1344⟩,⟨Z2136,(R Z6726 u54 54),Z2136,Z2136⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7646,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z573,Z4394,Z573,Z573⟩,⟨(R u93 Z1484 93),(R Z5167 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2240,(R (R Z6940 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3333,(R Z7758 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3653,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z970 84),Z4745,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1812 u103 103),Z5587,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2435,(R Z7372 u54 54),Z2435,Z2435⟩⟩,⟨⟨Z334,Z3975,Z334,Z334⟩,⟨Z1195,Z4884,Z1195,Z1195⟩,⟨(R Z1948 u54 54),(R Z5761 u103 103),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2604 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z499,Z4147,Z499,Z499⟩,⟨Z1374,Z5061,Z1374,Z1374⟩,⟨Z2165,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2165,Z2165⟩,⟨(R u127 Z3037 127),(R Z7684 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z605,Z4444,Z605,Z605⟩,⟨(R u29 Z1555 29),Z5241,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u60 Z2259 60),(R (R Z7070 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3418,(R Z7786 u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3496,(R Z7822 u64 64),(R u65 Z32 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4531,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5279 u102 102),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2298 45),Z7176,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3716,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1034 84),Z4777,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1833,(R Z5625 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2505 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4024,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u84 Z1244 84),Z4966,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2037,(R (R Z6306 u16 16) u80 80),Z2037,Z2037⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7521 u64 64),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z531,Z4206,Z531,Z531⟩,⟨Z1413,(R Z5118 u102 102),Z1413,Z1413⟩,⟨Z2198,Z6849,Z2198,Z2198⟩,⟨(R (R u60 Z3077 60) u64 64),Z7715,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,(R (R Z7847 u54 54) u64 64),(R u65 Z67 65)⟩,⟨(R Z772 u80 80),(R (R Z4592 u102 102) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5521,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7258,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z262,Z3763,Z262,Z262⟩,⟨(R u22 Z1096 22),Z4831,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1853,(R (R Z5672 u102 102) u103 103),Z1853,Z1853⟩,⟨(R u113 Z2521 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4078,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1311,Z4986,Z1311,Z1311⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6534,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),(R Z7624 u54 54),(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨Z557,Z4232,Z557,Z557⟩,⟨(R u84 Z1447 84),Z5143,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2223,(R Z6873 u64 64),Z2223,Z2223⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7742,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z923 84),Z4656,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1760 u102 102),Z5545,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u45 Z2383 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z308,Z3866,Z308,Z308⟩,⟨Z1170,(R Z4859 u102 102),Z1170,Z1170⟩,⟨Z1869,(R Z5719 u102 102),Z1869,Z1869⟩,⟨Z2575,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z475,Z4102,Z475,Z475⟩,⟨Z1352,(R (R Z5021 u102 102) u103 103),Z1352,Z1352⟩,⟨Z2151,(R (R Z6764 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u62 Z2965 62),(R Z7655 u54 54),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z580,Z4402,Z580,Z580⟩,⟨(R u93 Z1489 93),Z5222,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2244,(R Z6987 u54 54),Z2244,Z2244⟩,⟨Z3341,Z7769,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3674,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1017 84),Z4755,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1817 u103 103),Z5591,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7387 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z348 u103 103),Z3980,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1199,Z4908,Z1199,Z1199⟩,⟨Z1983,Z5769,Z1983,Z1983⟩,⟨(R u113 Z2614 113),(R (R (R Z7469 u16 16) u54 54) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z503,(R Z4155 u102 102),Z503,Z503⟩,⟨Z1383,(R Z5065 u103 103),Z1383,Z1383⟩,⟨Z2172,Z6822,Z2172,Z2172⟩,⟨(R u127 Z3044 127),(R Z7692 u54 54),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4452,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5249 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2270,(R (R Z7075 u16 16) u80 80),Z2270,Z2270⟩,⟨Z3434,(R Z7798 u54 54),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35989 ok35989)
