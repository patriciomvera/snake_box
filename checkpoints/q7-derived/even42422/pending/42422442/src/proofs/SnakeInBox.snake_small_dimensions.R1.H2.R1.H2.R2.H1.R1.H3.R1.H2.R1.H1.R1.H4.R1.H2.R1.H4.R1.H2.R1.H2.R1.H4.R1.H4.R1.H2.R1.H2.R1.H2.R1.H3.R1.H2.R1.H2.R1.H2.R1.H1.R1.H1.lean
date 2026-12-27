import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s38443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 1044916484390387732) (lf 57349)) (node (lf 10478164998020038606868) (lf 963877535526600768) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 6715425585324827770924) (lf 4228309039) (lf 4228309039)) (node (lf 12987084341976450695248) (lf 1269808) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1188963496369373188) (lf 3195205) (lf 13153894448) (lf 1188963496369373188)) (node (lf 15637880997) (lf 11543904300) (lf 15637880997) (lf 15637880997)) (node (lf 13490512007) (lf 7527172400960118521908) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 108862053597232) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448981879698046982) (lf 3277173) (lf 91264834207782) (lf 9961448981879698046982)) (node (lf 62126769446959) (lf 7895990173451506008088) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966907023) (lf 131955757547606) (lf 14966907023) (lf 14966907023)) (node (lf 16175194287) (lf 134150821412944) (lf 16175194287) (lf 16175194287))) (node (node (lf 7822230220957885309074) (lf 783715955829489692) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405158271937331224) (lf 7822284264148849655836) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 14430150809) (lf 828747553117241358) (lf 14430150809) (lf 14430150809)) (node (lf 16577896633) (lf 9003074032256896827400) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1335435) (lf 3522847) (lf 7231862349700968775702) (lf 1335435)) (node (lf 999903581552459926) (lf 13691543628) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 96718788228421268288241712) (lf 7822320301741961707564) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942147) (lf 16846274670) (lf 942147) (lf 942147))) (node (node (lf 110511187370117) (lf 3539277) (lf 108864805060676) (lf 110511187370117)) (node (lf 15771984011) (lf 1080963975791640630) (lf 15771984011) (lf 15771984011)) (node (lf 12101424440460528091144) (lf 7896071254737473241142) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13282160193960349040712) (lf 1130511270958104632) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911367) (lf 3539327) (lf 1062977062656868400) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 7822284261949826400280) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 85221278613512) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186161) (lf 1130538762373087342) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 118207768879251) (lf 900809546275553310) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515701) (lf 123155772080156) (lf 1515701) (lf 1515701)) (node (lf 761931) (lf 698140415546802196) (lf 761931) (lf 761931)) (node (lf 1153056760913526968) (lf 6051198666989325418510) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 9463472261) (lf 3522861) (lf 8707745990788493377558) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 702645114417414168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 680003) (lf 7527091332868290822190) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1062939682415673380) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3359067) (lf 16375513168) (lf 1155085)) (node (lf 130303739076749) (lf 14228258900) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679563) (lf 7527172407557188288576) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 1044942876092203076) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 112159850332195) (lf 1062950674377605176) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 131951596797976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916741) (lf 16845471756) (lf 14295916741) (lf 14295916741)) (node (lf 1990771) (lf 107761266884616) (lf 1990771) (lf 1990771))) (node (node (lf 7896026202252887867526) (lf 1080958479508570156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 8855247890182446678046) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 1044920335634071572) (lf 1728667) (lf 1728667)) (node (lf 17248952513) (lf 9445480641351349747726) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617368583) (lf 3309881) (lf 107763145932836) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 774706006990356510) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853765) (lf 112161863598126) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 137999850012710) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293082253) (lf 3211625) (lf 7305658340891777351716) (lf 95118293082253)) (node (lf 91276186993368266130636814) (lf 7379409281792660979736) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827885064449117683724) (lf 117661166649416) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307497500845) (lf 1062958374113345606) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190675) (lf 810731500307120152) (lf 9076843028238220197958) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 7084333436405832597532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12617996332616565440534) (lf 1130533258238197772) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443416757) (lf 8707691939896383438856) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416393367) (lf 13087653934) (lf 12416393367) (lf 12416393367)) (node (lf 4362575917) (lf 7822338308443889827870) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 1130511268676403222) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 135249863294996) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3522841) (lf 101165136543766) (lf 155659)) (node (lf 846763051944411276) (lf 13087801408) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516143) (lf 7822230229749414133804) (lf 516143) (lf 516143)) (node (lf 1585337444088922192) (lf 13153894427) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 1188989885655097350) (lf 3162439) (lf 15838576688) (lf 1188989885655097350)) (node (lf 127555698213028) (lf 918829991159496750) (lf 127555698213028) (lf 127555698213028)) (node (lf 1646665) (lf 7822338320538517733428) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 127553751547952) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365067) (lf 3252619) (lf 882796791798988838) (lf 87420906365067)) (node (lf 1369155863667154988) (lf 7084360455804573614104) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 122059348295822) (lf 698139315229851656) (lf 122059348295822) (lf 122059348295822)) (node (lf 1974385) (lf 140747891277904) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 864776894858919964) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 7527172387765978988572) (lf 101717107974297) (lf 101717107974297)) (node (lf 1761433) (lf 891797947900542990) (lf 1761433) (lf 1761433)) (node (lf 2023657) (lf 90169349013516) (lf 2023657) (lf 2023657)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 9076536757075279380502) (lf 7158066364012550996100)) (node (lf 319523) (lf 14227767363) (lf 319523) (lf 319523)) (node (lf 11806492703664571351088) (lf 112161729380396) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1990885) (lf 17181139072) (lf 1990885) (lf 1990885))) (node (node (lf 13490069641) (lf 3342673) (lf 130855037943876) (lf 13490069641)) (node (lf 26941055131661) (lf 954868683783176256) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 109963377180726) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145191) (lf 138001057972280) (lf 16175145191) (lf 16175145191))) (node (node (lf 6420178585566483398790) (lf 89620667826204) (lf 1153052355081388080) (lf 6420178585566483398790)) (node (lf 31339638464533) (lf 7896107267041817853976) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 1062934733338279944) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 1153059509825962102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100615582834823) (lf 10603749406) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526425) (lf 7084324430306089467934) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 1130493676355878932) (lf 679963) (lf 679963)) (node (lf 1720445434319454302) (lf 9529851918) (lf 1720445434319454302) (lf 1720445434319454302)))) (node (node (node (lf 10000375941) (lf 3211569) (lf 1062931982679932950) (lf 10000375941)) (node (lf 15369347237) (lf 10201727000) (lf 15369347237) (lf 15369347237)) (node (lf 1728707) (lf 7379562416274619760686) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1098968479434702884) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217674757) (lf 3539291) (lf 130857453863016) (lf 42334217674757)) (node (lf 1062944631225090188) (lf 16107307120) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 112163071557696) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1071964473856475204) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 117660831580246) (lf 8560181070686570725444) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 7084261378811794538524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832804037) (lf 85221546786828) (lf 14832804037) (lf 14832804037)) (node (lf 16443662547) (lf 129751499767816) (lf 16443662547) (lf 16443662547))) (node (node (lf 13745439023113) (lf 13087637548) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 7527091324072197799966) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1130534358286712852) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 1071934784022380558) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 129753378816036) (lf 4765048839)) (node (lf 12282290311) (lf 918821195066474526) (lf 12282290311) (lf 12282290311)) (node (lf 8412670172896167502018) (lf 8265105211006091182126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 1130533259983028262) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093893) (lf 3342697) (lf 891802890870849572) (lf 112710479093893)) (node (lf 96218744414351) (lf 6420241640352802766872) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 8855392030659290234956) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218401956012) (lf 1098987171132375110) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117110136283283) (lf 864780748853870616) (lf 1108013059601662032) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 95667980976156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134471) (lf 1130537656284774412) (lf 14430134471) (lf 14430134471)) (node (lf 7986798679) (lf 9445615746041636225032) (lf 7986798679) (lf 7986798679))) (node (node (lf 828746454143238280) (lf 12080930868) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094009373) (lf 116558836432926) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 137998776270870) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 882786895388868628) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 127553416003606) (lf 1204357)) (node (lf 8117414155484147122316) (lf 13423108168) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575583) (lf 7527091331768779194412) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 13288824902) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110510650499207) (lf 3293511) (lf 17180917808) (lf 110510650499207)) (node (lf 127555698196616) (lf 819754097892048948) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729796874311) (lf 116560312827956) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 130852286480432) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387271) (lf 3219847) (lf 1153022668266995760) (lf 96216999387271)) (node (lf 7717953587) (lf 98966247473176) (lf 7717953587) (lf 7717953587)) (node (lf 1071978770662473870) (lf 738675560167014408) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 70926084202601) (lf 1130534363923857512) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 47830836387863) (lf 963856087936163868) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526455) (lf 8855355975473992138780) (lf 12953526455) (lf 12953526455)) (node (lf 14295834777) (lf 1044920335231418382) (lf 14295834777) (lf 14295834777)) (node (lf 17248985273) (lf 9395896332) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 1062931982679670806) (lf 2483101701)) (node (lf 1368227) (lf 14362001475) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 123156845821996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 90170355744804) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3424597) (lf 13288210502) (lf 1006739467)) (node (lf 59926403915789) (lf 954873081829687368) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 8855392018564662329398) (lf 15638012101) (lf 15638012101)) (node (lf 16175145189) (lf 1130534360702631992) (lf 16175145189) (lf 16175145189))) (node (node (lf 79724123619464) (lf 94567664214060) (lf 882806687403638840) (lf 79724123619464)) (node (lf 93089501971846011145191444) (lf 7896125281440327368728) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 1107970729612066824) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419363565) (lf 666607517010395144) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118209782145171) (lf 810742501865848876) (lf 118209782145171) (lf 118209782145171)) (node (lf 499739) (lf 6715398556030482104350) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 137998641790996) (lf 1810635) (lf 1810635)) (node (lf 1720439936224313406) (lf 135249460641806) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 1153003976569520150) (lf 13221666949)) (node (lf 99517413499013) (lf 810733704497758236) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412128261) (lf 8855301942174068244526) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 91269867372582) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743115) (lf 3473761) (lf 130857722298476) (lf 95117487743115)) (node (lf 1433647) (lf 7084252369413516525592) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 117660629778496) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 1107993270875504708) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 46731190509587) (lf 1335440) (lf 1107993268392165444) (lf 46731190509587)) (node (lf 65424767508531) (lf 8855148809891132719132) (lf 65424767508531) (lf 65424767508531)) (node (lf 16443416725) (lf 882790748511567884) (lf 16443416725) (lf 16443416725)) (node (lf 1675403390463279156) (lf 8707610875103090622472) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1261021641035644936) (lf 900827139535339566) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1466523) (lf 7527136360068471586846) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 16845553686) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 9932505108) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 140748495257636) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 783720902826508332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 131953073193006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1130537658029604902) (lf 7449944167) (lf 7449944167))) (node (node (lf 7526974222789667537028) (lf 3162479) (lf 1107975676205858852) (lf 7526974222789667537028)) (node (lf 855780147877691534) (lf 7527046284777389129752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 990904631520952460) (lf 123158993305676) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584210991) (lf 1153030366660919366) (lf 7584210991) (lf 7584210991))) (node (node (lf 99516071190661) (lf 963853888912908312) (lf 9003074085033454960744) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 7896017197248293535772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430036119) (lf 1130485979371716622) (lf 14430036119) (lf 14430036119)) (node (lf 16577880247) (lf 9445624753240890982408) (lf 16577880247) (lf 16577880247))) (node (node (lf 221203) (lf 878307492667850806) (lf 221203) (lf 221203)) (node (lf 12685058221) (lf 123155906297886) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 1071941933532561430) (lf 778271) (lf 778271)) (node (lf 3195149) (lf 828743700665794580) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 140747555733526) (lf 1204359)) (node (lf 10551960982613777399822) (lf 954875284275494988) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864796144030826654) (lf 7896071249239915102252) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 827459) (lf 15570526312) (lf 827459) (lf 827459))) (node (node (lf 84122371432581) (lf 3293515) (lf 127555697705016) (lf 84122371432581)) (node (lf 11611234443) (lf 12080775220) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 131953475846196) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 135250333057072) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745239183) (lf 3408255) (lf 108857020432432) (lf 11745239183)) (node (lf 16308936883) (lf 8855256894083166552088) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192777) (lf 828747552714588168) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 1130534364192292972) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832447049751) (lf 878297595452440606) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 116558702215196) (lf 12953526453) (lf 12953526453)) (node (lf 1646745) (lf 1130534357884059662) (lf 1646745) (lf 1646745)) (node (lf 2105577) (lf 738667307924226060) (lf 2105577) (lf 2105577)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 828744800177422358) (lf 4630618117)) (node (lf 29140078338053) (lf 15033983072) (lf 29140078338053) (lf 29140078338053)) (node (lf 140750441906360) (lf 7896017207143898185774) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925315) (lf 882795697320525860) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3408215) (lf 140750776959046) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 954875280852942924) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 117659958689846) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 1130512371275055172) (lf 16175145161) (lf 16175145161))) (node (node (lf 1204243) (lf 98966986424372) (lf 9445615772429915291704) (lf 1204243)) (node (lf 101716973625493) (lf 8265105198911463276568) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 698139315498287116) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507124990184) (lf 7305586267904576503816) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118209782145159) (lf 900814494413422636) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 95668115193886) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 891797948303196180) (lf 1827019) (lf 1827019)) (node (lf 8657838145) (lf 6789140487533087719438) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 9445777883324803252246) (lf 1543577607)) (node (lf 1368103) (lf 918820095554846748) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 8855337970971087274030) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 1130511269750145062) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835723) (lf 3162467) (lf 135256305746036) (lf 112711552835723)) (node (lf 61026184060943) (lf 6420178589958019465240) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 112163608428616) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 108862053679174) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465157) (lf 702645109250031640) (lf 1062958370958999622) (lf 29139004465157)) (node (lf 65424633258023) (lf 7379472334386467536924) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002017000365523092) (lf 85221547048972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662549) (lf 7231952413996934955016) (lf 16443662549) (lf 16443662549))) (node (node (lf 84122774184073) (lf 1080971124630487086) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056347) (lf 7527172388865490616350) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 85222217875478) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 9932767252) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 130853024677926) (lf 11208417415)) (node (lf 12416508041) (lf 900814493138354220) (lf 12416508041) (lf 12416508041)) (node (lf 12027736542807803314182) (lf 7822284277342989189172) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 101165472088112) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046286980976582788) (lf 3342703) (lf 8560181053094384680996) (lf 7527046286980976582788)) (node (lf 1071961176664227982) (lf 6715398552731947221016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062970472097415308) (lf 8855446078252865290324) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194347) (lf 129752774836304) (lf 16175194347) (lf 16175194347))) (node (node (lf 117110136348821) (lf 13087473688) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813337) (lf 7896026204447548293148) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 747682759824424974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 8707908112678497615880) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269899) (lf 12214362166) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 7822203208151649861676) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 16845668388) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 9445615752638705991700) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 1098959680724140052) (lf 90117)) (node (lf 10478164998020038606860) (lf 1080969474624847936) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 7084360466799689891884) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 2056240) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9740205143286557491204) (lf 3227973) (lf 13288128560) (lf 9740205143286557491204)) (node (lf 15637717129) (lf 819750799357165614) (lf 15637717129) (lf 15637717129)) (node (lf 15503909063) (lf 7822320306140008218676) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 138001997414448) (lf 6912794663) (lf 6912794663))) (node (node (lf 1215988393071165446) (lf 3309941) (lf 1107976775717486630) (lf 1215988393071165446)) (node (lf 62126769446957) (lf 8264925054926368129048) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040648847) (lf 131956428636256) (lf 16040648847) (lf 16040648847)) (node (lf 16040943791) (lf 138005084799056) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822230218758660702340) (lf 878297595318222876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405158271937314840) (lf 7896071240443822080028) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 15101255881) (lf 1130504671069667342) (lf 15101255881) (lf 15101255881)) (node (lf 17249001705) (lf 9445795890026731372552) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1597579) (lf 3178789) (lf 7305649325995941199894) (lf 1597579)) (node (lf 999903581552459918) (lf 13690830915) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806492703664705601592) (lf 7896107278036934131756) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106994141370981130044981282) (lf 16846323828) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490004101) (lf 3178833) (lf 13153992772) (lf 13490004101)) (node (lf 8633859947400709554314) (lf 12214992950) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101532526851584983048) (lf 8855301946572114755638) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1621353597059760200) (lf 891813891691561016) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671480967) (lf 3277185) (lf 1071984262045827120) (lf 10671480967)) (node (lf 1482805) (lf 8855301930079440338968) (lf 1482805) (lf 1482805)) (node (lf 102158438002440724053245970) (lf 137997836746760) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722499121) (lf 1153052356893474926) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87421443301511) (lf 954849988058832926) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416622745) (lf 131951865233436) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 10403086356) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 6051207674188580175886) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 891795194960723990) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 774702708455473176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 7822239238048180518958) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1130533259848810532) (lf 1876069) (lf 1876069))) (node (node (lf 24740957888523) (lf 3391835) (lf 16509747280) (lf 24740957888523)) (node (lf 130304812884109) (lf 1080981567977685078) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 8855337980866691924032) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1130531062973005892) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 112163273441356) (lf 1098979471933440056) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 6346391615862070296604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916693) (lf 738675560435449868) (lf 14295916693) (lf 14295916693)) (node (lf 7986913395) (lf 108860778528776) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551489900678) (lf 11543085091) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548443) (lf 98966650126366) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 1130531059751780372) (lf 2056395) (lf 2056395)) (node (lf 17248821441) (lf 78070694674446) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 108862657576996) (lf 4764852231)) (node (lf 12282355879) (lf 783713206245113886) (lf 12282355879) (lf 12282355879)) (node (lf 125907571875973) (lf 7896161322331974303790) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 1044926383417786406) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479126669) (lf 3228009) (lf 8560036937906308562980) (lf 112710479126669)) (node (lf 91277957943850287122169894) (lf 7895918115857467949080) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 123158724870216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994218402152652) (lf 1130533262130511942) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117108257235091) (lf 819744752580083736) (lf 9445777909713082318918) (lf 117108257235091)) (node (lf 93696104730988573316399126) (lf 7527055294175667142684) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104422856248672278) (lf 1071941932861472780) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1103514964915290292) (lf 8560172030501967134728) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268876937) (lf 819754099167117364) (lf 10268876937) (lf 10268876937)) (node (lf 4362575901) (lf 8855355976573503766558) (lf 4362575901) (lf 4362575901)) (node (lf 1008927826794610844) (lf 891797948437413910) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3383707) (lf 140747421515796) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 107762206408726) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 918844280247222307) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516127) (lf 8855247897879028072492) (lf 516127) (lf 516127)) (node (lf 1585337444088905808) (lf 13154607172) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 1188989885655097348) (lf 3211591) (lf 15972810800) (lf 1188989885655097348)) (node (lf 127554490237064) (lf 954858788178526254) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535120453701) (lf 112162266251316) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 138004279394352) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387275) (lf 3277175) (lf 1071947978161913894) (lf 96216999387275)) (node (lf 1466419) (lf 7379508360984463310872) (lf 1466419) (lf 1466419)) (node (lf 130855441318030) (lf 698140414741495816) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856946281) (lf 1062977065811017832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 17044108140563) (lf 878307490923020316) (lf 17044108140563) (lf 17044108140563)) (node (lf 12416639157) (lf 7822320292945868685340) (lf 12416639157) (lf 12416639157)) (node (lf 1843413) (lf 1130512367651176462) (lf 1843413) (lf 1843413)) (node (lf 16577798329) (lf 9395634188) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1089541) (lf 3309861) (lf 747680004737122326) (lf 1089541)) (node (lf 352291) (lf 14228676692) (lf 352291) (lf 352291)) (node (lf 141300197744825) (lf 7896161321232462676012) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 17181925504) (lf 1876163) (lf 1876163))) (node (node (lf 13490135177) (lf 3195219) (lf 134153572876356) (lf 13490135177)) (node (lf 26941055082509) (lf 1080969473349779520) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 8855355989767643299894) (lf 15638012103) (lf 15638012103)) (node (lf 16175145191) (lf 1130531062167699512) (lf 16175145191) (lf 16175145191))) (node (node (lf 79724190736521) (lf 85771571191836) (lf 1153055653616320560) (lf 79724190736521)) (node (lf 64325255864357) (lf 8855337958876459368472) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 1130533257969762312) (lf 16309215443) (lf 16309215443)) (node (lf 70926083956785) (lf 8707502788712033533960) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 118209782161559) (lf 13087522846) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515673) (lf 7379472335485979164702) (lf 1515673) (lf 1515673)) (node (lf 12765570287955020955674) (lf 747682760227078164) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1720445434319454270) (lf 9530114062) (lf 1720445434319454270) (lf 1720445434319454270)))) (node (node (node (lf 11074117765) (lf 3244337) (lf 1071939182068891670) (lf 11074117765)) (node (lf 12148056197) (lf 711654512695427100) (lf 12148056197) (lf 12148056197)) (node (lf 1613893) (lf 7822284274044454305838) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1130537657895387172) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 3318163) (lf 134155988795496) (lf 42334217805837)) (node (lf 1062952877763674252) (lf 5829873772398985314328) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388921925) (lf 8855392024062220468288) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 1130534361507938372) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 131952335257712) (lf 9076689904751377694788) (lf 1220629)) (node (lf 9002857885867424645268) (lf 7526983236581629083676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832803989) (lf 137998104920076) (lf 14832803989) (lf 14832803989)) (node (lf 16577880275) (lf 135249057988616) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301653) (lf 819750800632234030) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564827) (lf 8264961087021922041886) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 1130537656821645332) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 8707908115977032499214) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 130852890460196) (lf 9597689991)) (node (lf 15503646887) (lf 954849992085504030) (lf 15503646887) (lf 15503646887)) (node (lf 7822338331541218279556) (lf 8855401021365870575662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 1071947981182058534) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 3195245) (lf 1044925280483147812) (lf 112711552835717)) (node (lf 131403384971407) (lf 6715389545532692463640) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 116561923440716) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 1130537660177088582) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 86321931657349) (lf 878307490654584856) (lf 1153049056546455632) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 7084360458003596869660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134423) (lf 1107970729880502284) (lf 14430134423) (lf 14430134423)) (node (lf 7986667575) (lf 8560181037701221892104) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 12080144436) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 8265105202209998159902) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 1044920335768289302) (lf 6510338079) (lf 6510338079)) (node (lf 3260681) (lf 1153002877057630228) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 129752439291926) (lf 1335429)) (node (lf 1302559) (lf 13422362691) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 7896026213243641315372) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 16845946950) (lf 843877) (lf 843877))) (node (node (lf 10268778631) (lf 3342663) (lf 107764488110136) (lf 10268778631)) (node (lf 1400875) (lf 900818891184865332) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 8855401024664405458996) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 138004682096688) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956871) (lf 3416479) (lf 891820483057057840) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 7084369463003828371480) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395977) (lf 747682759421771784) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 1099005862830047336) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47832447000599) (lf 10940022812) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 112160655638556) (lf 12416639129) (lf 12416639129)) (node (lf 1745049) (lf 1130531059349127182) (lf 1745049) (lf 1745049)) (node (lf 2007273) (lf 129751768203276) (lf 2007273) (lf 2007273)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 1107967979624464406) (lf 4630585349)) (node (lf 1400995) (lf 14362894422) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 131952938975276) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 137999715532836) (lf 1892547) (lf 1892547))) (node (node (lf 5033287691) (lf 3473749) (lf 127556637229126) (lf 5033287691)) (node (lf 90671650296583557193433100) (lf 1008916277358231624) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490495625) (lf 116560447045686) (lf 13490495625) (lf 13490495625)) (node (lf 1908965) (lf 1130537659237564472) (lf 1908965) (lf 1908965))) (node (node (lf 9731948684) (lf 107213927612460) (lf 8560172056890246201400) (lf 9731948684)) (node (lf 93091568025198314593337364) (lf 112160387203096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 1130538755527983112) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 8559955857719852957704) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615985488007) (lf 810742495423397932) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 7527055295275178770462) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 1130504671472320532) (lf 2056413) (lf 2056413)) (node (lf 2105473) (lf 140747018862606) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 8707908120375079010326) (lf 13221798021)) (node (lf 125906229502117) (lf 819740903752515612) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 105564793733166) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 137999849750566) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787531) (lf 3490145) (lf 135255768875116) (lf 112709673787531)) (node (lf 26941189349415) (lf 7379400274593406222360) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132727140421) (lf 123158187999296) (lf 51132727140421) (lf 51132727140421)) (node (lf 13429734148748914294828) (lf 1130538759554515012) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 29139004497941) (lf 1179715) (lf 1153029265336959044) (lf 29139004497941)) (node (lf 31339772698647) (lf 86871887822876) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 1130511268005314572) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675403390463148084) (lf 882780298319101960) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 1261038683667218452) (lf 918841538044854318) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 2056371) (lf 7896071241543333707806) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 738675561106538518) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 101165002326036) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 11140464678) (lf 10134610055)) (node (lf 12416508069) (lf 810742500590780460) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 8855256909476329340980) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1107976778201088038) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046280383705464964) (lf 3244399) (lf 1153011673150652452) (lf 7527046280383705464964)) (node (lf 1071961176664260774) (lf 7822194189957278826520) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062962225558880396) (lf 131955086458956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449960495) (lf 1153059506604736582) (lf 7449960495) (lf 7449960495))) (node (node (lf 117110136316053) (lf 1080953530968047640) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 8855247889082935050268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577650839) (lf 10403037198) (lf 16577650839) (lf 16577650839)) (node (lf 16577781975) (lf 1062924286098538504) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286299) (lf 900819991971561526) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 131951999451166) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 1130534358420930582) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 7305793440084505690132) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 6125057705276382412822) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 1008918477656555596) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 16846225512) (lf 876647) (lf 876647))) (node (node (lf 9731907717) (lf 3375437) (lf 129754720993336) (lf 9731907717)) (node (lf 15772000427) (lf 900819990696493110) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 7379562420672666271798) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 138005219033136) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3441023) (lf 127550328799280) (lf 96217938911371)) (node (lf 12282388627) (lf 100065759117336) (lf 12282388627) (lf 12282388627)) (node (lf 1513271052884082760) (lf 882790748243132424) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129722695761) (lf 1130537662727225452) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84023517546404981246148614) (lf 819744752982736926) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288703129) (lf 8855401011470265925660) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008923978503880856) (lf 1098963530759962638) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17248886969) (lf 738667310071709708) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 8560117995003019984918) (lf 2483200005)) (node (lf 55528894341157) (lf 16107462768) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 98967723868206) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 891802896575283236) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3424599) (lf 15570108496) (lf 11476787339)) (node (lf 130303739125925) (lf 1080976070419546188) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181279307) (lf 8855446061760190873654) (lf 7181279307) (lf 7181279307)) (node (lf 1908937) (lf 107757508788251) (lf 1908937) (lf 1908937))) (node (node (lf 1543675923) (lf 100066498052150) (lf 891813886658396216) (lf 1543675923)) (node (lf 134702591025317) (lf 117657945423896) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879316) (lf 1130484879725854732) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140753663541484) (lf 675614716265152520) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 6715326495144419672198) (lf 900827139401121836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11584834534455200006170) (lf 6715425577628246376478) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 1130512368053829652) (lf 2056415) (lf 2056415)) (node (lf 70926084087873) (lf 7305649321597894688782) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2617319431) (lf 3178809) (lf 91270471270436) (lf 2617319431)) (node (lf 10846928735012479320070) (lf 954848892573876252) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747322053) (lf 109962840309806) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 891803996086911014) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321394720901) (lf 3228003) (lf 140753863966836) (lf 86321394720901)) (node (lf 25841409253391) (lf 6641539518842936737816) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 8855392028460266979400) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 138001997496390) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46731190509573) (lf 774708756306296856) (lf 1107994367903793222) (lf 46731190509573)) (node (lf 65424633258007) (lf 7527046286976412385308) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 137998105182220) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 7305739390291907379208) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094462613) (lf 11677319203) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150015983770) (lf 7896107270340352737310) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 137998776008726) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 127553281785876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 135251071254566) (lf 13355901063)) (node (lf 15637880999) (lf 918828891647868972) (lf 15637880999) (lf 15637880999)) (node (lf 98531217821732469624815622) (lf 7896071253637961613364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 138001057775664) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 3375473) (lf 9076689887159191650340) (lf 1171471)) (node (lf 8781505959233624260750) (lf 7084333434206809341976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681671) (lf 123159530176596) (lf 16040681671) (lf 16040681671)) (node (lf 132507192090799) (lf 138004547862608) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283269) (lf 711654507528044572) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558553) (lf 100066027552796) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101255893) (lf 1130494775464869902) (lf 15101255893) (lf 15101255893)) (node (lf 17249001717) (lf 9076842994153359736840) (lf 17249001717) (lf 17249001717))) (node (node (lf 1286173) (lf 13087719478) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 11141341222) (lf 1826975) (lf 1826975)) (node (lf 3293455) (lf 891794095449096212) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 90119) (lf 3408153) (lf 8707908119275567382548) (lf 90119)) (node (lf 85837127663780156267462668) (lf 12886237248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516151) (lf 7379508371979579588652) (lf 516151) (lf 516151)) (node (lf 1585337444088922204) (lf 12349300792) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 1188989884648439812) (lf 3293509) (lf 655408) (lf 1188989884648439812)) (node (lf 15637880969) (lf 864786795630952494) (lf 15637880969) (lf 15637880969)) (node (lf 14430036103) (lf 7896107282434980642868) (lf 14430036103) (lf 14430036103)) (node (lf 16040927463) (lf 10402529328) (lf 16040927463) (lf 16040927463))) (node (node (lf 1215997189164187654) (lf 3342709) (lf 1153012772662280230) (lf 1215997189164187654)) (node (lf 1369155862660497452) (lf 95667712540696) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16040845455) (lf 698134917183275016) (lf 16040845455) (lf 16040845455)) (node (lf 16040911023) (lf 135250333057104) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230220957683957892) (lf 810737553593761820) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 8855301932278463594524) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843415) (lf 882790748645785614) (lf 1843415) (lf 1843415)) (node (lf 2105591) (lf 81373255860236) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335443) (lf 3195173) (lf 8560027923010472411158) (lf 1335443)) (node (lf 8191210140077751713934) (lf 13691805772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705601584) (lf 109962706092076) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1892581) (lf 16510050422) (lf 1892581) (lf 1892581))) (node (node (lf 10268844169) (lf 3244369) (lf 127556503011396) (lf 10268844169)) (node (lf 1417261) (lf 900825488254632000) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 105565330604086) (lf 13490512069) (lf 13490512069)) (node (lf 1621357445551800392) (lf 1130512370469748792) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 11745222791) (lf 89620399390744) (lf 1071986461069115440) (lf 11745222791)) (node (lf 31339638579237) (lf 105563317338136) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 1044920334828765192) (lf 14430150867) (lf 14430150867)) (node (lf 70926084153425) (lf 1153059509289091182) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 100615985504407) (lf 963857187447791646) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526425) (lf 6420241643651337650206) (lf 12953526425) (lf 12953526425)) (node (lf 778267) (lf 16845537300) (lf 778267) (lf 778267)) (node (lf 2056427) (lf 90169483231246) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 8560181045397803286550) (lf 11074084997)) (node (lf 12148121765) (lf 810731505474502680) (lf 12148121765) (lf 12148121765)) (node (lf 1630403) (lf 8264961095818015064110) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1071946881670430756) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143932939) (lf 3440987) (lf 17180917840) (lf 42333143932939)) (node (lf 846771849111306380) (lf 14362476630) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1925323) (lf 109964048269376) (lf 1925323) (lf 1925323)) (node (lf 16040943819) (lf 1062957274601717828) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 116561319952468) (lf 1153022668267192376) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 6641539521041959993372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 1130493675819008012) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896979) (lf 9127460872) (lf 7986896979) (lf 7986896979))) (node (node (lf 7896026205551422750854) (lf 11544059948) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056381) (lf 7084369466302363254814) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 1130533258775068692) (lf 1663131) (lf 1663131)) (node (lf 141303419248833) (lf 1152999578522746894) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 11006509092) (lf 2617434119)) (node (lf 11745419399) (lf 864777999537930270) (lf 11745419399) (lf 11745419399)) (node (lf 125908377247941) (lf 8855392014166615818286) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1130531060959739942) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552868493) (lf 3260777) (lf 828752495148138532) (lf 112711552868493)) (node (lf 91277957943850287122169870) (lf 8264852997332330070040) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 131954818023496) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218402152620) (lf 1071965573368102982) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516339626131) (lf 819738699561877528) (lf 1062977062656868432) (lf 99516339626131)) (node (lf 101717107859607) (lf 7822203199355556839452) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248573974) (lf 1130534357749841932) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023543) (lf 8707745983091911983112) (lf 2023543) (lf 2023543))) (node (node (lf 12416393365) (lf 864790095440904244) (lf 12416393365) (lf 12416393365)) (node (lf 4094074925) (lf 112160789856286) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1130512368188047382) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 6125057704176870785044) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 108861718052886) (lf 1106053)) (node (lf 990895282651873428) (lf 918844288233209928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575607) (lf 98967589650476) (lf 12953575607) (lf 12953575607)) (node (lf 17248821471) (lf 16845930564) (lf 17248821471) (lf 17248821471))) (node (node (lf 84122371432583) (lf 3227975) (lf 16375513136) (lf 84122371432583)) (node (lf 1044936279761125512) (lf 1080959577745129518) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259987013) (lf 7896161325630509187124) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 129752774836272) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956875) (lf 3449251) (lf 8707908129171172032550) (lf 9731956875)) (node (lf 3691421747) (lf 7896017195049270280216) (lf 3691421747) (lf 3691421747)) (node (lf 130856783528078) (lf 10402988040) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856946257) (lf 1130533264412213352) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 17044108140551) (lf 954852741669879836) (lf 17044108140551) (lf 17044108140551)) (node (lf 12953526455) (lf 109961632350236) (lf 12953526455) (lf 12953526455)) (node (lf 15101239449) (lf 85221681266702) (lf 15101239449) (lf 15101239449)) (node (lf 17248985321) (lf 101164465455116) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 872488965) (lf 3326245) (lf 747680006884605974) (lf 872488965)) (node (lf 417827) (lf 14362001443) (lf 417827) (lf 417827)) (node (lf 141300197728441) (lf 116559775957036) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 747687708499165220) (lf 1876131) (lf 1876131))) (node (node (lf 7379382255801213173892) (lf 3375445) (lf 135253084520516) (lf 7379382255801213173892)) (node (lf 59926672416805) (lf 12886081600) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512009) (lf 112162400469046) (lf 13490512009) (lf 13490512009)) (node (lf 1908967) (lf 1130533261190987832) (lf 1908967) (lf 1908967))) (node (node (lf 79724123619464) (lf 107212988088350) (lf 1153056753127964720) (lf 79724123619464)) (node (lf 64325255864341) (lf 109961363914776) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 1071941932593037320) (lf 14430134419) (lf 14430134419)) (node (lf 111225898279995991998988336) (lf 81372987424776) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 100615985488019) (lf 783720904101576748) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 8855211861385427648542) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 1130494775867523092) (lf 1827037) (lf 1827037)) (node (lf 1720445434319323198) (lf 129751902421006) (lf 1720445434319323198) (lf 1720445434319323198)))) (node (node (node (lf 13221601413) (lf 3309873) (lf 1098960780235767830) (lf 13221601413)) (node (lf 15369412773) (lf 774704907478728732) (lf 15369412773) (lf 15369412773)) (node (lf 46734412161093) (lf 7896071250339426730030) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 1107975678689460260) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797121270128132100) (lf 3375457) (lf 135255500439656) (lf 9887797121270128132100)) (node (lf 8707709974640019669132) (lf 6420169582758764707864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162635) (lf 116561118134336) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722466349) (lf 1098986071620747332) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 15944596496403) (lf 131954482741360) (lf 9445624786226239815748) (lf 15944596496403)) (node (lf 1499191) (lf 7822131141761518780444) (lf 1499191) (lf 1499191)) (node (lf 16443416773) (lf 828747552983023628) (lf 16443416773) (lf 16443416773)) (node (lf 9224480056519836713138) (lf 140746616209416) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759301641) (lf 864786796906020910) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 8855256897381701435422) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 1130538756333289492) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 675621313334919188) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 134151425392676) (lf 10134560903)) (node (lf 100617059360903) (lf 1080950781652107294) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 117659421818926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 1130534359494672422) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552966797) (lf 3244397) (lf 1062939679261065252) (lf 112711552966797)) (node (lf 105015105872015) (lf 7084324427007554584600) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629901) (lf 8855401037858544992332) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994217999302828) (lf 1107994370387132486) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 99516339658901) (lf 900809545872900120) (lf 1071986461069115472) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 7379508363183486566428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038151) (lf 1130538755796418572) (lf 14967038151) (lf 14967038151)) (node (lf 13798700558169410289718) (lf 8707754990291166740488) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 237595) (lf 864791194952532022) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 8855401012569777553438) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 1130531059885998102) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 7231952420594004721684) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 130851950936086) (lf 1597573)) (node (lf 10551960965571011592206) (lf 13423370312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 100067101294636) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 1269840) (lf 876645) (lf 876645))) (node (node (lf 110511187370119) (lf 3375433) (lf 108863999754296) (lf 110511187370119)) (node (lf 3154485291) (lf 918833289694380084) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 117659824472116) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 134150821412912) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938927759) (lf 3359103) (lf 107757508788272) (lf 96217938927759)) (node (lf 12282405043) (lf 7379517368183718068248) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 1130494775062216712) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913457) (lf 1130538761970434152) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 30238650327059) (lf 10469531676) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515703) (lf 7896161312436369653788) (lf 1515703) (lf 1515703)) (node (lf 1843401) (lf 1130533258372415502) (lf 1843401) (lf 1843401)) (node (lf 16443580601) (lf 135249326424076) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1409392645) (lf 3260711) (lf 1153003976569258006) (lf 1409392645)) (node (lf 1466531) (lf 15033720928) (lf 1466531) (lf 1466531)) (node (lf 140750441922748) (lf 7084360467899201519662) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 828752501791981604) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3539285) (lf 129755660517446) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 1080973871396290632) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595131529) (lf 8265105215404137693238) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 1130538758749208632) (lf 16175145161) (lf 16175145161))) (node (node (lf 9731948680) (lf 95668451541038) (lf 8707746009480191049784) (lf 9731948680)) (node (lf 99517816152213) (lf 8855392002071987912728) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 1153006725885853704) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 8707529810309797806088) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118208171532423) (lf 819749701120606252) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 7822203200455068467230) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 882790749048438804) (lf 1810587) (lf 1810587)) (node (lf 8657969249) (lf 6125057700878335901710) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1105927) (lf 3408183) (lf 8781695096670051434518) (lf 1105927)) (node (lf 125906229436549) (lf 864776900026302492) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 7822320302841473335342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 1130504672680280102) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049483) (lf 3514795) (lf 140753327095916) (lf 95118293049483)) (node (lf 26941189316623) (lf 7895909108658213191704) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 131954281152576) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 1153029267149291588) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46731190542357) (lf 1597584) (lf 8707908145663846449220) (lf 46731190542357)) (node (lf 65424767508519) (lf 6641602571436743295004) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 891797947766325260) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724904574675183108148) (lf 891787497708060680) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1261038683667218440) (lf 1080959575597105187) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1400987) (lf 8855301933377975222302) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 747682760361295894) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 107762072190996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11140726822) (lf 11208351879)) (node (lf 11208532105) (lf 819749699845537836) (lf 11208532105) (lf 11208532105)) (node (lf 56630687899719) (lf 100067638165556) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274567) (lf 1153012774474874918) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980976582794) (lf 3285391) (lf 7305739405685070168100) (lf 7527046286980976582794)) (node (lf 1071952929991475342) (lf 8855211858086892765208) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097464460) (lf 8855401042256591503444) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449927727) (lf 127553751547984) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516339626117) (lf 10939990040) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 98966515908636) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 16845488142) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 1107960283043332104) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302683) (lf 954863182198366262) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 6641611587432091074604) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 1130538756467507222) (lf 15101321375) (lf 15101321375)) (node (lf 3162383) (lf 8707745989688981749780) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 738672805482364950) (lf 1597575)) (node (lf 855771350710796430) (lf 1008918479804039244) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 70922862534705) (lf 105564659515436) (lf 70922862534705) (lf 70922862534705)) (node (lf 942183) (lf 15838961772) (lf 942183) (lf 942183))) (node (node (lf 110510650499205) (lf 3391821) (lf 135252279214136) (lf 110510650499205)) (node (lf 11745452171) (lf 918834389206007862) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 7527136373262611120182) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 140754333728816) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671480971) (lf 3473791) (lf 129749620490288) (lf 10671480971)) (node (lf 16308953267) (lf 7379562404179991855128) (lf 16308953267) (lf 16308953267)) (node (lf 1513271053890756680) (lf 1130511267736879112) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129722695729) (lf 1130537662861443182) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87421443301523) (lf 864777994370547742) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526453) (lf 117658213859356) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 1107970730014720014) (lf 778333) (lf 778333)) (node (lf 2105529) (lf 9445561705045130936332) (lf 2105529) (lf 2105529)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 882787995705966614) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 16107044931) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 581699) (lf 7084369475098456277038) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1130512369127571492) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3490135) (lf 15838576720) (lf 13624270987)) (node (lf 103915460010125) (lf 13691387980) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996939) (lf 123157516910646) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 107762542051396) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422724115) (lf 105564056191040) (lf 8560181064089500958776) (lf 3422724115)) (node (lf 103915996881045) (lf 8855446045267516456984) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308434414017740820) (lf 698140415009931276) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140753663541480) (lf 8559964864919107715080) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7895918115861830975622) (lf 918828892922937388) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 7527082316872943042590) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 85222083919892) (lf 1826971) (lf 1826971)) (node (lf 1729453182927241280) (lf 8560027918612425900046) (lf 1729453182927241280) (lf 1729453182927241280)))) (node (node (node (lf 4764803079) (lf 3211577) (lf 11006246948) (lf 4764803079)) (node (lf 10847144912193109418018) (lf 1080949682140479516) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 125907840344261) (lf 7822338317239982850094) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 1130512369261789222) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743109) (lf 3309923) (lf 140753998184566) (lf 95117487743109)) (node (lf 34637770711055) (lf 6715326495137909162008) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947140) (lf 116561655005256) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 1044943975603830854) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801187861) (lf 783709901133471768) (lf 1153030364848586822) (lf 46732801187861)) (node (lf 65424633159703) (lf 8855211860285916020764) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1044920335097200652) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547861) (lf 828737103596027912) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893333) (lf 11678277678) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 8855337962174994251806) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1130504671606538262) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 129752305074196) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 140748629475366) (lf 13356032135)) (node (lf 15637733513) (lf 954857688666898476) (lf 15637733513) (lf 15637733513)) (node (lf 14430052551) (lf 8855301945472603127860) (lf 14430052551) (lf 14430052551)) (node (lf 7449927719) (lf 107762541953072) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750411) (lf 3482023) (lf 8707908128071660404772) (lf 25840603750411)) (node (lf 35737416622125) (lf 7527055291976643887128) (lf 35737416622125) (lf 35737416622125)) (node (lf 13624729743) (lf 131955623329876) (lf 13624729743) (lf 13624729743)) (node (lf 16175194343) (lf 130852286480464) (lf 16175194343) (lf 16175194343))) (node (node (lf 6641530511650192507012) (lf 878288799225069596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 7379562406379015110684) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430150857) (lf 85221681004558) (lf 14430150857) (lf 14430150857)) (node (lf 16577896681) (lf 9445777875628221857800) (lf 16577896681) (lf 16577896681))) (node (node (lf 10478020865789331144716) (lf 900827140743299136) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 8855220876281263800364) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 16845684774) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 8560181044298291658772) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 548871) (lf 3424537) (lf 90170020102166) (lf 548871)) (node (lf 121506572181645) (lf 12885450816) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228243487) (lf 7527082324569524437036) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976450695248) (lf 16845832248) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 9740205143286557491204) (lf 3342661) (lf 15570108464) (lf 9740205143286557491204)) (node (lf 101166211170440) (lf 900815592649981998) (lf 101166211170440) (lf 101166211170440)) (node (lf 8486466154191170060422) (lf 109963242962996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 16844980272) (lf 16577798375) (lf 16577798375))) (node (node (lf 1215997190170861574) (lf 3211639) (lf 7231952430489609371686) (lf 1215997190170861574)) (node (lf 1369155863667154990) (lf 6715425574329711493144) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 130856783528134) (lf 698136016694919176) (lf 130856783528134) (lf 130856783528134)) (node (lf 1080995317913796782) (lf 138005219033168) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230220957885309060) (lf 819740898585133084) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639157) (lf 105563585773596) (lf 12416639157) (lf 12416639157)) (node (lf 1761481) (lf 1130511268139532302) (lf 1761481) (lf 1761481)) (node (lf 17249001657) (lf 666609716033650700) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1597587) (lf 3227941) (lf 8781388851895389683734) (lf 1597587)) (node (lf 303139) (lf 14228414548) (lf 303139) (lf 303139)) (node (lf 11806492703664705568816) (lf 7822338316140471222316) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925349) (lf 16846340214) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3293521) (lf 129755526299716) (lf 110511187435657)) (node (lf 26941055131685) (lf 918839886764146752) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 7896107283534492270646) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621357445551784008) (lf 101165472284728) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 11745353871) (lf 107212585435160) (lf 1153051255569743920) (lf 11745353871)) (node (lf 31339638579221) (lf 7822320290746845429784) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309199059) (lf 1130531058946473992) (lf 16309199059) (lf 16309199059)) (node (lf 70926084153393) (lf 1130538762775740532) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 118208171548823) (lf 10940039198) (lf 118208171548823) (lf 118208171548823)) (node (lf 1581241) (lf 6641602572536254922782) (lf 1581241) (lf 1581241)) (node (lf 680011) (lf 738675560972320788) (lf 680011) (lf 680011)) (node (lf 8658018415) (lf 91268994875406) (lf 8658018415) (lf 8658018415)))) (node (node (node (lf 13221568645) (lf 3178801) (lf 1044917583902015510) (lf 13221568645)) (node (lf 11611185285) (lf 900803498022076440) (lf 11611185285) (lf 11611185285)) (node (lf 1663171) (lf 100067235512366) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1130534359360454692) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957888517) (lf 3473755) (lf 129757942218856) (lf 24740957888517)) (node (lf 1062952877763674276) (lf 15033565280) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663115) (lf 7822338327135587500096) (lf 1663115) (lf 1663115)) (node (lf 16040943787) (lf 1130533261996294212) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 117657408553027) (lf 8707908139066776682552) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 6715326497336932417564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 747682759690207244) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 127552476479496) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 11543273516) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 7379517371482252951582) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 1071941933398343700) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303352131776) (lf 882783597659455502) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4764917767) (lf 3440955) (lf 127554355527716) (lf 4764917767)) (node (lf 15503581351) (lf 900806796556959774) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289221) (lf 116559910174766) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1062940781927301158) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049477) (lf 3309929) (lf 882795691481890852) (lf 95118293049477)) (node (lf 91277957943849737030778894) (lf 86871619387416) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629957) (lf 7896161338824648720460) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855504637150434525356) (lf 1130534361642156102) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525670547) (lf 864774695634100248) (lf 1071984262045827152) (lf 117108525670547)) (node (lf 135801968320663) (lf 7895990175650529263644) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 1098963530625744908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986896983) (lf 9076680864566774104072) (lf 7986896983) (lf 7986896983))) (node (node (lf 12416393353) (lf 954862087988478004) (lf 12416393353) (lf 12416393353)) (node (lf 4094074909) (lf 8855392005370522796062) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 85222218137622) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 738671705970737172) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 10066984982) (lf 1138821)) (node (lf 990895282651873420) (lf 1080973874818842696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575599) (lf 7379517379178834346028) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 13288128539) (lf 17248821469) (lf 17248821469))) (node (node (lf 9731907719) (lf 3260743) (lf 16509747248) (lf 9731907719)) (node (lf 127555698213000) (lf 11678122030) (lf 127555698213000) (lf 127555698213000)) (node (lf 40136939708425) (lf 8855392017465150701620) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 138004547862576) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365063) (lf 3187075) (lf 1107986671322202160) (lf 87420906365063)) (node (lf 3557187603) (lf 8855247886883911794712) (lf 3557187603) (lf 3557187603)) (node (lf 130856783495310) (lf 16845438984) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946225) (lf 1071984265065775208) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 30238650343447) (lf 954870333855924252) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719513) (lf 7822338307344378200092) (lf 106115288719513) (lf 106115288719513)) (node (lf 1745097) (lf 137998239399950) (lf 1745097) (lf 1745097)) (node (lf 2105589) (lf 107761535320076) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 828744798566744086) (lf 1409359877)) (node (lf 1351843) (lf 14362632278) (lf 1351843) (lf 1351843)) (node (lf 106115624304824) (lf 117659287601196) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 1130494776941264932) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3391829) (lf 140750642741316) (lf 1138699)) (node (lf 59926672416781) (lf 918844284810657864) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147913) (lf 7896161326730020814902) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145189) (lf 1071957876786708536) (lf 16175145189) (lf 16175145189))) (node (node (lf 79724123619464) (lf 94568939913260) (lf 7305793459875714990136) (lf 79724123619464)) (node (lf 64324987297813) (lf 7822338305145354944536) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 1098963530357309448) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 7305577260705321746440) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118208171532435) (lf 878297596391964716) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 94568603549726) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 85222083657748) (lf 1810643) (lf 1810643)) (node (lf 1720445433782452286) (lf 130851414065166) (lf 1720445433782452286) (lf 1720445433782452286)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 1107967979624726550) (lf 11074183301)) (node (lf 15369281669) (lf 783712106733486108) (lf 15369281669) (lf 15369281669)) (node (lf 55531042086981) (lf 8265006131814288850990) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 1153011674963247140) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321394720907) (lf 3408225) (lf 140753058660456) (lf 86321394720907)) (node (lf 1062952877763625100) (lf 6715317487938654404632) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388921869) (lf 8855401031261475225664) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429734148749317144620) (lf 1130537660042870852) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 29139004465171) (lf 1179683) (lf 1062957271447371844) (lf 29139004465171)) (node (lf 31339772796951) (lf 7895918118056491204636) (lf 31339772796951) (lf 31339772796951)) (node (lf 14295802005) (lf 1130504670935449612) (lf 14295802005) (lf 14295802005)) (node (lf 2007157) (lf 8707601867903835865096) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 900815593925050414) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 100066161770526) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 10403102742) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 90169885884436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 135250937036836) (lf 11208302727)) (node (lf 127005875364007) (lf 10604380190) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 123156980039726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1098969578946330662) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 3309933) (lf 1071946878650023972) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 7379472332187444281368) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464516) (lf 117661435084876) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 1130538759688732742) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 954852741401444376) (lf 8781713156148537688168) (lf 117108525703317)) (node (lf 9076626847213796245654) (lf 7527082315773431414812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650887) (lf 698140415144149006) (lf 16577650887) (lf 16577650887)) (node (lf 16577880279) (lf 9076689871766028861448) (lf 16577880279) (lf 16577880279))) (node (node (lf 253979) (lf 864791188510081078) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 117658348077086) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 1130533258909286422) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 7305739396888977145876) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 135249997512726) (lf 1138823)) (node (lf 10551960982613777399830) (lf 954875276826345539) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 7822284272944942678060) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 2056272) (lf 942181) (lf 942181))) (node (node (lf 13490004103) (lf 3457353) (lf 12348686392) (lf 13490004103)) (node (lf 11745468587) (lf 1080962876280012852) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 123157382692916) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 138005084799024) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671497359) (lf 3383707) (lf 1153029265336860720) (lf 10671497359)) (node (lf 12148170899) (lf 8264961083723387158552) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 85221278351368) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202545) (lf 1071986464089030764) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 47830836371475) (lf 13087506460) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639129) (lf 8855392004271011168284) (lf 12416639129) (lf 12416639129)) (node (lf 1843353) (lf 1071941932995690510) (lf 1843353) (lf 1843353)) (node (lf 2007225) (lf 140746884644876) (lf 2007225) (lf 2007225)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 7305739397988488773654) (lf 2483134469)) (node (lf 1351717) (lf 15033172035) (lf 1351717) (lf 1351717)) (node (lf 140750441922744) (lf 7527082325669036064814) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 1130504672546062372) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3359063) (lf 135253218738246) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 13422952520) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044945627757707400) (lf 8855401025763917086774) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974505) (lf 891820488761327684) (lf 1974505) (lf 1974505))) (node (node (lf 9731932296) (lf 107214061830190) (lf 9076680890955053170744) (lf 9731932296)) (node (lf 134702322573477) (lf 116558433779736) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879364) (lf 698136016963354636) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153054011731837160) (lf 7231799291609604079624) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118209782210711) (lf 864785697394393132) (lf 118209782210711) (lf 118209782210711)) (node (lf 516123) (lf 8855220868584682405918) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 1130511268542185492) (lf 1827027) (lf 1827027)) (node (lf 8657969217) (lf 738668407435853838) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 9076843001849941131286) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 900805697045331996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 7896107279136445759534) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 882796796832153638) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093899) (lf 3539297) (lf 135255903092846) (lf 112710479093899)) (node (lf 61026184060967) (lf 85772107743256) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 8855355999663247949896) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 1153059506470518852) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801155093) (lf 734172511369134104) (lf 9445795923012080205892) (lf 46732801155093)) (node (lf 65424767508503) (lf 6715389547731715719196) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 1130512367516958732) (lf 134704470204565) (lf 134704470204565)) (node (lf 1675403389523623988) (lf 74772159791112) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 1261038683667202056) (lf 1080959579020197934) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 2056363) (lf 105563719991326) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1130494776001740822) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 108861583835156) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 129753513033766) (lf 13355835527)) (node (lf 15637733541) (lf 864785696119324716) (lf 15637733541) (lf 15637733541)) (node (lf 47833655336967) (lf 7527136372163099492404) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047274535) (lf 1153059504457252902) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980775231620) (lf 3309935) (lf 8560118002699601379364) (lf 7527046286980775231620)) (node (lf 1071961176664260750) (lf 94568200896536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854107422429315212) (lf 117661971955796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995246) (lf 138004279394384) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117108525670533) (lf 10201096216) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 7527091322972686172188) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 738675560569667598) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 1152996279988125704) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269907) (lf 12215148598) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 7527055302971760164908) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 11007123492) (lf 1827031) (lf 1827031)) (node (lf 3211535) (lf 9076680871163843870740) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 6789140491931134230550) (lf 1204363)) (node (lf 999886538786652302) (lf 1080976073842098252) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806208975238779568176) (lf 7527172396562072010796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843843) (lf 15973179502) (lf 843843) (lf 843843))) (node (node (lf 10268778629) (lf 3457357) (lf 140749837434936) (lf 10268778629)) (node (lf 15772016811) (lf 954863186225037366) (lf 15772016811) (lf 15772016811)) (node (lf 12101532530700077023300) (lf 7822284278442500816950) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1621357445551800420) (lf 882806692436803640) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11745222795) (lf 3506559) (lf 130849266335792) (lf 11745222795)) (node (lf 16308920467) (lf 7527136356769936703512) (lf 16308920467) (lf 16308920467)) (node (lf 1728595) (lf 891797947497889800) (lf 1728595) (lf 1728595)) (node (lf 70926084186193) (lf 1108016360619688046) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 100615582834835) (lf 878307491057238046) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 8855446047466539712540) (lf 12416622745) (lf 12416622745)) (node (lf 761939) (lf 1130538755930636302) (lf 761939) (lf 761939)) (node (lf 1908921) (lf 9445615748240659480588) (lf 1908921) (lf 1908921)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 8560172038198548529174) (lf 4630814725)) (node (lf 10773348927599370608674) (lf 16107724912) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 614467) (lf 7379517380278345973806) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1044925283906158628) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 15972810832) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 1080980468466057300) (lf 130304812884133) (lf 130304812884133)) (node (lf 12175328511995280900106) (lf 131953610063926) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449960523) (lf 138001863278660) (lf 7449960523) (lf 7449960523))) (node (node (lf 5570224147) (lf 109964250185800) (lf 1044936275599687736) (lf 5570224147)) (node (lf 134702322458773) (lf 123155503644696) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509764628) (lf 10403020812) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140753663525096) (lf 9127198728) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7896026205551489900690) (lf 918841537910636588) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548467) (lf 7896017198347805163550) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 137998642053140) (lf 1728715) (lf 1728715)) (node (lf 17248952545) (lf 747675608838094862) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1543626759) (lf 3277113) (lf 101166076067876) (lf 1543626759)) (node (lf 10847144907794593103878) (lf 10470162460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713432342661) (lf 8855355985369596788782) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 91269867634726) (lf 15638241445) (lf 15638241445))) (node (node (lf 112709673787525) (lf 3178857) (lf 747687701318516772) (lf 112709673787525)) (node (lf 61026049777679) (lf 7084261376612771282968) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 8855401035659521736776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 1130531063107223622) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86321931657363) (lf 810737553325326360) (lf 8707908146763358076998) (lf 86321931657363)) (node (lf 93694038668630720082395158) (lf 94568469331996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672326) (lf 1062934733606715404) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443547829) (lf 8560117987306438590472) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893321) (lf 11677491246) (lf 10268893321) (lf 10268893321)) (node (lf 4362575925) (lf 109961766567966) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 882790749182656534) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 134150351650836) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3178821) (lf 12348489776) (lf 1122313)) (node (lf 12416491657) (lf 1080958478233501740) (lf 12416491657) (lf 12416491657)) (node (lf 15503794375) (lf 105565196386356) (lf 15503794375) (lf 15503794375)) (node (lf 7986798663) (lf 138001863180336) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750407) (lf 3195253) (lf 828753594659766310) (lf 25840603750407)) (node (lf 62125695688749) (lf 7822203197156533583896) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040681615) (lf 123159664394326) (lf 16040681615) (lf 16040681615)) (node (lf 132507192058031) (lf 138004682096720) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822122132367603810436) (lf 774708756574732316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405154423445291032) (lf 7527136358968959959068) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1761493) (lf 137998239137806) (lf 1761493) (lf 1761493)) (node (lf 2023669) (lf 8781713103371979554824) (lf 2023669) (lf 2023669))) (node (node (lf 10478164980977407000588) (lf 954870336271843392) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 532543) (lf 95669054717996) (lf 532543) (lf 532543)) (node (lf 70925010329681) (lf 393243) (lf 70925010329681) (lf 70925010329681)) (node (lf 3162391) (lf 8707754996888236507156) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p38443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76e0ed91f2a5d3110c97452f38d064922978c80d10314bbe14f83daa4af140c09a4881a4ae2202974c05125d14bb6114868304c14bae390841d060d4ba6258846ea4c708a40e6835324c60222973c54f01f14b9616a825ea5c7224496c825ea5c321bc449926aa5bf012407c480186a60cb49118800a5bb003400e86670a9a11ba96dc54f02fd4b369668838a5b3232c41b52d391224b4c34e52d78c6e1c1a96ac6450d454b4e46588e6a5a348dc46f52cf85ae097a966c86f112611e291ec445095248f2965c7470cce1902964c6670a9a48fa8ccc44323314b1e1ae88009f3700c40168f9aa58b19fc2ae847a8fdb232c3f643718d2601c4243436f86de0f1c1b852c3808204ac9465227844e489a400c22910014b060e081bf0022045c05652bf84520d54130924f0d494af641987f992121fe231ec63d0c62480295dc011001a06ea95cc00d0379200633b806504c10d2e47a8800868f0d2c1df8346a56f17cc30852b598fe070e1ef83e1181906fe0e18019037d4ace1fe85eb242d4ac626085088ddb007c06b919c8dd31bb431386e8907f23f441f52af8a1e141c05e8128908321f442052ad8cea1a8a955c66b04ad151e2a385c6a5531a443608706a54f02d407752a5823a00a2951c6ef0a0d09c620a841704e148961959224a543104c1b4529f828206f294ec6250c4e1c1a945c66309d61bb2474c86f11d120f6945883ca53719dc03492998d464a5e3e588de8483089c01b82b104814a560a08182a52705e41a25291816a04a2947c5f70b8d4a3605a80f2a237447488f870b22354a2e4898918a35707d48d585c6a513103c27152878b5a16c42835285874e10da110c5fb044121b649083bb10fa21b2941c3612503246c42bc90d10ad088e20b8222841f07cc107527f874e10ba93ec40f0e0d49ee27586e2a4f302d407852778a4e1d3247fc91111fd49d611982990051492602e9248a4e70d541305271881e10ba937c113026922263f287cb8f96222423c526d80361902935c68308f310f423c52698b7a1422480c43d00d211ea414c82911ea2402933c31507b5499611886910c81498e130926190f61f922b5c1470ad614c292fc5f30a1149760359220a4b7150491f5259810a2096412925792221f9a92ac8e31097242442552538d42494612f924f90f6237a453c8cb114d49364878846a49748dc4515249887a11e4923c085248b222448787e4a4870a5c1784dcb9d660ca46e5524180d61422458c90d116148fe22184b3247b011c237474b8c821e8c3a585c6a477233c302523987c6108a22ac43b08a948de4878888a46b16d42e284f0a46700140665231844e0902917c06d015948b603580710a111d263d18748a45710ec324849708a948a63f988268e931d242e352278652192c01d8242a44b08a4032835304be488e1bf882f121e216a910c297017604a207cc14102fd03d607a800f01f1466e20a919aa42f485c302521f8bba116c278521d83de100c0c78216a4371ad439f52198c0e485e212921591a6235443c521383ea0882271c29705ed138627085a109c548462e58600a41f158c21cc7dd1035061e66987b71a0506060c08011030d10de21c83bd086d1f3e028846a8f9b002c3e787cca41b181c905c7af2413462c4664807921a201a903c65d08d1481638a86710d49480e3258240a40315c424351ff8ade121a8fec5450aa6171a174c0bb05d204a28fdc31d07b547e62ee84f4a3ef0c541b551f5a3ca21728f9c1410381217e47a885ea3e3110c1178053005147be29285c689cf198c2738468a3db17742e34903a3d61a8a478c90f11e11f5e3eb89029b2f36646cb85c6a3d7479447051e98cd6014c23651e7919622128f2c911104920b60a0804f067e060a3edc7db105902fe0fc80bea3c717648f0c4c109e147661238028902f476440b51df8dde0bda8eec8cd0c0d476e1188270a2f7176c8bd51d9922e23328ebc17702ce00a2106c5df0419088e2fd81f5024e088a8e3c1f3238d4756118869704e1474e1f78434a3a31b7c27947f392121fca476c90911d9473e4888880800f001c000864f0da211544768909110522de48b88b6a39b203446751cb922620f245ec8d511791f763ee88baa39322f446a8858a38f17841f7820ea38b2214465882aa2fb17848be51c3800e000432484550d464706440891111c123ee36086e48e5b23ec3964915852e0bca47dc915122e23ea8dfc3ed085d46f61d2842ea3770e6c8c251b986e60f3c17d51b781d2083a8dac233046a0f6a8d9c297059546c6439880d922620328d7c24507e20b128d6c3e1184946ae0a38220a353111c22485c6a34f14842b151a5862a46828d1c3e31719468614b83f107b5467e1f9816d08511f8e3f188b70ac54676107820b07e6060a8cdc1f5034a08828ccc66708dd465e411887b921e20ba3f0c7e110f523663e588d90c45211647e88449087245c4215195828200a28c9c1f504454646438918f922e205a8c6c91f103f235440f518b922e24528c4c42f077e0daa8c3c399230b0fac217518387e20b1a8c0c42522ff245448b8870a2fb07cc076917b87ea083a3efc7df102508360f9816f041910a60f9820c884f10a41d68426a2f307b42e783e30401182e0f785eb07fa085a304c60b0b3a18228bbc37b07f2109a8bac6c907aa171a8b9c4c50a0d) (ReplayFast.packedGroup 6 0x6fc2ac85fb232647fc95883bd07920b1c21480f6a6cb46dc0a38141090e45d4312868f05124d942f9850d0b624dde3ce8610a6cb166c1ca8797037e17ec28685b109824d92925d24b0a394af6030890a820f018416a825f257a041a96cd2d925554dd613e9372a6bf135c91552eb80da4bac9af827d12464dce7d2906320b641749b8c06325d920e641c926aa6bf4bac832935f26d54dbe32386a6a6db198c236536b9f4a419c831905d26d3018c971c6750e524b8a9afc06d090e4c6c8ba868f24073e94833905b20de480c83552eb80da4d7c13e81df25d602b29b3c6b30f121e4c3a68640a6cb11b42ac53638b6e16fc284536188260daa975c92320ca3e9482d905d0266418c031868305aa122c12f906110661e648ff884b20e24bac834535fa0ca01b41ba828926bb45d4995533f898e00a2995d0670922418a7f3c0cf00513f963e184369f434d6c7f38fa125da3f92990c5f523254c462ed820aa5ff041495e825ea5db49ac34182d51073224c41c825ea5cb018c394867509224b8e23c923711be1a92965c7c1086d4b167db90eb00c61c6c33a847921da48dc8ff88df21ce192495652c1a1d21ca487c4b0f8e460cb458752bf8be64ac2929c213069a06fa901c0610e26244a8dbc1bd038210542fd9192a33b1e3421b51758d2e121a491c689090d15162548544922f01cc96049138cee4afa488c1f32339243e33b9252921b1914990490b8cee4942484c677265523f633b933e91eb19ec97148dd8f4a45d246dc0572651235638792fe91a7016c97248cb88864b2a464c0692589231e0349310918b089c901420183da080210cc1ef043121f62f091b6847f089c11f423d844e08f2121c2270485080e0f68202840b07b410241fd83da07f20ffc1ed03fd114e21d845288b310ec22c421b83de086a10bc1ef042d08560f7821484b708a412d447b887a11ea12fc22904bd0976114825c904321f4410481590fa2052404c87d101121be46a88d28fb321bc3ec47fd90de1ff23f7c86f0fdd12fe46584be8fab232c3ea4891919622423fdc8cb0ff5227e47e889e912f23f444b4851921a2142433c91310cd1f4e48987d2913b244c44e4869922e21a2429c91710a50c4e47a8312918723d449148c191ea242a452c9091149148e48885228fe324443f847c9921e1f22311c8dd0c4522ae46d86228b5723242d54899918a16aa435c8c70b5521a646085aa90cf230c2d545239156148a25fc899097d0eee43583ba90cb219c1dd484f90d20eea3e9c86507750c4e427831280171f4c00547d18fa2002a3e4c7c900151f563ea800a8fb31f64005524d83e64932939c06324e518f603d863ca55701a49764371888a0dc2138c23104e149de11792aa8ad71e8c93b42418ca20902224c4490ad549ae034926a8f9f110c3e751bf881e46fa273c44309cd481e221920685d301d4174517b83e645ea0a4c1f702911d363d1874c854708cc151420983e60822105c1f3041508460f9821084af08bc12b446b888611aa238c44308e11b263d286c8890f11142434321846a0c82298c4490a61087e0fa821e844b07d4112421d83ea0872236c44308d911a62218468a6371a4c98d51d580fa47528f4c44323d14d6e03180691f694d661e783c906d54d5e0ce8028859f185437b42c985920f0416745538b6214322a2c047088a199c91e846d0aa6151428753558e021ce29a9c6f70c2a1a7a9a8c7150d3d4d3e08c8132a69b12b4222856f06e14d2e2d685b10a1147fe33191fea34b104c8d2481390260eec46a886aa6930c8c0c1483990de20e29a3c4c309e94946114920505ae49429a2c4c109e9494e11482d70e2a494a9a1d24f0d414b3633a92cca68319d494b520d8bd2483299fc08b249e1a8a94cc6490cea4a6299ec5bf0af14cee2fd93398982141a376c5e10dd94cde29b9335919e22be48988aea66708c41464555a362107a2a3c5550a8d4cc611482df04bd115e21d845684c308a41305303845219dc98152e3845249cc16f92e2911319d4444532f8cea11e2996c11f00514cae39386a4a59f08a496748bb8abe16ac45d890d11894ca633b92e4817302e42e353278c9219c438a86a0a64b1b0437148e98fde23a4350532391d21fba990c71d0d414c7e9308080a40301ec90045438a86171a98ec5010b8d4c6e222807b0aee121a004c00902090e0620e838091d72444475450f8982171a285c50b0b72143a3aac6530a6a1d52911c3552446022a3fac90f0fe923ce48488f2a5ff0abc32784db25fd4c664178304a62f1bdc41c886f11f14ba632e92e8920b20e43aa886f12094c5615784db01994ba62a792e890c7245c43183baa5cb08a497253138cb21b0439786e6a6230d4c976530f83c6010c056530d8d7602b2970c06925c24bb2985c77706dd4c261968a44a5c34b8441c446f888611ba983c1050ff22232926c5df041520be926882ea60b10341b483bf085d1ffe48787fea6070d4c13051ff888601348ff530189821432045c22901154bfe35e86d08443088494852fd8276066a900c689088a12ac90052fb8c664be631a8028a58b10f41ae92c525da4b6696c8890a5ef111432c804d094e47fe275846c89d313a427285c68d0f111434384ab23fd49ce33d8478910b184c92447d78fae2212045c68124e50226044800101154bd621d803308ad)) (q (ReplayFast.packedGroup 6 0x19ac0298470a76f4c1c04253b5881a46ea983c7ed260d4ece33a849500624ec632588e8a75f0a8c1ed46c78d8e0a8a9d6c033010d4eae38486a4a753051429853a78c9619c438a930926e54e9601693a380ae02129d0c571094a45d29cfc05308dd23a647480848adb15b42b485c6a73b153c3e752038ce2480a9cdc65708aa48c426482a525194ca6028932890d7227c435539985560c129cbc65526e54e5632e9382a63b13f498e52cf8cfa4b3a9c9c51b114a1fa29c6c32b27194e46264938f8cae11529c6c65504853e8632b8fa0a71719ec9c4c02d24914e1e18a836ca3eb47d41bf53858cfa016c16f808524c2097a9c1c4a708d94e0639484910d414de6452851aa45f077c91753779f7611523fcc0610ff14dd6035812b03be02b29b9c037055648c29b5c03d26d30ca4121536580ca0d4c13047f981621fe29afc8b111314d7618a841306d9495618292550d494d2607284f2a65706840a45309a3ca419a983c8e70d494a3e292928ea60741ac41152ff83161f22481d2270c96240a971c5fb24254b560b692d387e6178421452bd807e192c35088e1239e479422a923109920a949614fa5807e115c1218533269104e633b813889f30d947d291d489e713cc2d884f8a4f71a0c03482d7107143ee36f8738a1f3478426085ad0a0d43c617790ef8d22476a7d2c263024e06fa451c8a3200d152e20a836c8a87152c2a146c3871e10ba055c0ab1f4902de36180b6a1db132437150eb881a10c2874c83f109d439e3028867119d438e031927305b24c1a870c5b70b7e143286fd1c10d49419e470869ca0c716f42e28508a0370b6437b45578cb24c92083c55708e102ae055810704fa419a0f3c62f0dc5041e83281e700c6041c244867508f248dc46f86a50e5241720f3c1e720c502de05b82a29f7b401c26b88829f77470434e4fb7a0da4dfa7dac4d52455220e441851a91eb20348bc47d98782083a392c065260502ae08386bb020e02ac2448fbd21c643ac9b884ad21f102ae144810720ca02ac24484ad11ea017c39290df25c64382392c6a721d2232493587d9246e237c3c387250d4902ae08380ab20c91f6603090fb25da43c209cd2c10e521f62055c289012e02ac24484ad027223d67da8fb71f761ca483686a48273406c09c90df26d2438209cc0610cee1a9c874926b11ea04e491b90ef11be1a9435192d50e12190c32490ed21ce1b0493d46a7a5821ca443d86a6a40711e438992d2a0db237c835d23724d5418632486a2a03b176427741e7895a041e083827d03ce041c03791752039416e0b48148a043191c351501da6d64192803c03926bd329e39486a497b7194c22b4107820e079c87b9374978f2f1c5ed818f194d2f1e0c98191178d041e0838fa4961f21ec130490b8a9e11ba083c10703ce4dca392c72521e5041e08381e700e24df448541e783ce09f40f3806f26ba41923e8c7d1020923f602383718cba11b20f3c8fd050a417c832810706e223f414281e7203a04cc803902120ba4b2497491ff0d6e41b41a38fcf20d2072c587501da00e0a1481092c925d20d1c82f8fcf203a41b280fc5b90c2140760e5930891fb41941b8932a8ff30b5497f43718ff201c41b8937d0f3a41ac83787a720e11fe603889230511079e7d2901f0ff223f408381e72039223e3cc843683cf079c0f181c704fa418c03190071f9e417c82d813b06a649ac447834b033615743c4906ea03b0104831806320ca419c82e86750e5211e44469237114a237c28d937f0d42132480e9060a1cb0fbc21450238822087280ec64308d9406e80d806120464bb480e5029882a0872813c35325c1409618b8148a03f1fe4038937d22ea248c1b890650756480a485d01f00be419c82d906b1216417280fd0252036409c95e901c8ff3419487287f89f7308c401448fd9f1241949b2810703ce1fe447e906109ae4d2c8f080a5155d3e8e309845491fb01c41b8892322ea0dbc47e8fa31f72407c7da48fd86de23f482f901f20b51fe63fc9021a0c6122c83047f980e2248c830849720cd1f463fc87d091072294441501f86a6029454d48fda04a407c81090292036192403088fca407480c82f5365a1ca078c0f392c9014a0d1c549905f1f9e0cb483646a791be1a9635386130d494d6e3319344a653155c8cc50f780e2248a872d0f7008e197487250f7a0ca43dc038932aa5d7130c05f52c59c7638f42e351b9882646e2927c3cf06e5492e2fd821ea1ef4194995917521eb079c14450e58b2611ba7d0c4d708a93e66008806d236d041e03681070022027c8db48a3a3824dfa3ecd24f26fd076e9bf8649007a23848e78456820f041c975828520bd04e686f813925c23e841a681da82734d6c21e8fb721be3e64114926b25c202c401a8893069a1f6409c81c0820f4bac036906503be02b48db801f0282051c9bb813326ca041c13c8fb921ee43949b490f4820f419414493790bfa4b140838fbd1f763ed4394924b24d5041e083851d114621ec91b932921f249ac8715329a58243849ad932ea583018499452538cee097a083d2c10e52438c341810724a64b82962d0df21d249ac962924aa6ff1924350537d8d1e121a9bbc06d03be46dc0a38141003e02b4975906502664d949bb827921ee124487a5377a6960a249bc85f326ed4dee46f869ea6f34d2c2cd83950f2e) (q (ReplayFast.packedGroup 6 0xbc477c85c503ee16d40fc94d1055e287c4d78029088613dca78c9bd09b653a672b82d51b0953466a38d371a860b5415689ae943f3be415783c307aa0b2c77c87cb29c218b42e285bd0b6a13d428489bd29d2538a3e5cef907860f5416594e10b8a16d427a850303ee07e450f82af137a538c26c844323e2397c76c802920ca1a0c034862d048211b441184890f95287e0fb81f903ea35643918a1f1a860ab44de94e3088600a431f862d0c6a18ec4e0846d0e0253440548128943f140c6aa8d5903ee07e40fa822f23e200a46a894e30916287c50687010d7204a405484b6a9df02a435c84b6a9db498404249bf87fa108a4dec1f703f226f44df8028a9c7538c26c84d51aa1538e6ac84db1d793be61e183d5059653840fb81f91cce538c014822f0c5a3be476294e91dc21a0c6af822f1c820aac01b862d29d611b4244892f249202a469454eb8b8a16d427a54e98b8a16d4a7484f508d953a625484a705153be61e183d5059608bc7208d5f055617142da844b09ee3be44de54e387860f5416594e11abe17142da844309ee3b14a718e41055626fc77cc4d71df1538e73384451dc21a0c2218ec50072538c78582831a52123c92454e39cce111477080690d06110c762848d0c92538c4488478a9c71a0c47393811df153860fb81f9046200a4221844529c6357c7628ee100725384720827504ee34a4785849b29cf19d492454e188863b1401c82ab137726ec78584431d8a195c01c84451dc209f4694848f29c126ee49984451dc2110c762848d118a26ec41580a90fda34a4a72c05d0109538e2da85c5088613dca6e82ad1391538602e93dea9bf4794470869ea9bb111422194dd055e26fc26d84d91d7953760fb81f31aa235546a1864f04e609d413b8d4d1a0a3574019849b00ba1c7433a86a111c2239c8e787ed08ae021c29981c7039e05fc69c54db9ac6357c32283c307aa0b2c6a481f7079607e46a382f305ae26bc1568d43045e47c40148d51088a3554034848d121d26be0fb81f9135e26b401454d9855a350aa6bc191042953560658202a9a7098c1c9828ea9a31ae4145822f0052093c32054cf8daa1b6c32046c58f4a1b142e354cd8b9e503aa65c1af036a00a2a64c5e903da173c433549b867e526aa63c29d05ed5316221844709dd530e20a85f9036e484aa60c415034a08720d3c5f9034e087aa5fc5f9034e484aa5ec41503660872a5dd1cd0c0952e640b8608a96f199c994846f296b03a410854b3843252c640b8604a95f462c8c7840b28fa086437780fb0a214cf62fb933d0a2152b624584991eb552ae13182f4a953044c242850aa94f0304a52c0fb0265528e290853a8437102c10d5463814a518aa50c5ad0b625192a4fc3c1292d52561f082fd292950ae1e083bd04ca50aaa4ec0a5026d526e33482568b4f099414342f98b4e132c29c42f585f20f2417a549982de4932a3cc3f328f1525e08c870105ed525614a82b6a927098c1b7549184c6523e9ac82f2a91b176c8cf548b92361eb2a44c0e30415521e2968148a90b103c8de5483890a4ac2219c3eb073610caa40d31b22ea0daaa3fc6f128fb102c2f887aea8f7131c05f547982da0822a3bc5170e5946ee20791baa5af18c496b541b85fe506a940d2810f61086e8c6821aa3bf03ec8ef54758bb64adaa39c40f28e30e74219546f87de5042a36c7c1282151ae07191c6a8d30a5417f82b6a8cf130427754658e02046428654638756518635b8290a8bf06242b15447898e511aa2ec2590eca0dbaa2dc6dd0dae1902a2cc3ff0f591b0e20686c2a8af046417854558f825052a29d3fb0ac551461c6842ea89f091418b8340a8930374a24544d848a0d02a25c6f10f5d51260688028a88f043405f5445848a0a1aa21c315068951062dc84f4a87f198c237543d8eca06241b7543b84d20da2a1cd1c906c150de94087aca86b039409b543390ae206aa18c5db085150a61fa9428a85f1c04179542d8a520522a15c11105e122d640a88b4a853176c9fc542782da0d12a12c2450685508e1f69406a843120c320541f8f824ffaa0ec1730689506e378872ca8331f0421a54178dbe03941655415873a10da944c11925111cb639687aea82721141715411881a0e442195401882e5002a07c153040150361e782c6a8170f24163540982f210a262ccc65089a3162a03c40f0869501620782f6a8071dac3d65401822a4c829ffc3a5086d4ff608a82f6a7f722f448f53f981c2083a9fbc80d10094fd6162829b0dc54fce206838523094fc6205821b0f5a4fbe0c4876506d94fb613182f0a7d7176c10753e98cae4dca9f3c1d9253d43de25790f6a3eb4e3419591f4a7cb015c04053e3839e4dac4128088a32b01cc8ca53e1828247c29efd25926e54f76309825ea7b7095c0768180a7b31b1c1ed53d780ea43c2427c03124b24eea200c67700b6494c130830d08020b94422884ea7ab19dc32587290d414f4e47386a097b714d45ed53d18fda239c9e7c6770d454f360ca87cc85bb192c018867700ae1f9c3f291e510f6231412188db24a6098418683e505b60b74431883b056d4f2e194823ca73f19ac9cf53c98caa0cbc040882504853e9632b8fa4a78f17e48c953c5826a03d29e1c41d070522ee2f3852111754f0645c855ea77f0134235490b894a242a9dec02d276d4eee3259372a773) (ReplayFast.packedGroup 6 0x1364a718ef500a61c749d99064829b0abc00387cb00560f0c1ea82cb0b8a07cc2da83d1070208dc113865126e6208c41587ed0f2613d4369843d00ba4f7c040848f09263af47808051069236f41978b55180e03140a687c88da717142da84f50ca24dcc41587ed104e1fcc4768823044e0abc03f802b07860f5416588d5010226cc09885031db21c8c26c86d2936700ac0f98a7b149a24c426c94e3018a01443e4814d1b7923560028057019a13646c685031db10e0615787cb07860f5416581f703f20e0446a91f1009e092c14087930b6a171427b8c2909b63a7c7668db5065a303246ac07f109b1e7c14347f188aa1d0644080848703213400386850f96004c00a83c307aa0b2c1e885c104ee1d041c093668e834f5c3a087e90a0622948328e3b0e461364249851a8703213400386850f960f0c1ea82cb1aee02c41c0870323b50e06157802b069a1d043f387eb0fe2217c06684db1c7201446d3882f06fe0e041968e4f0f1a3922426c27704f638d232dc535065e3022003c3d50cb60b443e583c30596001c015884d0e1e23546828047008a35449768d430c9e0c1491888eba3ca212246ac70f055e0c1442488eb23ca235412089839306014c0238d109307346c0228e38909b17142da8d631a5a0abc02384f71d921c8626d809b14f5001e1ea83cb0cb60bcc16887cb0056001c97689830ca248c4413884b060a1c7438787211e1e1e64791400787aa0f2c32d82f30f96013c0fc81f723e20b4401581f5000e26cc3878a1f13a60abc1828849109a23ac3f688d5010236d40e381c9039e377c74f8af186ca4aea50fc70f03f207dc8f880850fce1fa48e7884b143d26ce1688d631d920abc13b8f0f0e3a126c92a400783f207dc8f880051366001c04487e70fd2473c3f8884b15e2358c98a8ec895e31c3c50fc305055e354432794e308a9001e02c805d03f207dc8f881f5038e287c00381bd03762bc41b28db9039e3a8a578c0590ae2001e38786bd1a7a377c15784db000d287e6e381cf04e63aba4d9c00513a626cc4eccec909323bf24e9cd51093235624d9c70f055e0c1442487f129c603324c1c02b25da350c722870f060a212442688eb0fe21fb446a8e3900a2369c4178081000a033426c9064905f07dc0fa81c7039e072471a8dd306ca06ea32dc82f0cb637da46ec5eb29651d0601585c50b7a16d42e08741010a017402c92c52402374a3a0d2ed005617142de85b50b8212243a0808100ba01649628dd322ea06ac27a906509b22bc23a0c1cf039a369c6e98051240238e42478e3a8d9f4c8c042465b8cb620bc70f86bd25da1c3c3288241104e23b4367465b93060f0c1ea82cb0f9620bc70f92ed0b6a16f42e285c111ba00ac6a18d050ca248c4411887b0cb6351c345c05b259d196e35e870f1a861944015923123ca238441187ff044e004c00a83c307a2274c6ae868b04f635344d98d510876276446c87410c82196c3588d6706860cac60549d98cf219ec6b586871aa926ce6a68d43044e004c00a83c307a2014432e8d3906821904194874113662fd437a88d893a719c43508489093612546a88d5500a24e848ba91d51a7234f42ad834d00b2072497e49839a7e16d42e287cb008e13dc1e183d5059620bc70f870f0d7a4bb44c186510482209c47694e30da1274616c83049307011c0fc81f51c72136c5fb82d9013604a46bb48ef82aa2bc2417ce1f0b6a17140fc81f723e213dc3e583c307aa0b2c387804f008a07e40fb91f10056092c4c182af11de346c6da89d11cae0b5c33e805b060a20bc12f49d183f207dc8f8827304ee3a7c76081cf0ce226ec4869323011126ee24e8ebc91df0abc0f984db0c9e23545fb8b5b180e23bc16b91e708aa11640ae8dab1a1209dc24d8dc093071c3c35e804503f207dc8f8802b1aa234144c18d4704ee357424d8671121a356447091cf1f69260e16b867d00b64c5c12f47cb87860f5416585c503ee0f2c2da81f90f9626ec117823723e2287c01484f7088a39044c182af29ba358c6a88d551a8e536c179870f05ae35744ec82830d72341424789d0930711142da85c509ee0f540f983cb1abe3c5c7628ee11a520bcc73382d713a6032c4c14d298cf600e413a82771a523c2c247805d010a1c54991937e9c8338741e183d5059616d42e281f903ee26ec8f884f7137a08bc0148a1f046e1f2c1e594dd05e63ee4a6849bb8f960f0c1ea82cb03ee0f2c0fc8ef929d64bb44dd82f30462272401449bba5da26f40fb81f9135e53447dc8f171c820b5c01b8e67046226ec0144fb9935e26f42e281f70b7a07e426c8efd0a0e0b5c2228fb91cbd53662228510a9a326bc0fb81f91abe358c16b8d47046200a422194e2a5db4bb4a6c8d5ea5db0aac1578e409b2f365c16c82d51cd5365e2e285bd0b6a17046bc82d71b2d3be61e183d5059617142da8e8d1df235223e5c3c307aa0b2c2e285b50f963a346a48a1f1df313d471882b1137a13647424a1f9a923a342e281f70b6a07e411791f1005213dc73e844509b6193c01c8e811286287c50684550152221c68b87ef29c9287e246848f1d120a0c68b47cb87860f5416585c503ee0f2c2da81f929c23be43e582f1143e08bc8f8802909ee1114a688d471a6e35446aa806125da12342478d5d05063412a68c2af29e226ba50fc3cb07860f5416594e10f96)))) (q (q (ReplayFast.packedGroup 6 0x4f243c98e6e8d0311144698e671cf200b402d8b5b1b8e1a1c90080811e3e37c43f2868106ba2c3a73cc3c307aa07e40fb91f1058a234c700800507961cbc281813105e20a1c1d38a8c9b8f4ba49008dc7039237c25adc3d503f217142de83cb03ea1bbc5ad4e678b8a0f542de83cb0b6a07e40fa84f11a3e2d6e1798b5b0a1936be75e8e390e324e626afc05b263e4b3a68fc0050cb20f540fb83c303f21b0439786e7058a091c117802892634fa48e28fa091a7089c70081f703f235746928ef51cc6347c6af8f0f00b600b426b8499010a1f9c3f291cf10f6115430988d31261357e02d802d03ee07e438c82d7259e20cc41b884b0fda0c1404282ab093238fc8f88ec083cb07dc0f9804f067207940be4d1f9d8247c41454d07805a00cc6a84aab9c16123c7084a8d951a2b0c53b82ff15552b0e17e830114fd2a365388a8d06062a1233dc67b2491033691480cc93e30e2c1a249d1806200b46a149318a06364245dc6bb14290e0611783c307960f442e088bb091e3b74342827705021e643c493671cb63a8c1b584311de20e0477648bb845e0f0c1e583d10b823b04342827705021e643c493671cae3a7c1b584311daa3b441c0c355083a27c2113c00513a21b0445d8e0107aa07dc1e181f91376198c8f882c5044e34146888d21055600dc9dd8491104e347c3f985031a0e0e0426486ea844f0f0c1ea81f903ee22ec4dd91f1058a27442448e0103ea127424a8d591f36419476c822705564eec281937d104620ac0988d8d0ae21fb44988a610162015c6f392ff27c9274645d81f703f227448f889bb9586126c4dd4ac39a42125c68d49d1917638040fc81f5158634146968d110e2a0aac9dd8827109627441828d0705a22d6e09b8128958707dc0fc849b093a125475e8d591f363bf48328ed908861c5415593bb104e20ac42587ed060a0b5c72f8231274200a46f380510e4236f245dce8d1c02343400281eb1b5e35643948d5f1cce11cc6a1864b006239e43f387e90fda473c45288e70d4219c43398d6316b615bc9be84a50a06354428e851b0262115c2e584cb11762b0a6d7ce011a1a36bc7578f0b0e523852757c5c50b6a07e40fb8daf23e213c400286651d1a4c947008d0d1b5e3abc3948ee09d8b26cc6ef4eaf83f207dc8f88efd1d7a1c5477c4daf9c0234346d78fb91d8a37da746ce011a1a00143848e8d005a3abc78594e71f731a6c2e285bd0b6a1704962884f274e016c02b80591dca396c6c48de321e23c8e1b282909e2f3adc6948e389e1700b434d85c503ee16d40fc91f109e212dc78594e71d6d3c2e0168f0b1db219d402e8e409e1708bc0fb81f303f2401c26b88a3110e28345c486750fde00a41258089009e32040a98db89d5f00147008d0d1d1a3b146fb80051c0234347468eaf0e123b86762844503ee07e411791f10052013c77c8ec91b6a481401688e111ce473c3f680890e42071c4d98ee09df311140168f0b11c2239c8e787ed1df2401c0448721038e26cc6f34f0ba64e3ef477e4eaf8e124c1c7574ef983ee07e411791f10052013c6de90071b693b860fb81f91ba6379c8f890071bbd3abe0168089274a02140e3805913663aba762d3bb109e4e9c415805700b21fb404481c7136637c4757c5031add3a363848d5f1cce350c0188e790fda239c9d54e79811202140e380591cf1399e6af844503ee07e4117866523e200a46a8802b009e34e473380890e42071c73cc9b31a79399e3f387ed239e239c5ed932726fe359c6b186730cee1b046b58d470e8e49926afc1f703f235546af867500ba47c46a880331c831b3c9bf4daf805a539a6afcd431aaa34a602e93b2984f021402e8e10981317142de850697ef01a44874bf5a3d6193a5adcd6b1c9a213c9d3805d00ae3c7c77685031b39287e36092648ef73bb4778877b1dd1274e1178231051126ce0fb81f50ae206f23e5c6490c9639f40298e308c9f19cc35144f783ee07e497d42418e5e4c920f0c62f0dd50716009801507a217043609366800f07dc1e583d103ea06f40e281e106d500163e580071d1a352427b8e7d00a638c415880471a2e00ac120882710561fcc3f6864f1d123a1426c849d019a0014042470b8e161a7a327c0531a9201441e183d5059638c474682b11b5e0f0c1e887931d2a0d241978c0c89ef001c6a48e8d0f96193c26d84f7056238c40228d17005626cc22a887f110e21ec3f7804f1b5e011468b81f703ea02240e381c9039e376473c92bb037a09cc1a685711ca24aac74049b389323a1227bc5b50b8a112c27b80071a923a3426d83c307aa0b2c61448ef89ae29ea003c0071c391c8602c81c90101196e1e181f307a22d6c613815d0cb6301c369c39f0681196e4778b5a870302c4066400787860f5416587cb000e34341c080471c1616d42e2804709ee0abc3904381805634140238045008635449768d43070235743c98d391a8635441e185b507a217046b383490ab2196a1c0c8c51056479c7da8d58800f001c69f414d8f26359a003c14d055e01fc00387cb00560f0c1ea82cb0b8a16d427a83810da61364a718ef51db2014c83282272776208c41587ed0a0604c46c6805713664f92369c5c50b6a13d4157807f07860f5416586d291ab12742818edc870317142da84f5029a0abc03f87cb07860f5416583810da704dc53d438180ba) (q (ReplayFast.packedGroup 6 0x2a44974a0b83f207d471f8729015204a4380894a937326e44e8c2ab1bed26f61e183d109121244a1f8e3f0a9a153c1558f131b820d2419789b09287001436083c307aa196c162865913b124c623985c50b7a351c6a189311aba114c28349318922220683693d48d0318ec375438187860f5432d82c51c2a380400285c50b6a110c315863909e21b9c38483811aa2351c245868324f6358c9898fb71ab90e06340863907860f5432d82c5000a18ac2e285b5088613c43738e1501060f2ca1783808f2b0aac71c4381888607e40fa81291c16135c24583808d03171423992688cb738540fc81f723e217142da84f1045e020c0228029059e34fc0fc81f7045e011401491f11c16135c2458943070302a450642cf888a3842113c22f008a00a20a6c4731811020e1678d21029a3b6402e87951c02356411380830b8a16f4283838125e6397c13b868120c90e060a682cf1db234847008227010600141ea81f7078607e424784531d7a47c416242cf800a3804113814d010617141ea81f7078616f40fc82cf0992196c3ca85070d824c4c16291f1070209dc44084d71d6e22169798e56910335549798d468f2b07dc0fc89d123e2341a32dc2cf09923804113814d010600142e283d503ee0f0c2de81f91a0a135c68d91f1058a2202167c0051c02089c0a680830cb217140fb85b503f20b3c32d8d1123e213c41208c088ef70e7c143465b829a17142de850707860f5411b82c51c020014113814d0106114e32c8a0a859f00147008227029a020c32c83d503ee0f0c0fc82cf0926126475b91f1058a114c5058ee488a717142de92a2859f3804113814d01060b3c6aa805d03ee07e42298d4323e2341c6a88461810a1f9c8e7888508a9114e02e80050cb238041ea83c3046e00c416280850fd222943438a0b1ac50b3e7008227029a020c00285c507aa0f0c2da802d0ef608dc16782c508a613c475b931327163b22229c4531c021dec1e183d5046e0b140a68931137a307c02884610cb61e546dc493188860f0c1ea8237058a07dc0fc8931005204dc497493187860f5411b82c51c0200b40a681f300a2117c2338b5918421e546dc815502ba0224412823c8f2b00b402e86808ef73804113814d010600142e283d5078616f42da85c10ef60b14962865927162c3a3bdc02d1c02089c0a6808303ee07e48f887951d6e09dc1408e5b1d46016c04287e70fca1fa48e7887b114a115404586530ef61cac28d4795805a0174923805d03f207dc8f8802d1c02089c0a68083010a1f9c8e7827724d611e47d18e568d0f1c6428d44538d0e1f9443d8e0105560a940028227029a020c32c84530f2a4e2c4988b0f9c8a282e36089d98e5e1b92498c2a50b8a07dc2de85b503f247c42788881a626141a3cac2ab054a17140fb85b503f238ec8f884f126263b9496782771cb5114e7008227029a114c04146879c020aac113814d01060544229c05d00b6396c13b8e3a82a300b404240838b8a07dc0f985b503f235746928ef51dba00b4249843d00ba1a1c04182ab1c7e08bc8f884f1096e3b045c48a0b141a030c014804f1b8205443f3808482a3473c3e6815108a5020e6ae8d251dea3b74343805d092600b42e281f703e616d40fc87951c7e08bc8f884f1096e3b045c48c1f141a00a402782511b8232040a9815d01062204229479580ba124c01686808d0f0174249802d03ee07e426b8ec123e238fc340c88527bd0536113814d1c310b3e24c8930829b0b3c00283d5078619640a686c10e5e09dc16286e4829b0b3c13d8799029a1a044ec8d2d1a6a1a1c3ca49d993b21a1c58784991e121e9c7824b0f9daa1e9c76846818d761a024c1c2c50dd11a062e285b5029a13c4700800507860f2c3408d051a4234b468d8d190e32135c66b87351a6a10c420e8cc08d030b3c13b8e01059e45d40a683d507860b1490085bd0b8a14344c18d3f05561a024c1c3cb07a229e408c91d510931ddc1b64681a0ca391471a8dd31c721c640e684d7272602220a6ce01000a0b3c1e183d503f207dc8f882c50d021114118802900a200ac4248d431a72480469e805903924f240a648498b7a171428681f903ee1114118802900a247c4015884920ca36f49008de700b207249e487931e01212642491d504f6234e1e583d10d0e48041b64849894e45d40fc81f723e204644248e451b8e0aac2c48a42909307e40fb91f10e32212415586871c9a1e9c3cc8e4e90931adc53f468183f207dc2228231005201448f8844b005634146908d2d13061c6415586808f2b1e9c69846819a120f0c1e8827b1a320d049e58329104e302c42587350612107469a42cf9c020f540fb83cb03f2234c3408d051a42344c3ca82f31a5a0b5c33e8719161e47c4688803705560c14424884723ca23c41679230961f344c6908d050b8a0f2c2da83d109e2346c26b8687240234c41b98d0b06ba31023cac8d3088a347c73c92348f1719641e885c10d8219043ca878b0e991a0670088d3000a19642e285b50d02351c02d8b0f1abe13c468380850fca21ec96782411ac5357e58786811a8e016c70081f703f247c473c89d11ac62d6e0429261259d2c3e3408d471ab2380446981f703f212646a891f11cf24ba490089d11ac634e469e81c91abd1a06469844503ee07e40168e6723e21a0471692e9240236ac6ea80590392) (ReplayFast.packedGroup 6 0xa3c12b833b1cde397c3239202820300140808d1300ea223449a87811a8e396c9c58e6a8f0300146898075111a040449a88d500e6015433b8981005a35246aa8d3d1192358c5fb92630c8e35343c08d66930319dc0028055010a1f9443d925313020b5c9248e80930319dc9248ee491ab001402a8e891aba398c787802d16b522360028d1300ea040446a888d1dba3574731802d25e522360808d131302235470e86c1000a015469f8675249211e4683802d111a198c6a48d59114a1ca4876851a9a7f040400280551d023b643948d5091ab235477a84951db123266ae8d3d1a8e35ac24a88c8930326040168d3e9303001402a81011a2601d43848d511a8626049798e629aa33b746aa8ed9005a12749db4d438cea12549244d1b8c921152689c10120c524d649a84951303124c77a49359dba127476c48cb93023a047448e910ce24922080c00500fe01f4080828a83cb398c73593271cad040603f800500fa0a3c03b807b00aa00344658d130202364424e8d8c8203122403f8e1d03ca12744dd8de71ab2397ca1f802d01620b542a781011b7a1f9439041e59aba37ac7318935005a02c408087e503ca1c846e04d1380ee01ec03e80551a2635746f58d911cc624d468d4d1380aa01f403d807711de17142de8d430a1923be6c68de71ab2397c477802d01620b546894d43803638743608665003a1a3c320807700f601f402a87291a8635e46b78d370cee00b404287e50fda21ec47392c70d42367432387471b35350e03e88ef0fca21ec9608dfa91df4e9469f48cb8796001403b83d500fa0bc403d801b1c3a39446be8e891a9237647428677005a12749c293a51d221f9c3f287ed0d821a3c8e7887b11ce401c9638e7d1d32232c74a86470d421c2438340098012066a3ebc05111dd1d563eb87549a6304ac002408383ee07e40414d2d83ee07e431c863b0051349603590629a4317142de922d0009347e31786e49a3700b49d280b11a2704043f24d0b85aa07341a993e524c2096a54aca7301962a52684c3d5078607cc0fc80f101ea012c1634d0583ee07e4118807d0051330632b803f190349649184c218b8a07cc2da81f901ea03bc02684ee9817073404448a380b602123e4c4971145089e0fb81f9044d040611487f510f6097c12d81010c3e06543e44b59893a19dc9d84b0f85aa2a22521c5f10431235624988d493b3191435049d19376390475e49bd9d0a3bf49678e5e935f464421149819d121254740494390e6107a43bc83f10ed23be0fb81f325b523ae2e285bd0a191f6e9dd865b91d60c121c0d32312190b3e249938a830b0b5c98c92ce814700fc32b894327d1020e315862d005100e620e89fc800b020c1678039000a09f477a400581060b3c11889b900723af43248d59000a061436085c50b6a13c470083d503ee0f0c0fc827904ea0b1432d906526e6479447080a3005211143158ed90dce123433a870926fd028e8328ea707860f44021809b1b7a0d041948a72807317142da8083059e08c44dc84f11c020f540fb83c303e60f440fc8d3f04fa09e413a82c50072111401480430136028c04f834114161f6c24b83811b6a2934521815314e51f6e7608e3f055623ba01cc7db1d8238fc76e84d700720aac32b92310916250e8e284548fb717142de85b50b821ca43ca8943200e228c44386750fb64eec96249439d6e38e433a8849a776192c98447958922125c75b418581060b3c11889b91c0207dc0f9879504f209d44c088491a8635746b18d511a9a00fc3258497264e23848e791e508ae090c9138533064634e402181849093380404182cf046226e43ca827513020f0c1ea82c50b8a16d427885bd0a0e09d411889b90b8a07dc0f985bd03f207d422280290136028c505850d02520b444a188ef092e21224c0cd591d7a3bf477a906527d219c438a864929bd250e7608e391d9236bc47593ba926311142834849855638fa3cac08304fa0b3a32dcd59055641921c0c7951aa106ae1cb81ab10910b3e0418e0107aa0f0c1e5865b058a250c16782f30702274469f4381937a26ba167c2cf070224c24a1c2cf070238044988dfb05ae387a498c5031c210b3e1e183d50cb60b1470a80831c02001449882cf1b2e114c3fd82ab126a4eec41591e71286401ca744943938a26e249acd9105aa398a3fdce2d05aa35da167ce0112620f2c1ea82f10786196c16280050b8a07cc2de82cf0c5a18ec4d689810556030c7168d7700c2143408287fb106e276471692c11c7d0b3e70a8e0112620f2c1ea82f107020f0c32d82c5010600142e281f70b6a07e44dc84f112860b3c0148935137a0aac71c84971c7d26f604d8a70926b17142de8934937307dc0fc8443008e00a24a1c93107aa0e041e1865b058a020c2e281f703e616d40fc84f1059e2c3c0144935a6261432498c3d507020f0c32d82c51c2a020c70080050b8a07dc2de85b503f235546a38d37088a143449a8029008e13c46a88931262604e46ae493587960f541788e011a8e34dc16a8133126924c62e285b509e2354498984971ab90e062e285bd08e614241c0847307860f5432d82c51c2a020c70080050b8a16d44988c09128626f427889b90922122c76049b983e626e4587c0a30136282e5578a57019629e24dcc1f703f226e401449bd83ee07e40238029137a26e64dc8a0b0556))) (q (ReplayFast.packedGroup 6 0x118495882ef00ba330444242ef83f207d417780750251118602e84611c7120e600e926c905f001423980031c3a05343a3c6c10e5e1a142e285bd0e8e1c1a3e5ce1d03e607e407880ef09920a941608e310cae1e0622a91c524611d1e09285088dcf1e7c16082868d4f13245fb41eb85a20402015c02b18123874001800d03d60012080c683107100ae001807f0056096408041eb8cb21b0439786e301d61b92015cdfb0056000c00680050096012406081eb1c39112e32b93e28803195c9b542dd85ba29140aa8a5085bb05740ab8a4083d71a2400685c5078616f41e884ab038a1e7c286834111a603ec8ea811903ea07cc52b8a67152617c420583e704322064406820303fa173c2e9815315662ac42c68a4682030034002804b109900ae0808003001a00140258049005612646de906524021e7c32b8de71d4e1c84412936a820300340028049009a36d416e800d000a012c0268e39009236d4001802b2402377c02c93c90f263b32001c07f1c3a0404001848923fe26ec0f542dd838e072476241eb8006040470e848923fe3b0424c8ef483cb08bc0258028800738640808e1d03e607e40f28003005600cc018898116b603da001c1e5000604040f582dd0e8e1114682804d1d790b76080800303d611142008d05009a01240258e7d1d921c5416e4401800607940f5844b03ee07e420091f120ca3bf47428e5f0c961a9a200c4011cf9112e02a807d00ee3a143738e5e83d707ac0f2800308961d1e72f805b1d0a140c373cd8d29da236a225c1eb089607942008e848d4f016c487440180fe3bf433887151cbe016c4e841eb8006111468281010092012c324840103ca01fc70e81f303d61f9c8e791e511161a9c2819065118a0a949e241eb888a3414024804b0c92100404281eb0a061a9e77e93271c0107ae02b8d8c83cb000c08086a70dce0134024804b03ca380439481eb0a060b7432486a50803003447088e7239e47943f68457010a022402c81c7080226cc6d04401880220ba16ec1f51c7236d43258ec90ce21a8447088e723ca1fb491380890e423a7c0e38af11bbd07ae394804d009601242228e1d05ba38e46da8d850c96015c04287e70fda479447382430d420cbc33986711d9a3b440f58ec885bb1ca40258049088a01fc70e81f30e8e48ac264813501ea0a943c087e70fda479447388c5264e4dfc6d3867317b60b723c0c08500ae35ca3a3c1f5110e473c3f788e1010a02249bf805700b2071c3398d6f1b3a0d9c95d440182ae090a16ece451c9a39240f5c6c10e8e198493241e58dce0034353800303ca0214044805b00b2071c4d98dd483cb0404373804b0092013400986a7000603043f688e70f02079402d81ea83cb1fb447387e7239e111470e8e511cae07946d587290d821a3c5ed937f1cde19cc3308e730e8e19020f5c64b0fce479412188c507ca1fb447387e510f607ac9ea8b5924a61c4c14a82dd08011e0671c8e311c5a192439486770d411b9e3538003088a040470e81f703f2341437384c909d61e043e580850fce1f948e7887b119248ac71c8e57045e236c014807711951f2e0fb81f900aa016c014822f1c591e0600184451a0a01fc11b828a8dcf000c2228d05020201fc70e81f303f203dc160828a8d4f000c222810100fe38740f981f9000200ac0198031005e1e0468287290dce13ac07b82a5058238b40c289350d4e140c46546e79c7236d433282c104ae0ce414740038202387400187cb0dce00ac0198031005e2234613c4eb1c1522360f981f901ee0b0471c8da70cc6153c23846e78dce539c76c488b8992346c4c046e78dce222c3f38c26911738742e281f30b7a16d42e081f9239e47944458e0b2456132407b82a505822314a7392c4911738742e281f30b7a16d42e081f90cc613ac23880f70a9a0a9416088c5258a392402e86750c8e021499193808dcf3874360800d009a012c44686e70992037c44591cf1a363adc4c08e3911ab1ca4694488d8096003415280dd111647944628df691172234445932f1c2122360fc81f500ba016c02b8e5b1b120bbc09446e78096012402681f50dce1f9c042808900ba016c02c81c71d6e36e471d8e5b1bc619249f18af11d451b9e70e91e5111a36d478b8e390e12192c12186e7065e1984766488da39e1924a738db91c764f8c5ed8ea30f2e3ba23e5ce1d03e607e4740805d0f0202143f387ed239e4794473888d119203dc3e592ac919313242758e85245639f2446ce1d054a0b044628e308f0307cc0fc888c800704040fb81f303ea1e0411888c90006539c77286710e2a2354993864911c2239c8e787ed08ae0214044853300aa01640e38de303760d9475181cf25be36e246ace1d03ee07e475b8443009a00a446a805527612fde15280f696b70b04832498189d63af2001c2311c3a07dc0fc80010056000c0198031005e24d438a88d521c6232c03a802908863c5c6da82c129363b3432392031d7923562e281f30b7a16d42e081f9258a235475b493583e607e476488d51c89232e0f981f91b0a23546bb48c9820238740f981f91196223601589348f03040470e81f303f21e0433b888d1d0223249248935806600c473e8e3111ab13ac16080f6911b22343c048c980564922446ce1f0cee016c9284781820201fc70e8e511cb639ac02e87151a5238b433282c10096) (q (ReplayFast.packedGroup 6 0x2ace03e91749557014c93b4a93882252fa523c5cd0a2e181a520c5d529a927ce2ea855529a927c6214820f016a475a4e8c1770421273e18a817913e11eb620587ac937b098c95049bb8bda500a4d0c7710eea533a4c0c4690bc252da4b6c5f1231e462c10b83570f59250620b8127044915d63498575090d24d63dc88fd8bd21812477d35b09e123ae070947891b7233430248d381c65262373c6b70dcd232e0c7860a9193179c2e78604911b06dc81447aba41e085a2d2d18b0f5e1eac2d2835910c5222e2f78191042d221e2fd8885822e464a426c6050ff748243d647cb88264fb2396c3ff0de20c04396478b87e21e2a3cac3f1074209143c5d40d28491d1e3a3850c8a8f01442a3943e8f0317841074747a52201dc28347418d961cea373c0e107ea09141d091af05220f3c047809b0682059493a46a780960b0412b46878cc2287a33fc2712425194e02d92528c2b473c8f28fa4820f0144083450fa1ee17dc257865d247a23f42ee85250a1d170601f865708ad13de32e84a7270601f4237892305df1774260928e84bf01b40a081d9038107960fb81f903c9001e03d931b000d09061978242800f15c40034227a686097a0f5c06b1a61053632b86528007000c30a824100e212b427b8487029a1624056414d8c2a000c03884ad088a090468281f903ee00a411380051c3a47fc27b84870ae24d341e883cb06e6053469680830b8a16f4095850d1c321cbc22981c581ca1b8a0a6c2410d36025c7058e1503ea029424b89a113e625b40c78dce812f43d40564003800634340a680971c3a0904692800523fe38040f581c5000a38742e285bd0a0e142408c87010cfe17020f5c1f50b8a16f40fc85091a6204a20e2c7951db2123475e414d838a386204bc1c50b8a16f424480970c2a12cc120814d1d123b7434381eb1cc614242e285bd1a620bbc28341eb8d0e07e40fa806926e2364469881eb02511a1e037806b1cc64dc46c84241801a0104002414d84820534343467f83e607e433f414d8122053400246879c3a07cc0fc8d210cff0b0407742419a4212242e285bd029a090492085c183e607e407884c901de0a940fb85c100521a1c32486530cfe4192343cebd0cff1ca44a645c183ea08c4831929105a2170432586531d6e040472b45c18b8a16f42da85c1258a38b4080c0690201194e01f8780848338c473e803f0f9505362e285bd0481025e0018d0d029a025c002414d9c3a17142de8041029a09060958508838b1aec00183c307960f440e282770f2609f413d87990686345c6978d111a6a3464218832b083a31fa0e2c2411c3a196460486c10d0a07143a384530f26001416087890f3e1b8c8ff828701ca1c1c056922f05a2071c33f86531c2201a46fd467f9cbe41947828ea71bce3b64780867f2449194e7058e111bf6122c080461580063432230c03f0cae48c2120ce1d0e5e30220a6c1f303f203bc015c6df01e1000e70e814d0056000c12086150b8a16f423080750a21118624484608c2b12243a38461800a47fc55542419c3a000c015807f04821d1c22986e700090906604802b888a00ac682800300fe07dc0fc824100ee00a4117884c84833874222802b1a0a000c34483d507960bc444288ea829b09040a68e1084830904700802b000638742228d0525ee185423086871c16111468281f903ee00a41178653006602143f2887b259e140c3a046538ca6395a343c05b1bf51186222802b1a0a118402d80571af111861e58445005634141ea82f11c0207e40fb8615005208bc69682410006387497b84610e5e1a1c6c28e5705aa1aec4e74687845e000c70e92f7088a00ac6828e01006602143f387e5239e21ec329868709924e3c22a87fb27b91a1e0018e1d0cb21b8a329c1f303f238b434386a71981185612080031c3a4bdc222802b1a0a38041ea81f3079607e402a807b00ee0bc43c58d9708c20b0414080f70992221c01980850fce1f948e7887b11e211544de86530c261e3412f8e751cd6185439586f6910f377c72b8ec91d3e19f4931465380661154309865304be39ba3c5c689110911863a084611d7a26f401994ec8e8307cc0fc8e451d9200c46608085054a1f9c07b91cf272111860f981f90e32118415280f709921a1c967937910651a1e7168e5700621d049c74461830a38b46608e5684831e2c0158e01029a0014343846100aa387400186591aaa00b404287e510f6418c03a8e5b259e0904772478b805638040a680050d0e118402a801d1c3a000c32c807f07aa0f2c3448d0500f601dc9c182f10262341c04287e70f16221c6a38d3d1a6e342c6a6488787a20f2c1b481f5110e395c6ea8d790876135c058894114d24f3454e4887911a221c6ef888b1add1e2e002801b003a38743c588ea911b3a7c6c0888b89ae2c3a443c3cb07a20dd41a98d0b06d2361426b8a9c8d0f015400e8ed91a0a01ec03b88ee88c31324002801d1c0200ac70e800300fe0f541e5868708c21a24682807705e204c45438d97110b1b04417c72f0e0d11860028055029a38040018e1d1aaa1d1c01680850fd222942304687a46a12c400144618d0e3b920a6c003029a00b401784611a0e4ba469c4461829a00c46fb8e1d0056053401981f303f20b0461380f6829b053441784731c3a000c32c85bd0d821cbc37186e5099213ac15282c101ca) (ReplayFast.packedGroup 6 0x2faa9c5c6ef01f60bd212ac17504aa0d1a9c2cd670f5d4e0e14e947aa70308cc11882f2a6f350cc1af53738ed61ec29b5c3150ebe1d6c6a452ef8f4a4bba382c7030e0a19028f7d1ef254d4d9e0d981ad00510d6e20285f10f5a0d6c10b43498f460d228f7c04900960d1a363c5dd23dd03ce2d884c701e502ee05d86c69d0b3a149a14de78bc20fcc6f3535b8d721cf29abc52d0b8d39f61f981751cf94d0e1f08424a65b206c98fc80703a530865ad83f303e6178496a887d0dda308469e5319845e08d41a14ee18e9e052ca514dc18a1a142c2629420943b10547704a1b9436287401443598ec23702170c35905c14c5e07d86ef1c69397e2f8840b231e462c72f5315868219a41a253098eca15e297fc41506d54bf626385109d8317ec76052fb87e605d41a3804b04114bde03d81c09dd310547744d5d862a357268dd18f1a354bb6377891f0f614b7e75187a0a5b70a24148806f23b5377e021817e856f377c15b45a58812210c2d24e7982e239e2962c16906894aee14a82b2a54b135461352a38822464a94cc5dd09dd4a4e3af875b1a8549de2fd9300a30b10448c2526d8bf6466a934c6b70e7d498e6ef82b2817b170c05e84c5275d49661d08d12a4ab46c421152538a421eae2f787aaa4a30a5c1635241a7ee075a912c5d3244948b60d1924aa453174c1f1922582aa0802907c06b00de0bc219bc3cf066e0b1a901c83923b5479e0aa94a29e030fc41288f00a3bf0054013817ea3431a443834e678eca0624733518d8b72035405f50e3a1c6206a8bac52b0ede43d63ad8dae8d93516c3648640a1e31ecc21b4e63881617c4731947ca1df41f41aa909e9ddb102c77650ed862a0da2871c80703a941ce2fd8fbca053064c80b402b80560b127ded21300e6464a7dcc3f102ea039c1044fb7a31626ea7d4d0731f520b7c8454fa58d5619027d1d22125220b2a7d0c47d0bee141a7cdc3cf05893b1676281ba9e3f01040564d518bbe354278bc14b06813c4e2f7840b137606647314f0f866a0f6a785c85310153a462fd92131d22464a784c3f104a205d41a04f0580da0702780c04105893bf63b287b09ddb0a5c178891501f61bbc7768a42900b22bc4024ef9881e461a77ad18d1a413bc603790ee9ddb4634a3e4ee9836650ea772c5ed1a413b863bb81b706d93b760c783609d33062490940ed81da3a626b5c5df1ad53b660c483729dab17c490e4ed181da3b362f093449d7b0c5471c91a50f463af2764c3f906f6108a762c31702820d02760c3c7062e38648c94e738dde39ca75ec315234a104c3d28d489d6f17dc5594eaf80fe0a42753c76102e60d1a751c7650dde1ec274fc0c11d3309141644e958d9a42f2748c19d1c313a363af824d068d3a2636f82c8853f0a7c3644e8590ee5252740c76528bd39f612583409cf3092c1a34e7582e20d02739c0fb260139be131836a9acf359c4904e6b88fa142a733c7ad1cc7463410b4e5f8f5a4fbc10b4e5b8bf61c047284e5790e61092728c1272601393e11a8daa9c9b09bc48a4e49a8fa477c5214e459c5238ac8d24e418b5a510271fc5c9233d38ee3d2829b07b538e61f882530ebe0d0a71ac5f7260116962d282e29c63068c9ab4d9d81da3672716c19d2859386609192a49c231adc12282889c170c2c4314e01880e08626fdc125265937c60fb8317234136e60908db89bd709440b883469bcf05d4a5a4de3a92a377e41f88109bb34a44006928c9bab11742794dd382ca05d40144dc7a36210926b9c5dd1ae537061f992928a6b464410c41db8a6a076a59cd4cb24252b9659c819915c936f61e783c1068536e608d80289b6b05840144cb5888e53625e5d2132356070258bcb17196a06445e54daf86321d323aac75517b51b2626286c89b570c5c0144da78ebe1e826d0c6710f9136762f082109b37099409082f49843059401445c58b6a171461084f481e710a4079820e9b2f012c95340f3809203ca6c8c3f3041e10a4024928c86930c641ed42cd859a0d226c6c3db236a0a6c3204931888e24c26c4c253059136164d7921c9b03237c91b92729afb464420f4d79809a11c26bbc01f038135ce22d84ee854702ec1514d6f84a20b226b5c179042127c62ef89f09acf1f842114d638bde08626afc3f501da0b2a6aec41507b52d6e1f98b5a9ab306642f782169aab16fc2774d5187e205e407682109a9b09341484d498c82351c137836a859b0f3c1664d478ee21dd43204d438df21bf43204d3f862a152a69ec3f3085134e612282908dff17dc28646fb8df61bfc3204d378812506a69ac04927b534c601d93c89a17122c9a0472d8f6e1cb24ecc05b1a15168633b89d885f3168417c4d2f8922480a696c675270104e624b81389a4b123494c46ed801e1bb24e7c761139d260633389809a431024a2548ef898223ba578c5e7234d13de57884f68c9f191c32742418caa090268dc5ef29ad1c8601787209a330fcca134d1787ce503a689c3f12849344601d93ca8a4711042914313845a0c4a25fc43f097d20060e5880094830fa452047ad8be21eb24ddc4051375341e2f993009a0b17649a24c27807e4e3a4d9c07b13652f6e01e8bda981301b49f34bf787ea4fe25adc5df2811242e028890a96b301ec9d0487d83e621f2587c3ef041925062fd89408d4f199435341078cce041a578c4451a09))))) (q (q (q (ReplayFast.packedGroup 6 0x17342e58ab89417290c52540f581ea3e2c84090851e7e1264505556fa3d211a43e78667068d55b6a9e8aa6aac355842354d1b8cba11ba35cc6b91a3650de12283a10521152ea1b92a7268a4ee42388347051a18940bf80f900ea476c18b854b283955ae2e58cccaad3172c560556787c22ebaa1bc24b00a20d1a1b1c405286e0d8aab2d191268536862f483ff242d346e35c80fb0f661c2439c86cb00060e843e09549051e0a4403a824b2aca12dc22193b90b32161c3c2878f098213ac68d85072a9616dc2fd8da11b5e533c133955b14c9559635c83a10522092c14780752a921f0439c86cb000603ec3d98709088a11fc23e85990f1e346caa585010bd21814466918f148629ba280c501088a01d40938e190cfe06b48ea4d1b81f6557c05a811d023e1bb4a928da11a362992ab1c40d081e4752166c05305990cde1f88336943317342e58a18909b17a4426556187e605d40268208aabf0fcc7278345068608bc6e9555d8bc213baaadc40b11b955660c494b0aaaf101ca585333845e4cca525ca4b14c1552611795489b433e2c6d084a5059d55568f483469497292c5208a689b43421c7c59085211636848405553a76603da68dc5eb11ba547c2038605189a2bec68d88ccaaa3037c014505b862e416a97cc5dd05de478498e848708ce14a497c46818c5a1a02995c3172655078631281e0aa9f173c2e68b92859f42148458f3f059e420aaa6c5cd157936361f88d8caa97173c2e58b989b6b01246da554984620a1aaa3c0f7026d55164068a409b5708bc33286eb07e20aec1288daaaa87198c2344d798cc635e2aa0c3e307c22d7aa98c3fb2a29205e40b8216a96317aca5882168a6b0ff429a42cd87e2013402882cc94cb54c4532553f80e601d4876553d95120bf453d553b8b9a2f92a9cc5cd199154de8da8dab9b560f6a83cc2d905aa41e2a9ac86f0c0d3b4636f8ed0aa6754cc46e477b848a1deaa99d51f080e100c61e478181c61e02a98ca6105fa298aa97c5eb07fa54b63038817043154ae4d78218aa53101c46e552787f64d0c5d755258b9a172c675552381c204daa90c211005216bc0a4551f8bd60ff4a59551d87c22a022afc5e70abd35de00b8d769c93462c8c7829708263922a8dc5df17ed54661cb80a50d5a2c5aa8bc5af0e99069e08b81a68ebb1d643ae51f9898203948fc5515948246c49a1483da8d220f4690545d8be2463c8c58843042e1ec4171818928b9544e20a8886aa23101c445550d8816063ca8648858bf61044442550f8baa345aa86d3791da9542e1319456a38b0c34a7c4b1784d60a3a572cae5162d3b762018edc880347142004023a9ca008c3205509872a098c9ac87caaa0f199412b4beb9556095c33284ee95cb2fac57253d9803e0c6c9ec4e8d87423a32a82c0e729fb05ac104541d803e006409440239072008c09453b788064eda874c5e102d653f2175c19f05d53a662fd8e9896731d84a0e43258bf22ce2102c1ed064a43a41024d9d87ea36724e8c5df07ea039c4e8550388224b8aa80c6ef26e710149b953df88264f7aa7fc2df220953f6074820aa9eb0c6ca7a41b7836e2502a4ad495192d48b670c922d00511d2e349874aa9f7055ca514edd9036215c76e54f9852a0f943e94d5f8dbe357a76ec30d06f23b72a7bc6250cca4b6aa7ac39513790cce1bc83329ccf104c131840b0be226f4733836aa9e733c461886cd1a0553c61be8fd2a9c3091ca7054ed872a0daaa75c24905113e963588fa4a9d30eac35b828ea9cf0b1436086650dc55396010801b02510d861bc8360a9c7203468b54e181d60b12a6fc7b328454e662059398a9bb0c741b554db84c6104c77645538b5a154aa6cc263082624529c2c3ff270914be297874ca50710149b9876b03264a0a940c40525020d8aa6bc7850f1e1d32986d30d050d53563b187a0a9a31e8c18f83daa97f007c00880f0a96f463c8c58e488f531bbc3d454b5881e49faa28c40d28a14dce2f69372a93720349e6549586ee32f2a47c37d24aa345aa3dc247013e0a42a2fc59915654fbe1dc830b27dd512e02080f0a37b10448de5441882249fe1f6927ea877064c1dd54338322074aa17c021002603baa13c6890c8150961df836ca1d30ca419390e905650c961f28324a81f098c8dc540d881617c42078263071a5034a07881f0f66247c21883bf07820dac75182f2a843463c521541b8f664a12a07c41304c60e34a06881f123e1eb4a3e87650dde523aa06c38d081617c4521821701f60624a01d4030f9550263e09284a8070f3c4de53f98e0252aa98fd31f101d0bae18d89bc81770bac05d53f7871a10da192c80b1022218c41f8324a313098c2089188a7df0dac12c82e2864b0ee419282b2877710143b5928313750a9e15383baa7db09b417853e7863a4f8e3ac856aa7bf463c8c58e5f079e39229eec65f05914f6e36584f2a7ab06cca4053cd87ce174c0ae8200a7970fe42114e49881639229e4c04302f935662018d58a78b203410053b7833217bc1b09433042d1d763ae8640a767012c02483408eaf3b543a9d2f11481185e3ab86170ea54ec61f082b4a75f00340bf404f868a013c1a14e75849639d24b6c40512da202a9d2c5f10816085a9d0c40b12d9290e2058a42a733108c8c88ed4a7271c049805391853a035c975538f8cc21baa5f5c193031e) (ReplayFast.packedGroup 6 0x1b7c260844508fe1294a67942f09e12a963c78785017a04a43e0905b0f321ce4285879d0f6646dc18a92030b0e1bfc2b884c506de0db41188aa50cca1402901ca6f2a9e17ac30288cd231e2ab48f7ca49230a2b128dbc7990e721e3c3c280bd21c236bc285844502521e743d98a57090646dc1f8931928b546de52b86ff098a3534375518587fa222a87ac079253d416e05e85990b12142c55994e89f230ff491c4dd99566142a6c8c4450dfe121499f4d798b76170c2864cb5a99e268487a4a6580f6121a41cc8170c0d1e2e34b86408a972acc14744db8042350a18bcf131951094e37f848682e713ac6bc4129817a17ec0b983f110721cc438086fd0df2048c09484db0f3a1e3c3c285930afe1e2c18b825326c614246d784470c81136e094883902e60fc439881230e6617ec05e85fd0f3a136c95893630a1255bc223878f0f0a1b246d78d4289b70fc43988123088a4a4c3c584db04a6152c6a191750b3504a62c788390e661cc40b985fb017a1e743c787850b322994958812894cb1e2c128825307e2048c222848109b6350c19a852f02fe00a493a80d50595136e1f881230f160d1412984da8a970774925431788ba29942a58345078e0c5c6ec4a0b8632535a41cc3a102e602f42fd88391a711b263af86c8907332d41f886a90d5e1e0c3c687350a1a048c2df8daf05350b36166846a8d93094c336429b8c820a6c364454b862a10549ea90ec84e317a490c41738bf602f4138854b1b221ccc37e86f90ec215fc3ce87851f224ac49a593631b5e282c0b98d4d10713e462bf85fb26fa01ec10f4d91817a142c3ce82710afe1d8405e85fb2602152c5328d910a19376697b821c9b2316fc2d88a0a94cb05cc03d924a941755542ac49378c4a121a2a5c58f04e105ce0b98169236e492a138c5fb017a09c4398850d260213143ce878f0dd619942a5493387d20802138c3a10bf602f435b8291049609c43c7919324960f1c1de834503ba03e23fdd535123d19fe3fd860684e30e8435b8d4d051e17ec05e85fd0f1e19fc138859b22ea22343cac73926aa1bf437c920284e30e8435b82910496353414785fb017a1ce413884c125621294aae42718dfa17ec05e8471096e120413891928cff34641e391928a97464c280c3c7077a0d0a26dc3191a8511768ea888d15650ba626d8f9081eb05140bf40bd817a03d43999436825312dc3c793b90f15048e117957081eb02f437e87010e661cc407d83a102522d6c17480f516b655b207ad185024604745ad82e90a0a163caa4828f0522092c9eb867f23d24d9c07a8a09126e0bf44994129874202f437c86fd09fe1c0439987310a02152c22e85c525aa1bb40948075051d152e07d87b32a4a282c6ec83f31b2208242d782911a9a0cd4a6b80228a030e8405e84ff0e661cc408e81230a961e5422ec45d0a020a4222ec5030e661cc425b845d0f0a1e3c22191ef268a16bc6d793331a851e566f3955d08861e3caaf454b874202f428287010e661cc42fe87950bc6152c14793d72986466c2cd454b8a0612dc2cc87850f1e152a3cac3a1017a02ec39983f31b2216cc6ae93d7051d0ba627f85dd2532119c9539344859f0ffc90640bd817a0e8416787351a710b3e17487610f2a02f2092c5bb0b86141a05ec3a105d21d8405e82cf024a047c5ad91ef14ca13042ee84f111de13d422184670daa393c9c085930afe153c2a081bf068e416c8f8538188264e043c2856b1a91299617480bd2af90b3e1d082e90ec202f43e08b5b23de539407d87b32afa13042ee84f111de487c27a84430e6a1b543c285411b5e533c1478aa504d60b3c5328ec12a650b3e1678f8aaafb2d6c07d956d8f66553c50552f987d649c2962c28f00ea55b2760c5cf14bd36ae2e78b8c94af29bc562817b9e262a8a05ec3a105d217ec3b080bd12620fc452b8343068e08d40bd8ec094af0fc4091811d045e094470c8e4f258902f6174876107422d6c8f78123023a049c2fd81f51262295c26085dd243e4d14283873525f20f341e280bd14cd295e17483a102460474093957d16b6553c2fd89310f8207d43d9857f0f321ce452b81e11c2e121c147829122e609c46d5557d8b1e0ba205ec5fb2426048c09381f5062a530c05e94810a0d35ae1f98d6a9abb07d46ae557b82fe0d1a075c0eb059a13ca174c2e9074255e635b8d389bd7374c214433787e209446f58337068155de1f18202aae308cc163555b8b9a172c6634d978b9628aa533d1d5051d1ae633286ea8a034e7caae8d9709e50bb69cf84f285d31ae453384c10a020e8435b87390d961b6c36a80032a920a3c148807505d2092c9cf8aa5250e141c87c85bb25224a9c17683f31e1e34f2552c4450d2e2acc8ba86408a03299c26085fb0a0e0e8435b9549051e0a4434b824b0a01299e35c83a12ade1adca9287c101f61eccaa4828f05221ce4125824d03c21bacabb8aa521763d14851849b2ab6299a552d52501f655c42898a672a3e2a92abbc5fb0a0245caabac05d1a4954861f98dd31c9e5482ab6c28f0e7207848ed55318d96000a505c5e90c0a2334467918f101a282a995c52d26552a1e1f083ff05fa109252bca572a622a1c2f48605119e2034520956caa6329ec2898a78950f0fa4aba8513154a54c454355759b422a9a52bca590a26295aab9c513156d55c6aad8a689e7f)) (q (ReplayFast.packedGroup 6 0x1a3c97086411b0e19948e18d9509aa363a6bdc4450f4a1e8c1178d7b05b239b434792e10c82396433291c31cd213547304c3f987e02a454153af84ea09fc1e983cd06d6245a9b7c87b079a0f4c7298e7b0e4a376c9b7836b1d360d5404592ab00c23a0c6bf8917895a15c40ef8916a6df48dc9a6926b1d051a8e13a828311be4dbc7458e530cee408474b86a30c924b2473f53ab8e263a0c3478e92a6df237c13f82750506244c70d52e18f4a1e8c11784430cd619026c9c2d50a06364a830ce6506aa0f5c1e6868f05e63c4416b84ad187d244e3d287a3045e244c22290610cd6190434793aea0c311143d287a3045e4b84320866f0d1e41849028ecaa5c319943348f270cee39a4738871d26dd3c9e48690211e35244e9d789131e523c9c16892e11cba39643248d2d1cc14b8681081011d723bac9bf87270f1e3bca793cf291e4e3a9475086491a5a3aa2794c6750cee3972793c7a51e4e1a349d587069e4f40849da92e11da63c9c9bf87270f1e3ca2970c355279e19249708eb8a76b39749998e5892271e943d1822f088619ac320866f0d1a244c35287291cc1244e9da806912263ad4964864f1d65244e81092c91e4e244c3948f02a76b40849648eeaa75f48146538efea73719243238ecea7070ab4918422780c20b5411353818f7251629a9c7c128e54cfe56486cd15794cce324848d25594cae1f78208a6330cb43aa42278cee089a97dc155263e4892962c0a502694a4e378920ca4730ff42f59218a46717d42089212a417063c90e8379265947b626091eca40748cc04051ef81c613ca8dbc6df23f1462603580aca2e700c4042514380b2021a480c683120143e6832914320b70cbc7f84dc79b8e45e2753c7fb28b12aee2f587b50c0e48243d64ab5956a144c55d4e7987d61404218467f8bd219fa557c519155d20a600c93ae8c2f20a430b4e4f83fe38b68e68602864b10441924e11831e100ca584daf9a2e4bc44454d91861a50ea6a6c30326853466181842090db0a544368d20996b0f9c100425384a6142a552c4091099299e3f0842694af0e348c44a0b87423842376c1f30dd910661f1841885d70e4c17549f3873e39e24e7c1631c591c0e1f989ce848300ec120452f87ce533208fc11f27050c7e18f852e853f1c0c14f43d587aa000c36583c3059526662f893f0931700fc9cd497d8be252ba3cac67126a51cce1f489f28b6f01eca40456b880a30f2079c3e301e502de1d080b689b707dca6840bd822e04d205bd579016e1c0439987310dde02f43d99333051e3534148824b09b6045c089810d09fe4f5c3ca83f30b6e273c221955d2a4a15aa3cad3d7062a02f40868113022e04dc3ca80f68b6f0c5437c92931a8e16da3cac7010e621bbc3d9878f0f0a16dca6285c90ad516de6a1852f005115ae19a840b0812266219ac5e9241618120b4c57114c902ee1a19329068102de05e84db022604342b5873526660a3c148824b016e111434b8e4f00521e3c3c2852f2abe533caa340b78bfa02f405d84db0ad61cd4148824b1a9a4ccc3658003021a044c08c811701f61ecc3c78137016e05a40b984b70b3617dc8b9850709821baa0b4c0c1024a4a1c2c78b5b23fe17a407b84c10a0e16dc2ac833d066a05a40148a0b0b9e265a2b5c7990e710a8e1f4820281770a8c37c87330e6202f43d984db01f6045c086839f051e34e46a6829127ae02ec1258315276a1e3c3c285930b32346423785e92a9604dc06080f728ce16bc2d985b50e9a49943028a0b119a233c1de83dd231e20349c38203031225f4305898a88ff0ef41b6441987d23072151c3a3017a11fc260856b0d6e4ccca7487390daa1e5407d81170232044c08682a30d6e1ce4365800328c6092c26083a30f821ecc3c785930b321624559939f0bd24a1c092850721f2467c2db80c12a96106418a9519196a1814467880d14160f74101899694171814467880d07b60d141fb814b296607fc4be44198bd210648ed86332a6e0f743029533119e20341018b528f2b142c37f945e8ad7039487d86df09e60b2435a91f9273d136e09a80bc88ff0e8cabc83a3017a1adca7494630e72092c0f0847f00fa12062cc8589090d11fe39c8d4d0dd618e4999850b22e60464089810d0b6e4b140148e4f02c2067c0a4412987463a9a079d255040503ae0b0932a817b02f407987310e6603ac1f9878f0f3a4c6409484c10bc25574a628d3d1a9a242c6a19363141504a607580f302522d6c2f486ef0f66549423f40eb8f2a03cc37c87010e661cc43778129017a1ecc3c7879d0f0a2a942608a57062a12041f880eb1c720d1426d817f01f2477c297926506dd136e2a7929889030c542f487310dde1ecc24084c10bba4a642b59345298a119423384db01dd295e5528a570bee299c9584aa58bd2553c23f479581e61ccc3988aa507e605b43c7879d068a0c5418c94e91a9a1e52552c0f30dde04a43d985e90b261206aa5847f8c0a23348c5947d14dd03ce05e85fd0f1e1e7482d8aa503e62d6c97d80f309821bb437f850b0b361114240955e81e71e3c3ce8aa507e64c6497d8b5b02521f0482d87850f3202f43d985fd2a4a142c2a990e10e72111469e8daf02ca36442cd847f28b603cc28685e50c0a23348c78aad23de29ba552c7850f3a1e3c3cc80bd0a16154c87087391b5e2a9426086ff0a96) (q (ReplayFast.packedGroup 6 0x1e943d184950aa2110c33592650e4a1a9434a8e87240a3bfa34ac7290e263a4a2a8c49500ba0cec13985511d424ccc01986ce8aa3017469286a31d9e1a540e381cf039a36dc6f0855110591a5624a867500ba11e444987ef01110d9e3d1869506ce1de2351c4950cea0174385465f91c21a9219dcdfd067616860458d0e86771c9c19d85a1092a016c966464f8c92126c97a45a1867621ec46f88370fda1c9c33b865f0f2e1684970864f00b6191432386a31dd63c6c24e8151094a47fc6b4464f8c9e127435087292755193e7438edb0d1e4d4477f45a18cbe1e5c19d887b11be20dc3f687272736168424e849b1d7d168633b86a10c9e39fc3948ebe88af0b04375433b80b61c9c19d849d092a3a1c96092cf1dfe3b6c2818d8e86771c9c32f85a11c06115c3c8833b1146242476b433b80660cea22bc7270b42115c44488a380b61c9c2d08e0311be4b3c9608ecb1b0e140c8358eb891131c9c2d0845711ce1fb4327c0331145115e9cd93ce867719243d1833b0cd21d8c299845723824f3a2d0ce0300b61c9c33b865f05024b3c3278eff0e52168419d83391e3a3724323802f0d331a8499188a28b43016c96792c11b3219ac221867704c21e942e183d90b7616cc11786991e421d2c773930702a202246b286a71e32168446f92371202064c6f9807311111a6602d92cf258236649708765258e1a646f9807711124ef46b2488980b61a9c05a8f1923e216840a088e71b921fb401780848c9f1c9c96092e10cee016c130865f0d1a24144448151122630d4463864f187e31cc3538ca71ab531ce6538efa987f19ac3d2833b048a3c6c6b484eb0dd530d6393805b26822412489c05b02a20d346cf8f071ada1ca40428089005e071c6e683390d4e434c2d088df246e24042ad81931bea01cc8f94905a5c21a3434792c11b163bbc76d92c70e523794983807300b605440428d57005e02d49f08dba918f1c742d047278cbe0a0470d465f8cbe1c9c70d48bb839e370a400c1c72529197e356822f0cbe1dfc4638e070f4a1e8c1e683d325c219044008e5d0f120dac777835513f5086e3d685f1043500e621880391de52006400848f1175200640087891da520064008e58918f1c9c703808b045e349c32f86ad0f4a1e8c32088c70f1234ca463cd1510030f341e9876506aa0dac4fd477f8f4a1e8c22294268e4f022c34d828e8e4b125402e93408e23127475f470ba52e4082349c4971a4511ee24d93ac861348dc997425b8a9e4e7a12bc6450e15022e13a827f0116096c12b847b09124d3439292e1273e4b242a783091d4a39743888de486134d34392854f2592124435183c507a60d143468f29079a0da43c287730b2610c418488df10f61a4c73d8e551d62365496746938d26394c6eb8dad1ce239dc0e5832d083a2c22349c069118e376c9678df286131a4c184869e8e4b3ca4400848d1bc239647508e7f0e4a21ec46f87850efe3b5c9cd87270d3d20067948ea51d0639746f28eb90e4a192443d88df0d3e1c9c3c28ef28d271e8c3bc87850d1a1a4c34f4775885e1f1a388ceeb100236ea23dc25704b6022c13f82751c2e380c7038e271ba237f424b87290ce61c94706887b2592237c71186470d3d0c2674987111d39095e045848904fe09d41e683d300da095c98d836b0ae2245c9be8d7884af09d413f808b04b61224022830908f64e7c91785730a9e095a184c489008a0f341e9830906d6097c917825708f711ec24884971d7111ee76d848d1d7d095e7948489008a0f5c1e283d30cd64e7c23692c90a660d1412b941708f6124478386a31d5235ec7308dbf1e060d543a18261065a241223dc3c507a60d141e6836b1d4a3a0c72e8eef1b763bac76d8355065a1ca4639430987ae0f341848e831cba244c34682f31dce0b5c7418ea5078a0f341e987850efe1dd42188ef31dd6097c20e8dbb068a11ea489d2e11d72125c76d43099e521e8c246849106124b843bc8e7f1cb20d343c2877f25563b5c351887b0e4e4dea184c7750d1a189402283c507a6097c3c2877f068a095c15286a31d0e3ca4349869f11c6212c1848913083a38aa489ce551d6236540c246a38c8e3c0a349c7270e2a3c9223dc32d1869096e1418e1a811709fc13a8283079a0f4c351887b01163aac7328e8b04b637b423d8edf269a12b478a836b20c205a223dc08b05061a8c13a906b1cc9096e03288c706a64b3c76f825b1b263c42045c6a3246e21ec13f827526de022c73692c10cee11ec6ee8d710d2637d41aa92ab04ba379416b85031be51a4e9a6926b1bc911ee33b9365258e3ad49a6926b1d49022e13a827f0d464dbc48988e1239e022c33786771cd23ca2045c27504fe1a8c9b7887b0f4630fc73692c104c20d34045847b0d2615dc3bc447ba46e21ec9678261069a1e8c23d87790d1a49ac773447b8ab611ec709408b8d4621ec967827f0116360c758850320d63a92045c6a310f64b3c91b808b1b3e3c84281926b1ddd39b613a8dfc9cd30f4c1e6827504fe4d341b584450f4a1e8c11792e10c8239643348e7117b636b42b8825e987f30fc9a682751cd130fe13a8c3f1cd3384c0348dfc9b2b3a940348e549af739840348eda987f09d413f8c3f1bfa381c1aa8e26987f11141e983cd04ea09fc1b586a326de21ec3d283d70f4608bc9d782f1187e35ec96082d71b32) (ReplayFast.packedGroup 6 0x2034151463989ae13547c9463382aa34ca315c3fd1a990ba685182e92179005651f8ddb0c6618e4383862b088a111c221801502324d2c27884ef01ca1b92127c7b51bad005637786390c661c1c6ed8dbf125a102c2f8801514721ed4482891f103e21bc12785990b2625349088944849f249c304888b129a161c4a440159b7e24b42228027003a005422185f30bb220b42cb85950b0a1b2c493893f015a25240de8191000646a41278de49bb718cc31c8707088a111c6ed85f30a1204644aa4ddd8b2a28526edca391b06228c31986390e0e36fc37789ab1baf102c19a4dcd888a110c8a9915d091a45aa6e2c14b018207fa6e1c03907ae0f141634dbf888a111c2fd81270a1136ee1f7842e9ae3173c6b84db7a30a46444df4db1872a524a6d6c78b088a110c85190b1091a42ea6cfc5cf07c648e255ace2d27991e5e2218797215d263e2e785cb131d25364a68519127d2abe55a8517155d366622384430e5e55726cac37b2011364e91281552481227e44f88d09b1f48542114d8baa8a233a6c3c80d2449360e2e68a249af7055c9054d718c0647342974d6da84a50426b5c19325f535a620a81a5270d356e07081329aaf098c45ac395051114ee9e688b50a7534ce2268fd49a4f111c22185e101c613c2691c0e31ad5347622690a29a2b178407182109a1f0e148754c7387d631ca66bc5e12911329e2478f46990346c41004c73862a0e141a24c3f8e1626aa61ac315070a10341b44bdb882251c23cbc44521721e5c24690ce941f47343044a0d945605544bc493188120cd2489c5e9270124260aa8e4e920b51f4496490188224f1a47cc40f24851ff647c87fd0209231e849841d210122ee2d6842884af19c412b48a9a66a14e2453c1192a11228e51f87b5147120e62f584031071224e0aa84431faa11147eb84890e121ad444984b71fb6203c03f86750c92201c0e8869d00ce4a5a449c155088e110c91281ff07d203048e889c89113409c84e4883882e464a416c5d9298920062f989308fdf17cc2e34797888a1e5c3cc90b88f2f1e5c24787991e9a1e243c9879f21ba436c84f828304fa41c483e90ef007e4aac8cb938c8f2f110c3cc90ae8f171114221878b21421244852478b8916125c8594755862a0fc4a26474b845608b43e9472787d64d4a392c445088653ba385c445088e17ec3854711901e22c429c470b822e142221ac3eb08691b3e1ff84228d3313648534401807a195c20084588d2b401c24b8fba8d27015c24e80848ca70164329467380ba00c464046698c961a82329c031039a021a327c3ef280d190e1f789f08147135c051461d8ca24e0a2d0c64b1a59154633b87290d31144616b865288af19245ed8755239e1874833406380c64cba19dc05d005e073c043424f849e124c2478ebe849f348c2458d1c811716ec2e185108073022c19d8277007219cc34b92e1049e115c69384991ded115e24d8692849f34743888ec2807300e433941db80b2073423d403980723a1c117833b0aee093c334866500fa076c01c85a104e609dc22b8ef71d523bec6f4871d260e302a22bcef71e063bec367871d1b7e1a948e08bda86cf4c1c04441db9c1a154419d822f08ad00e62d08551067609cc13b822f007219a42bb8ea51dbe3a0c39483671d72076c3524367845e0cec01c86690aee15441b38ee304ee3b7c74187290b421e9432184c909ae1bac1608d568c87192401990df08a90d9e19d82770aa208bc01c86690aee3b7c741872901161e942e187a30b661b2c1b384ef096e3ae426a8a0d19ae499439c43678b420cec2a8822f007219a42bb8e8304ee3b7c1398ea525c219bc48681db91ce1fb460580891bca071c0e78dbb0a9a20b201cc5a1067609cc13b822f00720d9c33986970aee4b84321824f03b61a5438d86a111c2239c8e787ed0c9e3a846058de08d2b3b0c6f6803309aa01643f841db8aee190c03e86cf0d2a1c2c7558ea11d6636cc38d81da8e171c2c39187270a361c9426a87ed27a63b0a393c8a9114e1fbc4738089121a22ea385ce7f1d363a5c3858db08e4b146c04484d5039e36da385c74326311b3e2228141005216ec1e6857103ba4a7c08e91928ce71544709464f80663ed21b3c551067608bc1b384578cd615dc709436786ce00e42d0833b04e6115c332824f049a3ab47638e8f1e363c9c47088e7239e1fb43278bdb181602242998dc5100237ba22bc367007216842a8833b0f4a08bc2bb8e831dd63ae4394902100661f244708d57239e48ac26484571dc515de3d287a3088a1e2a1b3c551067609dc3d287a3045e3b7c78684450d2e15da01cc5a10aa20cec13982770f4a1e8c117866f25c20d9c01c8edf1e1a11142bbc6650c8100e619d827704e615442d0866f25c2022c11783670aee1e943d183c5079a19cc33886cf0e16199432084451d4a12dc7738a0f0e6200e2385cead21a61a9447387ed18161a546f746cf8aa21e942e183d90b7616cc11786ce8aef15443d285c307b216ec2d9822f0aee1ca433986cf9d063a6c74784450cca1d2a2bbc551067609dc3d18e8b1dbe3c3438c84450cca287c788436786ce1c8c38d8e8a86cf1b3c7508ec31d7219cc76986a511ce1fb46058de10aee0d9a367c6130066135444184548d47135467945518116154468746958ae60d9a2a8c551067609dc70d45518676)))) (q (q (ReplayFast.packedGroup 6 0x38ac51c8da905ee1a6c1ec83cd00de14240ef80a507ae16cc110808a8a1315dc0928e2b147236a417b866d07ae14222d9cc3f1c05142601c8e131bf2388470b8dd10c96019c69743d7879a16ec03781251c5628e46d482f70b860f6428483d7025608821ebc01500720f5c1e28e2b0f4a04948d08731058e1e8c9328577147236a417b85b3268a28cc60f8775121a3502336c2f700721e941eb85c3078a16ec33691a10e620b1c284898314663092486c039147e419476d8efb277619d48f5890c947f00e41e283d309ae13646e68ead1c860d0c78d832b18091dd67478e8709b2352a336c06f05ee08c401c866d13061dd46a58e331d0600dc32592ad11c24794121878f1a891dd633687750e2a1a944708a3f23ca260c1e285b3274e353c9138d3b008618546a9820f25cd260e02093748eeb00e47738e471d62192c95688e123ca4eec9138d651b9201046eb466d8cda388438a86a51c26237c91b92731ae919b601c8e331d263a0c6bf864b1b024ab22bbce2b147236a417b8e130922385a092c5771c5628e46d482f7024915de6d48a3904c638ac17b93d70b8616ec28442f7878a0f341e98697156605a42b7836d23aa0bdc38085850ee9115e023846a85ef1a6c3c783d3156615bc1e6869702d20db48ea807d046215dc33686630d3600e41eb83cd09020a4417b8119261e02b4583804113061c246d28e171c46383424b84568cdb00e41eb83cd0cda120414882f7008e04640564ddb8062450a30ac14103b2010c30a4dd7802a0f641e680b5025646541104dcd8cce19847634dcb86ee4f2a6b0cd611c0d36ce6458c0d0d9a32626d6c0152a923e926d4ce1b0f3238aa6cbc37b273135861958e229a8b00e473d8e3306563a5a583c039160e38dc725832d1b512c1e6e5832b065e36ca372c6590dc928ce01c8a331c66352c1588e8e8dcb1cd43724adb83962c1c56d81991619349e02d9172987f00e46fc8e211c364e9c6a04673892619ca519c039187e28cc7214c3f855a0aac6b0498380720f5c2e183c50b6613c44c14a3f807237e251cc79d1c5528ce1578d449457010c03681d9015913d600a85db0be6047427a83cd078a484c43e9195085113d600a84c10bb607cc2f985c709ea03a470c8547828a46ac1de842889eb176c0f984f509e2151c9884a1f86fa36da50cc15503fd285627a854723c1282600a82cb058e02d48ec4a01802a104c14b8315234a37c40fc83d5276600a4a9f93ec93ff120c99e49fd879e0f041a047db85561f6a4d5c01501a65542449c01501b63f9a0f2c0150cca287a002c01503ca00122f2c0112571110e0a59178803b0dd49ef40158bca26ac00e84431472224c00a8593088628e400e87b90bd2365c30249fb8e2a127a4cfc0fb2a3d224e46683ff231e17a461f82188bcb17942c980148bcb00542f28443147216242f488931b2e18144668a33231626ec93689fa931f0a5c3854955862a397a00ac01512a925ae2e78935242a1b3a47ac8f5119d1fee1ef837d08451e5e1c58e5e8e17105c9fe4447aa3e4acc16c8334888b1464184c7fb1a41009e2fc8882803b17945044015888628e400a83090f2e1e646d64015802a377451c40158bca28544fe870b0bca267c205896b002a1114013801d088e3e8428581bd1402263c07d81911116237480a881b0f4e163c3ee8af113fd28563858a15131e111400a850b01f61794449951f1355263e2c78a191a4e263a367c3e30d9d27862d985bb0c21200607d8a2a8bcb502451f85e5281220022f2c955088a0054285811901f6111c28385e51b9a26ac4f08ef51485373644289549b7f102ca5c888a9afb1ed46be4997881a265a6ccc38523ed360e2f48d209afb10249494d6d9f8a53fc8944d37881e2452687c3ed290930fe07d8015088a142a515d0791f51289607082c4941f063c41c4a0d829608024e4c3e92449265e1c2938692f3102c445494d874e5182436c40910d92526a5b91dc928b046417a493f8e2e4312496c6b70e79249e1f786c291471b3469b48019146110e00a880083f71efc308401583f628e400a87bf0be607ec51c8443105b176c3084633882a484a221c1fb1472110c2ec8015105a1cc495b4443924e24b40fd8a390b16477c2218997144a25e451586331429249e0fd8926925b07ec2cb8a38920b14840aa8904924f165451c490585f221a20fdc955061207ea277c7c10c9d07ee37784ef03f6360c906840b187d0e3e1c791be859f1ee416744ef92aa07ec512851309dd1c966be91848e0f0fac68745ff880a48321d6ca0f0a5d07ee0fd8309a836224a0fdc1fb099200543848445088e110c1d68d992aba1cc418443ad83f61bbc22384430bd2265c2e7920d0c0e0eb42058405119e26ac4fd880d0406080406084f10b5a17748cd8a0c89df00543928a148613454c8ae916b1b9a192433a937f26ee237c000830883f7111c22181fb09de17fc3834883822a220a383c5c9002a1bbc380893113c117fe4aa844303f64d242ff87b309e60304223955d0dde265c385870683f707ec4cb8d2712a9224e3dc8a0883f7005439781fa8f17030409941fb83f61e2c50a41fb8b9e07ec2cc858f12f228ac8ef88928e0f173c38389c91356102c3dc83e91412080c9ff880b12f2463c8c58ed5042e1ec44fd81890eca10341c88d6c8e0f26aca3e89191392) (q (ReplayFast.packedGroup 6 0x19545fa93968bff249449c815312511166012801302fa08bc83890911fc639ec7cb44018d0208c40098025045e00842ff817d119641c483e90911fc625fc4a5803b05560ab42998f9721aa03dc27584c9218a42bc32b87f1080211647a6909f10fe0a14095887b219e4b047d948cb8f3a1e644e9477d8efa42323c8c78d0f22274a3bec681004a004c0be8fd1129614cc117905d0c2f0cbc30b82408dcb203429745ff8d0208c41d0817f13a60ef435b85ff20fe42443c191f713ee0dec4ba45ff82fe0ef41cc82310466515c2ff42b19cee0ac47c946818732004c00d822f00421b941d083f313a63a2c6b287810d6e1e343be8681212217fc74b909f20e24354156895a8dcb25441cc8a2712de39c44e2897513d228d4372839513ee263418693cb10e2463c46589a7130a277417e82951bfe218a372c22f20fe417c156863b13a6427c372909a85630ac44e0498d87f20fec4c68985139527067c482ad1f1526d62f5921c93630f8c92a9228935b290c9c5947c933711cc0c48560931b0ff41fc899a85bf0b7c16c9100930b08c411984171d5925be1ef83e1136125a62f487ae92af0a5437885a49297252c4ab896e929726144c689e6927b4444118822f206a44148798feb00ca0d4c194803b244647d4896877d225524be49e892f0606252a4b1c96912c5256e4db895b06f626d24b1c9e313da0df44b145ff8bfe26b44e6830313ad17fe2ff89b7060227022ffc2fd05fe280a1ccc235045e17fc1de8a11073a0d0c8ce839886ab3acc56d8355205d2b6e1ae8adb21fd3ace8878adb206535b61d38e7e942317fc20889a70bfe103c4ee8a110bfe10344fb82310bfe17c448c83f7103208646b687b327fe3b544ba4d6d87ee1ebc3778800942307bc2ff840d07ee27a44e291c513ed1aee3778d6d05b20b5c7e043998732274a2ffc3a7138a10bc1ee83eb07de10dc4f489d30d6e264c51d81ed0f6608c411982350f861aec3c18a35142253b42e785e90a3227dc186886d13ba0bcc37785fe9d63054c4ba4ead822a0bc2755c49726ed257e119823507da048ca9883da92af255c4af4ea98bb24ada4abc15d12ad00ae1f68013046608bc010802b02453a965138ea18f864a124c6c15313193a0e118801b004a08d40de92ff0381289e4a88ea50b1600942cb801302fa39c44f489751326054c7e98a271d423a0c3ce8e4a9d4b165c00980250b16060c66b8ea1944227a42cb89750c5a004c2388a2702ae3f542ca844d14213a763df94749d3718ec316917d07ea1b8c0914e97846208d49b04e9387563a4605295489d1f1dac9db4e8b8462004c00d822f261a274a743c76b06c13a0e4ba899313d24f34405918f140a269c8c28585145d26160aa8157130937a62f781911bd139fe35b89d29cf70aac4bf49438fa6250a4f2c3e7291d25a64f2837906ee25a24f2c95f06f627920bfc013004a08d4117834306821d840bf497f9362256c0a9897e9cef0ac483482ab21110ac615882af20b939c64ba89e906fa28121b0c30d06c139b604f8247050d39a613191f680e701cc03d934a9ccb4cfc5404e619cc23cec81c81cf1f9939867308f31039a3fc2730c1cb03923d7200bc017001a03c272ec7772a1139562fb847d256126be4d782169ca717ac6b84e4f862a0e241a24e4b8bea3632723c3fb05fa5452721c191296138de08b924a9c67105c08a821c9c631bbc2854e2d8f8e4242711c4171bd5386e22684a09c3317ec70bd1931f7a27c2709c5e71b7138361d38dba9c0f007c00c8d649bf748543024df98b9e24d26facf05002248ba6f9c37d1bd137be3dc87fa9bc31ee46f041e5852e0bc48d981e505891ff63fe86f699030f8c64086ce9bdb113426e4deb8bea4c8400a92129bd30ff46f2d32d042d37861ff884c8a77174c0ae853a9bbb064492942bb85760afc1ed4adb86ae0d4c8814355a0660d5481540a186522b6a04ac0a1012a00a223dc64900b64f4423d47f18066126402d87f09bb702d402480149baf464c519c3bd041d18be317838b062a18c43128a329ba71b043754dd18392376a6e6d2c124c24f926e4c6c10d1e0f5a6e0c74923fa1d8a6dcc5cb0c0936d63df892c9b5317c46d444f588be03a4278414783e613042f985d90b2a16142cb808b09ea171c99092b12496051c20a92f69b53102c8c7918b14861ebc07d86ef1a0d369629085e70ac10f4e1e983c500720d043b14d8d8bb218426c0c19f035226aa40bc5eb102e180a6bfc4930111005600a91948c8700543214325802a0c926bac0151bd5359600a955e9ac300546c6429b802a0a6a6a9c0152a41353e00a8db49a9700546e9475d802a1d726a4c01526cd351e00a922c9a8b00547184d43802a4daa382c0150e09308600a8c209a8300546e04d3b802a350a697c0151d2130fe00a8dfa980b005470c4b07802a36e251fc0151d7927c600a89f0934300544d04687802a1a1a373c0150dcd28e600a945a946700546a446fb802a1bea486c0151a8d1dd600a94ca8cdb0054a674641802a475a2d9c015289115de00a92748a13005493243d7802a1902014c01500510d9e24c92a485ef011c03884a9090e48f4177846c84430e2c8fb41258e520d9a045ca39011638ac3c7803907a60f141a183cd0f0a0dac6fe8df91c0e389c6b0835518e9022e6d4869b147200e41488577024a) (ReplayFast.packedGroup 6 0x4ac95e90cd095e19ea0c2c719015e3ec401b90b70c2e3d2c7128e270912125c866868921ee05a42b49017263a01940c282a5055a0aac8698f9509da4b0a082c50321ad02be30b8f4b0fe23e54020806105aa00dc85b8071218604e4866825308a6118441188270fea212c0828305015e1c8c39590d321ba006c32c878d1b920c7c0144453854a0ab422990d284a700dc85b86171e9612bc03890f70bee1a24861806101f6435c12993010e3213140c282a5055a434c32c86ea8fe3195c15580b1019a135c86146178c2e42b43f888318932430a3f8c831219a185c856865700b6430c59c87f11982435c26484d5054a4c4c86948318c2e42b432b803109361a0e2a890c28c2f016c01b90b70c2e433434192cf2582435c2818fb08d0700c4418887b23ca1a0c9dd861d09123e548ff90d28c2f00dc85b84a70cba1a2402d86171f62140c86b92cf106e242c0b487ed1fc21c8480b4617806e42dc2538689006205a480b89d9096b1e7c84e4037846e12d401b879f04b20a1a01bc0370c2e42b424590c28c2f00dc24484b5008e1974237853325924ba486c86171fc100de4248f4b006e430a424c03125e512d686684b5219a1244861468380621f9404244b58c964a6a01bc03711024332142d06d1a5900de9b88fb1006e3e54020906b0256208c43f898b215a12d48ff90d3050a194430e82ad213a00ec11f8fe106564ca486c4037a4f6435c05190ad096a1a0c98180370c3a4e5c86990d90e5e1e341428a3e8d071a0c42490cd0e5643743c6906b21b2208c9cb48498e52212233dc67b245e42dc1428889202d19ee12c8285213a480480b836f06a62a6a0b9c031040e3ec405a8e251c4e08c403a80290c8205140b990ad093219ec98e90b69673349c930868a91d31c54338849d0cf623a435090b700b2239c80b87ed0112071c2b884f895b719c4389849726fe23848e786491d56309c000803320de3d2c13a908f121e41ea30acfe10c2a238251fd09d211e437421b841d1985149e29391ec9467087c10e85ad146528be2a085c6944f153c0b94a25802200340e0419b82760d5c0e5819a944307dc2d983d4943f1ee45924a1b8a5e47344644a19852e1f2a508cd491281280e1f1921693ef182490a8d4c931b0e2c4c6497585fa25d21e9c7a307a50aee01c82ba89eb178427a49ed881e38324f3c3df143d278e2e98a1893af0fac5ed415180b605424e9c3791b212736209950a93971ed46c149c58022381a4e0c40d1b31018e2488062842b17c410a49b788125172102c3e9040926b67de8bca87670ecc9f749a783ee4f624c6c4131a8526162fb8d4092eb0fec742433782e20cda166d543059925be1f98d74853734ec14d49638cb253da49dc38b147d23e65ad95608e630e8c59c4655873e39d20fcc2ef20c607e40fb8485135600a423392348bff0c743a642fb8bee4e4a161c16f1b3907662be808b05dd05fe14b8d5e829b0d9417d41019b1e1812015c0e51d1100861de8886803724ec00d895107da35b40e2401b803624ec119822f0056048c164918307ea2814060899303b227741fd895101ca00841ba8e911ce100ae00d893b140a00ac1de83f7020208cc11782c501821b7c4a88233045e257c510899312de24a2015c233045e040436f895112be28844c985d513ba08cc117895f13260f8c1fd802b07e20b0c4f4948f293a25d2080c9dd060228ea015c6cb000646d41188dfd1c560b5c39885fe8037006c50282d1127618ec3168231046608bc69b878307da23e46e1808b058a12240a6802b02021b8a015c7831b8608c469b802b0e62193a0a6c3ed02fe0712080c4c909d6140c118822f0caa0404717814d1cb1195671e814d1d71006e49d897f003625420bfc7311c55006e119822f12be264c117823312be0f8c00d817f137e21e443786550b9e17ac302417f930a269a00dc375045e08cc4af8985083608c400d8025046a05fc4b18e97254215cc0de417f86ea0fc40bf497f9d262542010c0130036009401080f31252173c50d496f86ea39fa4afc3f514490d561aa89be92770e6449d495b94860b64a3e494b83b228120e2c63b0c5a08cc11782c5038a048a49ec3a11d4924ee07789b6819b00dc0669230927342fc85484d521a120064008fa91f5e0b5c7d3492fa6fa4ac2494c5d501e524964af83988f37145468e478787c605746e34783881e257a3bec3e31b8d09c61ff87b904e11de61f185d504011a063788e628cab28d40ecc58503b117fe11982351c3e38841ed4459944217541f18233045e080c06082c488030e1c73441d98836289c0ec83750b2e05fc1f880ef0f6e39fc51d41d98b2e106c5138635046218fc11a84010ef20e2c0bf83bd06d2009400d81bd0836289c0bf83f1138a264c20d8a2708b205fc1f880130042076407b8f8c88b3032c0ec8a208803106c5138025003610040e089f7145e25d43b59028880308c41c58e8306dd0d56438918f231626b20ecc013004a08bc725879d0b161e3cabd40ef873203bc1d58e9113a61adc49781d90f0642420ecc39901de0eac74889d30d6e24bcaa48231080207641b783551275100607783ab1d22274c35b954911960e6449781c703be24f2077c2310026006c012822f00421a042008e8b01de0e840be84590f221e1c3cd877d051602b424485ff1fbe3f6c7e78fe11f0a))) (q (ReplayFast.packedGroup 6 0x2be02e8fe1005e42b413e8f4b006609ec84e908f04ee41bc11893a30ca63ec480b8ddb2186028c7ca405d805e42b413e8f4b04f6427413b906f218612642254057891e0cea018c02f215a00cc32b9231054a126422a84c906ce434c98990d700923ec405a817301ed00be0178f4b0062433402b827d20f5015e01890cd005e3d2c029c28300a500c6018802f09663d2a017c02f00ae4ba4866405780ba41ec05790b70062122486180cd20de015c139807500f242747d8901700c6491460540cd815e42dc46a908e80bb00c406684c900ba1fa445284892186423c394851a819b01743f688e700621224017810721b2191c9e7405d8062122402e8d2720dd017602e8031091200bc335833902a23e54066845b1a6a071c04440cd805e153c9dc405da11e427434d807f019a3e54147802d0062122405790b700ba213c837805700ea01e47d89017039a0612066c0f9015e033207cc69b00fe0a3a066d0b7213a03e402b8079019903e634d8eae80af423c05790b70cea08c4018848904e6427402b93891f29015e85b8057019b405c0e68675006212240178a272186434c1c08d7e80af00bc02881410052153c0ee8057277102be2528030810309d48374031805e4ca486c80310c8e01442a787cf273e50fc84784c920de434c38e82ad065608fc41391e511da2384368861b0d3d014e057906e806300bc018825b20dd00c684e802f26524364323805100a602bc83d8279211e3d2c018854f0f9e50fc26490d30c3a1c74156882723ca23b447086d10c361a8202bc6ed01f1014e02980af20f5014e13c80cd1e9500be017908e80771894236402f80ae42dc02990cd21861ca42488053219a00bc96490d90c8e015c85b86750d42237c017803b20de015c04090b6812f49ac83d408184ea41ac83d4057805e00ec83780571f62389c3358e25247a12a48f485dd012d00be01d906f00ae3ec40298fe11c4a389c7a5802f0102049485b823d09124e7c2a48541263908f67a5907b00b6433404287e510f6144408241259e96020483d8053219a3f84017849525e5020601d906f00a643347f08273213a073c861849d024900ee02b8fb100a643347f0803b006e192c83d80811e9608f4869866304a623848f293bb118a489c7ca82a5213a13ac6e990c311d2435a129d0cd04a642dc2d090c284a73d2c86680cd0a06094a11ecf4b006e41ec866803b046e1c7430e882b23ca1fb447080cd0cd23744338901721ae3c8c9eb40cd893a430a040d0cd0102479447080cd21a61c7411e8453216d08f686990cd0a0608f2066c03720f6192c7128e270cc6430c69690b70d2e0bda040d3bb118a18747ca82a521a613ac961405780a64334040906f0c96033402b8f4b095242dc861806325a234b202bc0cd091202048378053219a3f8401d80572746213c1b287e70fda3e5486991e511ce198c27588c5054a374c129d0d70ce21c5433440cd810241bc01b907b00a643347f0803b04a60b4416c90d7019a434c38e861d23ca238425383651e95129e7f0803b00a643347128e2704f23bc484e834d08a642dc75b8b590a8a405c86c81cb23e9114e32586750d3d0d9602990cd010241bc7f0803b0c3a20ac3f6871d006e41ec3908d29202e2d6485b40cd810241bc01b907b00a643347f0803b04a60b6486b869105a2192c33191ff1f2a02c49dd82ab019a20ac26487ed08da003402391db1e960a443908365202d094e12990d323fe3e543ed82818e52430a129c71d0c3a0ab432d423d84ae435a040c053219a3f8411e802f1e9609d4040423d847a3d2c13a823d1e96014c8668081a0f60b549608833106e21ec479889111be020402990cd0cd6389471382f70d1e435c38a8794847b014c8668fe1030a073c84e827320f64b0441b87ed0d26430a0c2c185091204948614185a7ca1f9491b8dcd20f63894713939f23d20154040d0b700c6430a02ac2ef1565014e7f08e251c4e01547d8908f010242dc2878f4b005e061483d803720de014c03d901713b20a0484e41859c4e38942878f4b005e01f427b8053009a41bc7ca82ab04f642740c28d11104a4f92040d0c3211e020413e907b006e0a0c83740819fc23d2c017849325e641ec3cf909d0676094c3f3861323ca09ec13b909d26d241ba02acfe1047a01ac7a5908f00aa12c496e90d9010212d211ecfe11c4a389c11e906f04ee41ec02990b700d212c49cf854d21b2423c14182811e964274040c02f065a061404087eb10be1e649e190dc80a7014c2538923272a0bbc9cf423da1863f84057907b211e00ec32e8453096209f47a5827b213a061419486170a9a11a423784c9009a3e54155823d104e20ac3f987ed2405185e7f0909d06523d2c11b90d9068e34c4522805d03d212be90090b688a7423c71384b104fa3d2c09b804d23fe13dc86990b70ca20ab43394253892649220c2c1cf25d23f82057c037211d025e92d931c806f38947138037216e185c7a580af215a143c86690c30e5206147d8850321ae0b5c04b812b0fb63e5204bc0af215a185c7a58037216e389c712850f008e12a4038823704b2025a0c2c6171e96389c01b90b71c4a02bc856850f219a430c39484a905aa4b043ed88331f2a212c8ff8305055a434a057d0c3015e3ec401b90b7020a02bc7d886171e9600dc85b867d0e3206140518f950082) (q (ReplayFast.packedGroup 6 0x14e229ec441087a06442b0451d8a7a167c29f451b862a0e1c73e8ee9005114461ff829507c2250a1aac297077e0c6c16391b3009600a2179c41304c60bcc1aa83cf06ea399a287d18f2316256a1b0cd171e160d8227bc43f0882219a269c413292107f61ef815324aa07f225ac86f1b7112be03b8922819b0c943ec80be812f025c06644a78bea094c909447b87c234621e2c40d137a524c13183cf0eca1ea417940158bf613042f081fb08f60f341e29213002a10a223dc1f30a8e171a236c5530c2111863b58de088b717cc99c4037806e116c569815d164d116e0a98157171500de5b68b0b02aa320a009c013006d11660098e1888ab004c5104453802628420fcc01303f1112e0098dda812b004c04a442b802636021ebc0131b910e660098e228703004c6f54367802618ba1b2c0131c2d051e00981468677004c500433980262822192c01311250c1e00989aa802b004c00a42c18026190a156c01306490a6e009877e850b004c4b7428180260a6a13dc0131aa509e60098d4e84bb004c6a5425b80261d72129c0131a91090e0098d46847f004c6a2423d8026263211ac0130e0908ce0098c208463004c4c2422f802634ea113c0131a5d081e0098c3e83f7004c60241df80262c1a0eec0131275076e00989f0838b004c4d04185802628e20b9c0130df50546009890c8273004c4dc412380261dd2090c0130cd9046e009864081df004c2d9405b80260f5a014c013005100962d6921280370f7c13840138466004c117895112be03bc00d85fd00b60092077c013146a08c411a822f1d4a24f41f983430f260a22012c0ef1409008e4668db880370e646b68e9a802718ec31a862d046218fc117801307320fb415281232836006c7019091124a1e0c208842b05121cd40e2927d00463ea44ee4013932604e4502812112fe004c012811b02e605f44f481511d623f420b9c3e3046608bc0a8842510e6203407783f123061b7c22c415180360a94077411b827228140a881732122046c51d4173846a1e4492c80ee82a304e4502897f002600940be89e9119642447f1811b02a625ca09cc94b00b504962eb92b6824304841cc812482430484092c3ff140904861fb927e82370c0c00d410787e61e02082d21d232245da07cc5cd1071033631c8f8e8163032c6f18a40815f038c2f085fb022e375a051c0e31d99025e17486390d31016e02d8a3480c7462c8c785f100c6085a044c1892611021e22485c6810b17d40fd4081a31e462c9d28063a87a1eb202dc7b9140901661249250807f1cf4360873e806f048408d80291a9253d2019c6b700630a3c0228288805f017c05887d0800300c4866802f215a000424b90c28003423c0008f4b005e42b4019803f11ce1fb49d18fb111c2473c01b907b0462016c01890cd0c92430c25b90070a0602140448f9521ae01644749017213a376c043405d9176484a01fc031219a0a0401886a5219900de01790ad00023d2c0198031219a19243414001a1860004869908f007e41ec01b906f008a08bc01890cd0cee00bc85687290f92017409c8f95216e3ec409580b50d4e0b0403892c3254e13b44b740018062433401f907b0cee423c01790ad0c921c74350822711c2237c7d891cf20d642dc8618fb50002243c082403f8062433402d803f0cea12b485b403fa11e00c48668281007e016c01790ad0062433432486a126ee237c2649237218613543e490d31f2a12b485b80631f624af496182c120dd00fe01790ad007e020202dc031219a016c35280a32185016e05790b7012e00bc856805b1e9600cc01890cd0c92239c3f690c30d263ec428190d7211e1544474907a815f00bc856805b1e9600c4aba90cc812f016c7a58031219a00bc85680af012e55d485b40afa18600c486687ed11ce1a94051c729211d025e861909d005e42b402d8f4b006600c486686490d26076c7d890170a06435c33887130d2a3e5402d8f4b0062433401790ad0ae205a4559863520f6376c23d8087839e3f8202dc031219a021c85b867500b641ec01790ad04ea09e4837909d012e4ccc4818614812f405c0338031219a00bc69290ac810f423c02d907b156600c48668e251c4e09d413c906f213a021c7ca90c30e52025c86b84fb0ada197c01790ad007e00c48668649239e47942e09227048614cc7f0832303c6081c0c0409780624334394802f215a19c49938adb257a238c2698fb11096229416c83071bc21472043c02f215a028c86140658636521a02dd08f00b642dc861805d8062433401790ad0c920a1202dd08f00ba016c7d8405d805e42b401890cd0272430a02dd08f0062433433b802f215a192428190d7121e4c9c16b806511be405c43d825d069a245a029c1df1be900c602d8f4b0062014c83d405b896a00c483d805b005e42b4019805d012e20dc3f68891010e073480b9201015d025e018907b005e42b401980cd1f62025c80b89d9211d025e04b84ae819b025c85b803120f6140c86b868b211d025e018907b00b600bc8568033248e00c404b40afa4d642da02ec02f106242b2018c02f215a09f47a58831005e42b413e8f4b006609ec84e908f04ee41bc05787e70fd2473c8f2884b184e1874230938d0992434c15290d90f1a4c4c86e90d70e2e1074847827720de00bc85693e91f2a01747f0827d1e96430c01882d9060d) (ReplayFast.packedGroup 6 0xb6c51185e10852052c27b857f14510b6e205862112ee12c42f485cd05b616cc3d9818f0c850ab621d843d0bf2104415683651202484c0a58a29089613dc8e38e090abe383a1d8c621096217a44ca8a0712ee1ee42dc8a230b9a11742a783b1135227ac1ba837b0c3627e22dcc7b90bd216e4514862d83e607622dcc5e10c5a16e2310c0210b1228c22dcc43b0882172c4548db8855b17e421d843d1202104499580b524260ab402685712141157e25287ce85b7110421f81ef0bd6439a160c1171ab5083e29681af02ca40920b7c1191c6900864ca8953058200840b7820d29320efc1de80db019e083c16d8a371352179c2dc89f9072e06a60d483b7814a07a20d4c19f03520c92107c9cf0c2e08fc10e40218582083c1db82db0042549451b402185b610ec220843d0042052c0b5815f135228dc51486210a7227e445688b70ed6157a31ac617146500864d4802101b6033c31a40218042082231ac23f1c6d0ede160820f03de12c431a83b70c8e066449389f8876f083c25883b70c6b172c2e68a16876f12c41db88cd126a281a1dbc5ef03de110421f8868841f0b0416d85e112a6234ca3580e3041e335c1df83bd076e28da30bc10f0c2d1886a6084ab0c2f042401443b78bce052c21d8441087a28a450385cb0a721ee445683b7116e1d943b5856113f206241cb836c844f104411345b9888210f431a4533882e077c10e44f78876110421f85cb0b490b061608976819b12ac20a85df043a464c0d685b9064a03342b344ab821e52f222ec441087e07bc87343b78bce110421e855f09ee1f741db948a858311740c882c112f6064c4c384151d310ec6220843f0c0a14cc46683b110d10b06258845d095606440c982c10c42062430b89a30c3e27d230bc7b9032226a42f386170a9e17340c4864b043a288c1cc89528c97064c20a89f88c4306244ce89ef0c3f1054971454f87be0df4299c441087e04041db90e685830fbc0c88189058210a42ef865713450b060c4819105820fbc0bb80491346083c2088024858306240c881930582408c4d442c1831214cc1609503134514ce0c4801900ee01d42998183186a27d2299c43b087a153c850445d8956117430f89950f6628a43218b5b0a6627aa30fc45d0c3312c43dc8a0688bb12ac258899508ba186451489a908b2281a30cc4ab145212c42f3843d088215844ca88bf0fc20ffc3fd861796b627aa22ec43d0882179c2b088bf101220840f7845d0c2e17244ca821707ee281c872814b03a60dd46dd456782364932299c5ed080a1dac0c9856706f20c34a1c4399821e0e6222cc3ef082211621b2c3ef08220d92258c2db146d12ae16d8a37095614cc2ad864a8957172c2f685330ab6188421d84410c3e186421e843f0ca6185c45685390a6e055c0e581c921ce1ed43a888ff11c212ac33584890d3a129425984b11ed519ae16d859a8cd301c449b923c89570b6c255859a8cbf01c49be44ab8c3e1864244869d087610f4255912f0f3e4522255c4ad09563d8a325c2db087610f4707864b1c11196e3e089d68caf104401290e48ca31ee4211464b894a166a321c99528de27e216dc6430f860b6c2e492b685b7190c3e182db256d19060c4942485b70b6c2ed86410c86161432885ed0be2192c4d246518c8619442c2843b088210fc44c88b10a72195c0c492330cb626444bd85970322256232dc651088210ec21f8899116214dc3a785390296190c0aa815d0cb613dc3b5859712c231cc4b2465b8b0a165c4b846578ca2161432389910b2e05544b84653888210fc2f6886889ef110421e84f68ca3162c514464b910a251a323c5ed0c2d190e16d8a068c8307b40f7892b131222144bd4617888210f430b43998212046c66b42db8b2e254c16d83988c6b06646ac84390ac10b6e31a82db015e288a31ac5850c6913de27b93c08c6b25dc518845d13510b6e2c582da8a7b11ac234800d126d0b6e16d853d147916969af85388a7b169429e87bf0b2a10ec4d484c90bea431430890af09ce4efc86a84d91f2d169629e87b30b2e162c4d486150c6914f62cb858512ee117451842db8f6e0b6c2f883fd03de165421d8441087a10fc50985150a7a26542ea83e310d213dc43888951232109424f871528f914f629e84c905b61edc2ca88f913d61614518859713ce25da29ec43b0b2a284c28a90a288bb17bc29e43998b1618d216dc2db132a26a41cc845d0b3a165450985150b4a271ca1489528b4b088c4ef86cd0e590e664d482db132a176c2fa889b1142462c4208399138e1b341f085a51bae045c4a945a5938e0304a34822313bd0e662ed83f522f6035421480e70732277c3db8ee50b0a28c222ec5951426145421d843f09ba137c36680c122f6271a16dc59505b6145450942db93521edc1f18595087a19044a983f7082a105c4fc89df06021bc42128871022e16948588fab08ba0b6c83a46419352221c4a9463f87c60df42aa8d168c6b2654514863512ed18ee2ed83f522f6112c21446398e9e14da31ac43b088218be2e981550e2248a2316c14b02ae34f44f5461d8d961cda30dc3151439185e27b88b90ac118562fa882c8c271f8431545c190d6137a2b3c441087a1dac2b345b383de110421f85ab1042085a2d0c80d245114f68c2881b0fba14f22a4c0710051151e053812e8a8b36a4438453f82aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d628c8d7c800b22e42c3800522fa3b0403a87b301f616841f683a7085e0fdc2088ab7159229bc28c884080eb001472a85a107da514403a91d5000a17dc9584093959251fc537407591521ecc04580050b420fb42fb842f22fa0f1c1e483cb29c20bbc3628075048a0a0c9cf80f9012603640d081e3290d03e6056818105ba12147eb8fd51fb6123455b407585120b1c1ed9300800b16841f69451105e16841f688a901f2001403a8fa3118a476a002c82f01f222a42d086c500d6001423e85f706a500162d080f9105e49740359291235e0fb4162828311523e8c4b185f706a62abc2d083ed058a00147d1941d01f61ecc281954d0dc618dc1908e3b07ee210485d9085217e1c5453646c5915223b21a9c3ed1f46238495740f98d8a03e477891d50a1503e607c88a90b420fb421783f70f6639ac377857d1e7e0cd207cc8a9105e1ecc5578fab210a425c83a82d515060d4c07c46c58b0e17dc45485a107da2abc2178e1511da558c9a593630d8a142a476c799051d03e65448a6301f22a0a417d4410b410f6e3608685105d0b16910929105890cae195905a874b0e9414740d584da035400283da91d31b2c68440d5863a09bc06a48e78cb24f72471c715217d1b1636291a080cb06c403248e192c64c920f3c62503cd237e88d88d922ca1c548b648d98e1e1c748b348d5a7ea0b22465c2451b7a46ba462c96303cd22fe2e68b32917750fc8f046658596199416248b9a50a1682456c26d03724c2a2e1c5c31f42022a455c5cd18c122a61d385a0914b35f45f945a18f2a1682450c3e7170d227e2e78ab486670c340a9833291370b3436444638dfa08bc1408463059922663dc87b519a9225628b8d7c9127327c64e844d193516862d08aac91231cf439d86a903091f462d78d548b431f442bf85891d8224d44678a491582168452f4889845e120c99c42cd88d2199c16648819c5638a4177487f8b9e2e1a435c6b329d5217e2f48ea68d631ac439c4825956e0604aa582dd1fb220942898aa6909f463c8c58a431ce651f2425c04726d92126424884b091a329a425d0b309363d0a424d0a1214a12547a047e983ee4d5a06cc7e901b200a216ec2dd158121062f5952c906f4d8c2bc483380fe075a418c1b9036200a2416c245230520ae1be9384904f0ffc46688d727421f84328482587fe24d446b87e10dc11f462bf8aad07fe17a4412858722fa2b0455e8ab70fa2235c3f085890dc120962c3917d0afe1fc45608abd156e113428990a2902b3844551461b8716186a370ca490ff62a621b9c31506e51b6637086d900b51fa63f48028901336e455f47f387fe37ba3f8c3f513020b323f5c0391e1d15ae1ff84090ad51fa62bb92ea8fcf16c405f45a7873e091404985a68fcb0f7c6e547738e025362364d17505021dcc37e89fe8503061414086af0d911f6e1ef87d986fa04023eac5cb0b9a2f823e8c51324211f363da8bf28f931ed456447a98f6a2d023cac7b915591e462f489cb0a324824908478da412272a3c1c019001a060a3bfc26d23711a8635088de861f006424341f183e20c3c28844e18b9a1134301889f09c11dd613582808477088c6264239847208ec311434b8696002a3aed39104a51a961c5935c8cef01e433b464d8d6e0eaca3d45338d7a193435241df8d6e43ea02ec417052e0fd434f805d0a66077c11f918d232501760ce815f00b903a607491c68ea30f9c101469f87ea5412311c69f0c45035e2fd90e90bc2005492580d71bad039e0b580e726551cd63df92688e57272467b47218f6e340238bc7011b691c463778765281d1c1636689748df71c0417946a58dee23cc35246d18f4647ea017c92f1a0d0086010802e8017008400546a5804222aa311c0210c451a8601088d88d3f00843ea469d80421f3234cc29904a51a562a091ec8d273414a1f91e285d30fb4a364097812e0ba2348c15302aa3232345c75b0ebe08ba344c7a304691a0e9df87cf262119ee1f980488cef37c48d281c0846741cc11946738b9e2e7215dc37b1b0903a68c587ad0eca463c9d2818906de09b472f831b01d107968d982c503ca0c7415d46718f6a3402253d3df119910a64cb90f5138101262ed93eb085201241aac415094e02d499040d5830a0d52012cfb9233e51e40b685af01aa08fc01283c70292090a336c40d071a36ea335cedd2439195e00885308ca70ffc18091811a41035e06b823e8c970c041fd921886b7102c0f7918f23160d6c4314647862a0e1c7334349852e104c8d28eed0692370c13781848c870e449ef4621919a291a30cc765132d17fe6c58a468b731754205892912da55da2afc3c91cbd12c60c4899688830c94a7e443f848a518a094c2450251008625885e90abe00842e78441087e07b487345b38ec231ca2afc4b10c321ecc3da8a3d283e157c40a8021096225dc297941513d5157e01084b10b9e07b4220843f0bd216aa2a7c7a10d5e17fc02d452d81821b2c9a24525853a094a27bc5fb022e4c0222ec777132d112e1c892ca887b185c8c9443b8982487a1e6c5e103e613042fb8e5509ea171c08681130a5a00a21d8c3f501c208421b2c25304390b6e2fc812304490ab6289860681d3035c0748028817317e429285df03e6087c8c98dd702460f3405c4015823a0052010c021146226541d883ef096217a415689a903de) (ReplayFast.packedGroup 6 0x24d419a88d70fc21fec6308c8b0de22a1c679844f185123661f08c28918b2f8c28c8bd890bf09c43dc8271003611f4aa7876d07fe217c41b8935119e20344608b63088e2d2a460d2290402072ca58857f17c122860e588f490bf09c400d876d2986127c138801b07fe11f4aa7883788461fc643c886f12691fae5c8851917111db600d8b328ca30ffc32846538f6e194a220c011088107f61be81fc8037132400d43d7a5ae0f5a3a2c72311b11ac636e86b086670f9c199433d867a1faa364c3f1289d149e3d18526810b17640424551880a1542334c7b912d5061e44c81868ccf0f7c4504645800a2b12311c4a90cd11006209840086cf104c1b3461d8cce37022d0c6491d5515e61fe89ae8aa3064c743433b87e20cea291c49d0aa1118e2e783e3088d006e13887b9003609c42c3846309be15e42898ab707fe316c28985cd126a235c3f08a870a462eac8d684468a4724d446b87e10ff6148c3738c868a47468c2238bde88c7161c00d851304e2148c2bc8ab707fe144c2bf84628a9f1bbc19a4463822e22342f485cd08c6316c8d685cd0202485c1bd82fd181d118e08b85e908c616844388879231621bc3d78db90dde153c2a98bf68b431fec64345798a262cb22a7cc8313ca2e2a291c5870036137e28b851319c9137608681130509128646688d70a1e299a24fc37b195911f61f18b928697173c1f18100858b0dec462427b8bd648ea138ccc90036161c2898cc4818b102c06240ff8bee20da062c47d0bee463c8c58219042e03ec0c48e6b26c61bbc77e85788173237419a80fb0589006e00d87b918a6006c3dc801b01722c94a9c85e919922f5c20388170c06063c46688cf11a2463c44e88af112e086407d857f113217dc0c487b3194a33343bb8587198a1134138874f018a1be437e80ff18fe055c29c851f072a153a138c1890a6e147428f81c90af211cc25040ff8eee45d41c5822f0d5e1e82062c7770dfe43844ff84b9098a153c26e879f0c39006e05c855b003603fc45580c5160a2ee42f583fd0c0e235c3f087fb187631842bf88ab10be1d9416786ef07fa17ac30388cd231e085ca978189243a235c3f088d1112e03ec6238c67062a0e2c9c383c904e22ffc1f089bf039a161c99e849f18b509c63b286ef01f616840708f09267a511c242827a818b22ac0628bb90bd60ff430388cd119e235c8c7880d0fc2085c09f8b68818b031456c419b8b9e17345b140c587fa17ac57e895d159a173442f86072a5e233446788d7231e20343f0821722f255dc367813b00be066c01a80c5069503fe629801b912a03fc1fd801b017217a46be8607119a235c3f08a8704e2143c842449f88e6386a138c5e90c0e235c3f087fb17e62f0c1388baf089f1b9c2d042718bd2181c46b87e1119e2ebc5a9818b87e22034367922922f20dd41bd814b179e510c3b08be8827f0f8c8bc81cb137d03fe07f857f2ab503fe2f4801b0ab6181c46688cf11a2463c44e88970812483433f86ef0dea1d9413881ef10824e9490e80fb0312062c2c3933d08e61bfc25c8867199233143a2876d120e230429188e5089a127c12b84dc805b11442278622803702e401688bf07f62b9c2f5952f0c0e03ec46688d7231e1f8410b8a8703122bdc1678d7d0a1e1bbc5a0801b1b3e39ac5888ad70afe1fc4364402d817217a458f896715be1734204920d0cfe07bc30388410dde1bcc37a88cd119e234407d80ff01fa39ac8c7889d112e142c37f8b1d042e11cc25c8867027e1d142bf8b21089a137426f84a1093e00b4322862291c34874652427197ae02e605c879501721ee41388117164a2384107ce37041e06bc0da832491c315fc4854271aa7202e444c811704e231fc59285e90c06233c406852f170e038410742718afe118a05cc0b9151e240c05c80052a9a54744708a808173240c08b888d017222ac1ff8c47160a0dec2f4860711ae1f8436788e902ea2da205cc8f31206045c446890902ea070c05c952504e12426aa7954104e123ce48189090afe23cc08b888d08c60b3c13886ef07be0f8c2a98bf716e9242648488f312060fec08b888d1afa32fc2f4837b0c0e235c3f08def0d9e32640ba8ba2921323cc486890288c7045c8ba84630a1639ac241890888c745d437e84630502161c235490d822e223458d85e90c0e235c3f082710fca0f8c588817515ad240e6298aad2a72045c4468903110e38dc7d583f7036a1c5416f920c921733245c38ccd183a17a445c4903aa72240a484c2cd0501240e6be8cd4920317342e58b2e91ff05543be48f985fa2bd2138c2cf04e21bbc16b82d90a1647547df48b98b9a22e2479d54f2a365492476cbff188e0f8476448e98ff630ea470c2fd04e123161f193ca9173032c48448a982aa31e231ac0ef235d02e62ef85f90172036c6eb420f8bf2464c10f87e7077a048c1048043025905d62fc820f02ea036c06786170246087a0bac5f9041e05d431a81230c2e1f9a0bac3f302ea082244ac57f2a4920be5208a708fcf464c1e487e71bad1c568ea91db0dfa142a1ebd29d07ad1b16aa088a12569140e20c820287b7417c555909281ab0a5c06a40058b4252d40024353800623a41ea4005800a22e2190c5e914de2a645608a491af62a8a002c5a10f820012162c6ef1cd5078e6be8a8e83431bc419a40f98b9a225206cc6f11261)) (q (ReplayFast.packedGroup 6 0xa5c07091b30cca1b440c281731c99259637f896e82ef05dc0b388e18216044401446ff8b9a17ac30289610dfe17ac09f801b119a235c8c787e1243a32fc47083fd0c561fec60a85eb119a463c90e80e1052e46bc63a48e192c200dc2f588cd231e23824b1c263249e1f2a0f2c41303e60fd414b80e103ca138a064c0c90041258600d889d8eee229a37fc037003625844b185cd0bd61814466918f0bd64874467889d0afe462ca3e86ef0bd60ff48c7821901f6173406286ff0d6e12e49aa86cb195232cc2898dec92c717ac2e6877712c6181206ac03901a9258e466918f0c1606246d849618bd6173430285eb119a463c90e8ca5119a462c9ef947d0dde1e743cf873c92bb104c17a94c704da046a140c7b90f6a2f5209fc13f006e0a044acc7b917ad0a0644c87b9170e006c14085eb183a256452042818f72006c5c3828118fe17ac297895992c6202a140c7b3050104fe01b801b12ba04fc4b588cf101a251e5a98a41175d04fe2e685eb12c225c430283fd0bd6233446788d7231e20343f0921d0c161fec0c4813f12b225944a3862b16ad25963bb896526b925c62f585cd0c0a2e1c467880d148230724b2c375071626fc1f08b5492c7463c90e86e5194925764b2895d12c617a45238bf292c725744b8896311ae1f841ff87fb16a6235c3f088cf03161b3c1bd8bba92c725c44ae8965003600dc46b87e1119e17f43e389631c561fcc4b68b4492e325744b7c03717ad25b61c5833a92bb00dc00d85eb0b9a18144ad895c92cb006c01b8961129625944b5c5e9125d259646b8bd70fc20ffc4b2842307c62d4a4b2c37b179d258e40685cd1a2e55dc06083d503ba2f0a4b0c5eb0b9a1b94302895d8bd6233446788d7231e20343f0921d194a182c09f8b7a92b73924466495987fa1fec5aa862b16e5254e14b89cc92971b9400d492987c22d0a372c11927f100de00d89ed006d190608c8e6a806f006c37280370f9a19043da8ba28c83103c2f587b3086a1ed464c852f1016463c90e93a50c8232fa01bc03716a600dc00d86e503da103c3d9843517860f9c297880b12522f3c202830d10c60a4ca4b493d877e39ba44dc5eb1af500de20586e50b9a226c2e686e5081600da495cd1714823032372c01b129624ac5a985e90dc924be2e686048dcb2fcc5238ef9119e1b945e1492b881e24f449783cf0bd62e8c52388cd231e24ac90e8b7a927b17ac2078953231e52dc90e83cf052e24ac49e49538bd6173440588cd1a2e291c77c8c989297006c4a58b530bd21c9c5e1852f101a233c6dc857f17d12546a5d852e9297006c4a585cd125238445bd494b8bd61f0439385cd12960a5c30288e9919e5514474494b881e525a4a3c8cd231e487465f49438dde251249ecc150bfe32fa49dcd1714822e9a49bc1190e0239aa497c5eb0b9a52dc46d492b8722397a494c40f293e51b2474c8cd119e463c406921d1a2e23a46004385870a4be2492c133026a010407b4917881e0a5ca4b490f8f6a31c2486d4111959242e1f7946c856f290406582b6850315fc14049098a26394a12dc03f0dfa096a483c513102d0b7e5378ed51545006e00d941b05bd22e6467880d14be2904540489b8afe17a43d9858711362d4c5d78bdf17d2144c45c489b8bd2226c3ab85130c06205c467818f101a22ae5bd8a411829226e206877707221c1ca3683bf06da06249d288171032144c4068b8d19ba4f346434757971a30943ab8ca8806f17a43d982e90b0e15fc140803716a62f7c5e18be90a26227a01bc5e91136144c6548c87006e482a140c58722ea0b3444886fd0501226e2f488170c0606240c788cd16f6463c6b88a4318ea03ec44d46bb8812471216fc6bb05be2af244acdb9239a272235dc2df0d76318239cc3ed28a11aee39c85cb0d760b7c67989cb123e21bc304851912051ce6204801b110a1aec16f873903422f8a39cc6bb05be33cc378824e8d770b7c00d88850d762bf45d988ab0e7119061c894110eee190235dc8950036221416f8be500361f0435d490399d615f466c46bb881217a4a9483350c0a03ec37788cd0d76142c47491d48e731ce47088c408e731f0420688e90e0e474c4058c371a2e2d8a16fc73905be144c2c38ab68e730b7c28b873918e21ce416f85170a26173400d8409110a339405c8bf28e73502400d42df8e720b7c54747398e720b7c2e68d7d159120be20894188e73006c16f8739105d23d61f594188e73104439c88f387de506239cc00515021824467880d0e7120be16f801b0c1223348c787c10bd22924537921d11d22a8a39cca4114bd10c6353873885bf0b7c00d8431110a2ee216fc5cd08620b7c2e685eb0c0e233400d840d072220bc72f48e9881a0e44a0883bf1cbd2296377892c886310c4474801b110a2292218c8e908621824466918f0b9a35f465f8ed5168123a600d87c1218910c600d8777298610c447488a58b9a2292474c01b081a1ddc1c885cd2aae06241b6882f877e5142218c391081a17343e0870723a610c41df836d0312555c41748e58dba362216fcb0505af3844623427184e20b7c7e182d71f7d217e0478134905f2b9c1d6cbc3075a2d4a3b6c6cd15ed16fe3668c14889f384465f4089a316463c2fb897d274a1eb42df808885ab20bc5274271a23e442c16a8fc8803709c43dc885f04e2006c3b6889507fe) (q (ReplayFast.packedGroup 6 0x26ec5e7432180362fbc2f483208c871a743fb45bb8b9a32fc2028d010ed621321d6c245119637141a342f185e20eb43f588850bce173430288cd231626eca898ca31396127e1118c3c85e30eb40fa87eb0b9a006c2f4849f199e2e0c28b85ff0c0e35f460c88cf189a203420b8115110638cc14b8d170b760bc433b8c7a893f22141d6c01b0bd21fac2e6849f0cca2f5c2e686650c0a2334467918b101a26ec1d686c1179a345c28b8d7d17763be45d843ad8b9a1814467880d0cca190c28b83ac8c872d4468b93f31781127e2f485cd093e19fc6678bd30bfe145c5238d7d18322334626918f1c924874650449f8bd2190c41c8bed093e291a41cc5cd1972063c41c85171a01190e2f48bef115a34045238643119922b62e693f31a02145c5238d7d119e2d9ca718c38875b173430088cd231626ec3328bcf27e60eb244ecb5b1999082e20a9193043a16b41054837910a2d3a105c4ab019a06b41928911025a010c10547eb8b9a006ca0485e90fd6334430288cd231626eca898ca48fd7173466885778cca2f5a048c9d10422059c048811b0aee511a048c113012204c2360c66513762d1a33fcb83169219962058e4289531f0417487071275127e5f788cd231e0c8690e8cb884ab12a42854037880e390a00dc03700362cca0c5c1dd07b225b200dc49f006e199400d83ff04aa001446c857f2a4a17a4080837b1539006e33f83210bfa1f1c12a80050dd2006c0c581b10cca43546d9837d072a427a33fc6650afe00dc00d818b03620ffca928255000a19fc3bb8701106e0dd42694255806e199400d80270d82227412a43678a32182212ac8d90fd506c63bb841303e60fcc1c58367062a45d435288ad25de016c0d8823d262a09540148343053a0cf2450c29d0782177c108895d0222046a360c01b004e006c0c58665006e228414b80e10d821fac1ef91af19151b0614b80e107ea0b2c4b986c129b122864b58cad17ca17ac90e918f119a15fc6dc8cea8fd732b46cb8be48cff0f841ef8c068c830ff415d418b831600dc52c86410f7200dc0c58641003613141118a688c830c840c58037154d062e0c5849f8f7219920c5c037172619940c5801b022a223401b849f1bf113161f185cf0bd60ff43028101114252c20c5c18b006e2e4a0c5c6650b9e0c84262801b006e19042fe87c707fe173c4f2877703161ba486a84011b65062e2e7818b1269131600d803706421314aa78cc9172604544468641926a127e46b87e1093e1b3a262c94b2a9e00dc332847d098a190449a4665806e0c84664464187fe233c46b880d0fc2230436744c59696365c5bb418b898a0ffc4f288cf11ae256c3f0818b17791316209829716fe2f44a5b8eed101609b468b845503ba31da1e2c3fd07c20aea190c0371666006c1118037157a006c4f6803717ca006c01b840f0642109c08c954f078a131428c827b101a093c37784e30c82307c3f589c912051316262954f0bd2181c466918f243a32b2262d54f0bd20e449ef88da884f1ed467943c5864200dc67943b58f821bfa190c037098a2af216fc80d04f502263668303011109ce18195148497092c14840378036088c01b40c9871a0f12044c3e12a2a0ed415b4037811200dc5734089811200dc50f941b0111031657b8a4115ad022601b8a49064200dc00d867f119a462ca3e86ef0112144c28b86411655022601b83210cfe23348c587ad0eca51f4377918f148603ec9d288d70fc2234444b840b018a17ac00d82d104e60b7ca8480890d9a35344b38b13032a15fc3208b21163a03242704089a31651f43778aed15d602242bf8641274211cc5798aef084e11344fd463786ea4f7c57542df919a463c52180fb15ea2c8c1f088271cba2c62139c0370642031433f88cd231e290c07d801b231651f437782f51c920a5c3d687650bfa1f1c49b80e112be19944b986370afe09dc8d7827329a9031601b83210bd619fc46682df0a26145c0628b2a85bf19fc466801b081e52dc14b85eb1c1a0b7c57b467f8bd624ba190c0371492245c01b801b0cfe144c190467f8816006c2f585cd0c0e19fc46688d70eca1f844748961164a2bdc58d83e1104d25862e685eb0c0e24dc46b87e1164a2c6c3f286e7162124de5928b1b15ae0f8c41348e9a31e4e940c48e490d4a4f7c59281c311d1245e01b8a49098b006c3e0891709890c8649b8b2c85bf173430388cf2a8a2b5a05cc7b9183900de05c80370f2a006c20780b90f6600dc21a93f70afe0c8205cc0b905bd04fe1ff8d4c817304fc01b85cd12c22abc20580b892c300dc09f80050dd2399485e44ef84c60a3209fc13f05bf00dc537413f8b9a17ac302813f006e001400d88cd11ae1f84277918f155a5474328837527be0b7a474c3750ca120962099266827f00dc53785cd0bd6181400d8037000a04fc2f588cd231e48748c587ad274a1d940c48aa30d4a15fc2c38824827f17ac466918f243a173439387c111d210dc1c88b7a806f04fc01b85fd030e04fc00d892d8f661bfe380892c8dd701fc09844c58bee1c04a32873d0e76131435786ea827f259409f85cd126904fe4b289610dfe04fc4b7801a92e70fd407091b30cca1b8a4b7c8d70fc20ffc3fd897311ae1f844b7497392be25c61228bc28ccb0fd414b80e10cc9257e14b895e92df2f3c1bd9567279525ae20981f307ea) (ReplayFast.packedGroup 6 0x38ec71c833d02a2110a112c52f02a6202c4078853100e1e542a885fb022e329420a8225031206cc0d681d101de1baa108d21b2ae5024600d85e900661ecc2e6836107ea147ca0d895903de06442058979120e205c40c881f10423314457891f0f2a038490d935b01221b74377822f199a4dcc3d88521194a1d942d5831d09960be429b814b0e9e545c108451fa50a33421b0c01b00661ecc2e686b106c22e1c4ac89790322102c40c890706121a64662436180661ecc17494230b9a147c5dc8bcf16a610243b5819306c250545e1451f85d217340c8840b12f2241c40d881f10ae247c370876b26e615446ee87ab0dde147c448873d0d6a3374643875906321e243a646e192f2206420585cd0322241c5bd8ca90612163c65946cfa31e214c4bc8bcf0aa22f0a360c81f123e4dca358c5e90b9a33445ce8bef05d2102c65c818f243a241c40c881f19c2203448f86b526b6345c3778c950f620e743b2868b0f411a662c78ccc8d232a1c5dc467f985e2a1c636465183262f3a2efc5e70c09149628b83032471146e5db830317490eb61c39442870b0c045ae42d594b6290453e42cb8d222dc40ab8b94847700dc5eb420b87fe1fea0fdc315070e09141a08ee11a25078e0708387048a46bc4fe829904ba023c1349444806707ec11d85cd03c60b2c49a820b05aa19dc2e6893511ae1f846f0876500662a1c2008a8e8067173449a88cd116e0ffc19a86ef1bc21d943328a6107161c0c69f8a7d031206b46d28473062a17ec01942d58b9a24d4467880d1bc21dac3328a4b05aa29d45208a5285ab173449a88d70fc2233c4068de10eca10541c28a8708020b521c2c5cd126a235c3f088cf101a37843b283ff083629341c583e3061245e48fb842514fa052c3b08347080209dc13a8a8d016e1e82105c23b0b9a0b2c49a88d70fc20ffc19a86ef1bc21dac33281e303f6006c1c2820b075a2a1c5e788ed1b36105c08a8883298e16b414243ad8b9a37843b58c14841707ec00d823b03c60b2c1c285cd126a235c3f08de10eca19941d68a8707c219441ba8401062a2ee473e820a875b078c16585cd0cca544c5d743858b9a24d4467880d1bc21dac45585cd126a235c3f088cf101a37843b28385150e29042008b68870b173449a88cf0cca55041c28b5f061230b21c2c5cd126a235c3f0865106ea0c541ff83350dde37843b28baf082a34fc08b858f0b6e142a165c1e30476006c16585cd0fe230bc1f085df0ca10b2e0fd823b003617343f882cb0b9a37843b2840118d90b2e5438c2e83c708ec2e6801b070a078c1658ac51bc21dac55142cb87fe173416586651bc20cd43b586ef197e145c6be8bcf131e311a165c3ff0b9a32e46808e110a2e35f419a8bef18da1bbc4c741e384760e140fd85cd05960eb40f98ac903ba145c0f143ad8b9a19fa165c1fb062a08ec1c283f10b9a006c1d686651bc21d9416580e1071638e478488d507e20c8c01c89711aba110e34c8d3e8597173449a88d70fc2233c40683ff066a1bbc332831507e20b2c2928375048a53641a0844316d10b2e49a88cf101a23348c58de10eca199418a83f113962e8c5f983e3040607d420a838b1c72030471d86e305950eb62e68d010a2e35f44a98c6c870b07ec11d85cd00360e146f0876b0a362a8c37385cd126a233c4068de10ed62dec18483a1075a1d84659467f926a233c18a880d07e2297c1c59179048a3c5a105cd3f035a185c10545258d9e2da44c78b528a370c541c58e391416146c6894385958a0e142e687f10dce14942efc37b197114963678b9c870b0e1418a83f107fe17a448c87af0dde09141c386b10686282c28dc75b0ee90e16373880d062a0fc412283870682052c8bc8b9c83f708ec2e6893511ae1f841ff86e10476173400d81fb126a235c3f087f31bc21dac3328bc32a2631d20fdc1fb192902462ef80e107ea02420fdc3ff0bd217343ed40339cfa146c0fd92fc80270e54131803300261f2c292940285e329dc5208a54847708ec556823b070a0bc233bc8cd231626ec55145bb8ed6514a268c41111e5127e1268150870b006c56285cd0bd21814466918b13760fbc1c2851715921f04a088aa2870b173400d8ac50cca29bc1c28ac91afa088c54743858bd2173430288cd231626ec190c90b15450c26457880d0b9a14840aa89e32992134429c42f184760bc42f485cd11721812178c2f10612145c5644309861217a42e68601119a462c4dd8aa305e217a424f83850642297a24fc5cd03c62b22190cd7115310b2e16582c9079e0a64123825306d90bc61f6882f05e10c2600d8ac485e317a42e6801b158a199430288cf101a292c00d8ac50b9a17a430288cd231626ec3328bcf00362b1417885cd0cca17345f985171afa2ee41c891be85e30fb42e685e90c0a23348c589bb0cca51b45e7423b85e21fac2e6801b0bd20c8433b85bb0cfe145c11d8601119a462c4e589bb093d08ee11d85170bd21734184467f997e333c4dd876b13a6064c48d8c7d0fba2d6c8d38cca8b7717a42e685bb0a2e19fc3328601178a3edc466467f97a6283c650467786421fac00d95130b9a16ec2bb85170bd217345e9840b1576291c6be8841241a1d944668c4d01f61bbc8c793a50312503a2ddcbd50cca333a190c2f10fd622142f485cd003619b42dd8a47119a463c8c583210cca)))) (q (q (ReplayFast.packedGroup 6 0x17cca3a8ad714821ccc4058375231e218c9d28a43069e03ec58d89b70dde11b22b2c0cb24c629022b1c0fb1c61147e2878870840b175406582050e65135e17e8377061a1442268c15d1a65133e6b394588997544c56744a9822e04ca23ec719219111665688b2102ba2c22221d1391f3a135c8a24273967e3a841398b41167e292459994290dd21db42ca8b2d0a2a42f21a2c079051909ce21a834516822ccc5928ad7167e0ffc1f18a4904e62bdc22c8ae72802530c5828443167511662f8865329b62c12221c5ed0ca510d65a087b716490d16524834516822c9456b8b3f07c6500458286530bda161459d434596662b9c1a2842795ce0da659d83619e262c6a1a2c34516362d045928ad70be20f8c2dc86530182032c5828af7052e46ba1a2cb1b164a2b5c59f8b110baa0ddc2bd8c8102ba2cda18ec37903ff07fc68b43098b3e1f8a17cc2f916de055c5c742f982a6055464442c18bd210143b5833d0b3e213215cc5cf0cc907ee01981fb084e17a400d82b90582167c67783452a4a553c066954c85830ae401981fb084e006c67785df119a462c67989cb0446318215cc03303f6109c2f4801b0572167ca9d8cf319de06444bc8e6310361bbc37887dd18c21584239850b0232553215cc03303f6109c16041fb803600cc0fd8cef2a4a167c2ce82f905722f941848cc90f720c746458703068b32b419ec9bb032616ea18ec7b9003600cc67789d3195a033455e430983f600cc17c859f2a4a0ae422c8be48573006c0198cef032225e4205918f0f5621c43b58cad0e06322c3f98cc90f820ae20fdc1fb0f721ecc17c80331992515415cc3ef105e00cc645801b19de0fbc5f289791036215c2a8890c83f70c2417c803300360ae41f9831d19de177c6f088cf11ae1dac45787e1195a1c0c675801303f630a45438c60863b00cc160c01b058233ba15cc0330572177c46b87e10fe6322a184c2f90066006c67785df119a462c4dd8665061232742688bc88613242c66442f9aa9e0c243dc83090066006c5c98cef08fa177c46b87e11d92233c4068d1724520c746568c8b05f230a4543801318c10be617c876119d50c762628be48613553c18e830900660cf466487b313ad0cf615c8033199200cc5c98c8b0a5e202c4298551089632b218ec30900660c7432d8cc8863b0ae42ef88cf101a00cc5c98d1719150c26aa7803317ca0c7415c83090f6600cc66487070f6625e440f8cad123e22949b9431d80662f9415c80331726102c6d78c8a86130ae4019954f058319945f242b9803600cc677425b86fa0f7c20f403380661ee401f422589ae133c2d2411b90160894407403f807e046a0ffc153263d046e01985fd0123506c0c3403f806607fc01f84d10f2a006c0ff803f09a2024408d8cd116b6333465281930ed62bc43ee891b26e61bbc03dc1171c6e154c2858d771a7a01ec12e409183fe00fc268803301221e520edc1930ed6469a048c1db012207fc01f84d10066006c2f480b919a231fc1f28ca503260de42a8830d080a1dac42a885910ae4a0c45e86ef0ac616a435d886518a60a4c38541db806607fc01f84d10f2a046ea89803e819b12ac066810903b6159c08d83bf01b60c94129942c842347248d3403f83fe00cc00d8211007e33444ac825b032217342058ca5120e1dac6628ddd0d31096e66889590bd21c0c1c58ccd0a4206440f787b30b9a102c4bc8817120e377440c8cc50eca22bc43386b50f42132c31c403f842200cc3ca8211003617a40198cd1007e256463f831d194900fe00d803301220844668895903221ecc2e6840b120e331435a83950152486c01f86b905210846a0d803283ff0244019801b03fe084412d42259162089212dc5e9170e334405c85cd01960fa4101880d119e180c289880f1162202c6628699044b07b448242118066006c4428ac50bce104410888f50f66173435b82251256297a112c80b23161cf4a808aa28423196c52f839108221ecc2e681ed1256202c407880d100e233c301957315022a6435a83e902a608940c481d100fe2534108803f0d710896421821d128203ec5478409052a218c185836904b24d6c37782e683ff0244019801b03fe02e45c38cd1044a25620ffc033003607fa112c75312f107fe2f487b30b9a089416086030a26096c393839d086a1c1c1e383f706122ebc5a98bdf1772032c9ad921b052a1b2c34583e907d639e41a28237029607fc408883f05710c264bc86e10eae207c3b592ed26b5096e2e682c10c06144c3d9833d0612096c40c897917be1ad490d803f271d096e3a7880d115e24ac5ba8b8d29f61ad49ad825b17310cf6367880b12562d4c5ba8b7b063b1dac33543098b9a0b0430185130f660e441848b5309522f7c40586b526b60ed48c587a10dde2ee43b284090f610c2620589791032207c406891f12562e3435a92df26b50b0646688cf231e20344bc8946844b30bc5f78b9d1482102c405918f23164e944da818919720e44a36840d0e0e0efc1b68c950eca1ec4377935b12123382048c01b00660244a0d8cd10bd208941608794844b2e1c556822518fe1ecc2e6831d0c06144c662935b0dde1a2c17c8ca526e624641848698863b089463f88cd119e462c45b8309199a1d8417c8ca50ed6064c9b985650dde11cc08b850a85f30fc40fa841507160c54a21804f0686) (q (ReplayFast.packedGroup 6 0x31b4067819b02121184623452783f62c12255c58900350b96012807b05ca041c5b442e585ca00920d9c11724ee1be434585fb2562105418a838b061216dc0d681b30d6a0c1c25587a1095a02da255c1c51baa0542232c6fd0982149c117812108ca4a62172c11724ee1bbc3dc81a587fe0b92084d4c1071206942558108896b1eec5a0438585fa0e12128c3e3084a21cc40687170bce30bc3958b3a834f0bf41808c3282e30f8417e92ba81df272c65f89bb173501ee3dc807a81bb039436f921b11ca037439f8e4109e61aa4321846e80f701ec01281a707e2221c07783c702e2094436941a780f600940d384b5020e07ec3ac44b587f62b5c0fd85e903ea045c2fd930125621bbc34789690c86247c25a8b98834f01ec01285e907c6194c3e281fb168202f408b95131c6e01b438a8a0a8207069c08b85fb1c6e06740d181028eb32b5c0ba8b5b166e2ceca898e37163609cc0c4875880f71ee403d4547a2ea043e0909268819f467ca3c80db019e043a03dc02500f604f608b92c482074ac418393010a8e4df203dc02502060fcc5ad8781027a1bbc0ba951300f504f6a9283fb0669040e01281030fbe045c2fd813d26011f7e0fd8ad6827b2d7c37783fb027a2a1a081d541022e040c3e281fb15ed1f161fd87af822e49dc37782e58b9e0cd209ec871231625a2081c5cf07f6084c17e82951c8e2a1c3be887110e6210c4069577006a030c09e81030dde49dc0fd8b3282070b8c1728229020504f60f6813d10c51dd674f95768edb1dac3acc9bb27f62bc239ac3010e2d0b862c9954a841b23245624025951e009454c41df8ee24f9a012c1df041a0e8c012841b0f2a3b0432283fb109a1d943b58d691545083654c841b0f2a077c17092d502da16241f98d3d158a08342d6919b2a9a54741fd873505fa29f433b8e128eaf26ec54f42e185c20bf454042e19502077c1d1829507f65474212887310e2210c8c58a5f03da391c2f487af12261f4c55e86ef0eca49dc6b480fb05c22a8a3a9d5412a96485a39ac5e7242d1c961f0865283bf077c52446c78bd2194c283c3e115ed077e54c81df03f6141c547461b8afe2b12283c7bb0bd23484329891f07c654744378a5f0c8a384c6a88ac083bf29243638ac908361e541ff81fb082a2a3c54c838b0c362b140ef87032ad22b042ef8521119a17ec260850683bf17a452f8ec10e2e0cd417e86ef03be2a0238bc5cf140503b636f80ec8a0f179c8c588b70f5e244c37787650a0e266c9c346c788362a8c3ca81fb06f607d42f482c1158a19142fc951d1d924e1443c86ef10de13046dc85c30d8e2b02383c6df24d11bae1fe872486c717c40cc876b06c51b8e3cc83a48dc3382c72f46d981c604ca36bc3950d6e49a40e287a08c8747e429386d88c2f511c1dc812e879b17841e645af83b64fec9b940dd81ba35ba2afc3e30ca505f6006817c8a3f046411a82f482070184321810284f30ff428f87fa847f17544f2414980b636b458b410f847e16bc2d69213043e0f1c087861704f20522031d18f0abe018c521826901f60c1c975802883b717b40ed431b8e0225120b1c31b02c650b22a8c7e9060d08462f685510ed6064c10846b98816463c8c58a43274a03ec0c494ab1d461ae2286c4150956087428681328a7720cc09a4309822e08720e9c15303a60c240ff4453823217dc229452d8d7624621b2c41506c90c2618488028a1b06b418344f18a76016a1e6c3cd1a29117ea09891c88a7130471a85c70a5608d21ebc1170bf64c041eb92b0823f045444685fb1282130428681b3035a4ac4183937d023e478422f845288cf119c27842b3a76214b415946cf90e22a1a0adc13b02b600821e6c5f701c607cc26083cd1429032e0f683e102a6032a360c295150e21dc9d846b98826258a359c0a50d6e534a084c109014a05840f446b1846e518a34cc0a529d10c4e05283128cd704b414c83b9822600a2198c5f1081206643b59373250224741dc941281df221c71b83c9033a068c11f80ef288d0c4e71b8117033a068c153c0ef025903ae07583128197175406582a3101e21443ef8377061a0cc415387328abf0f3c2af46398d66092414845bb9c6604540ce81a301de169a175c26305d628641c985ba8c6b023401445bb8222042c736802886270a5c18945a7814a04b20b0c16102e200a2189c5a70c690a6614c9446845b08ac116886280170c4c00540739c6e045c039855326fa4d2a2dcc5b911f22c8a2dcc30105fe2bb22d5c0cb107916a6089885e84e72c6c3b58b3a840b081459f82730f8a4a12102cb3f04e61c5c102453b8826098c1ca815129b914263608d5886930fc41a44205840a2cca266c6af0dba1cfa102ca49167e09cc266820489a308bc44844cd8e6a1b5c36e8db50f7e50a456b85090b5216542c58b11165a133459b818109a1142635b87bf072a05443d085850b161d3c59d8b370a4214ec5888a0b0eb614222d4c6b70742282c7788d388b4b0ffc405880d0a1e395a102cb3f04e61c5c10244cdaa86481c39f446d861a3a3a1a7d51315d5081659f8273069e17d45928af7160a2ccc1fd829505fa1efc2ca858b0c2a18445968585166e2b5c2e4844d167607b40588a410e6608142f6852110160dd458888692ade1334851434f967e09cc3df8b2515ee2c145998ae707fa0f8414a82fd03de) (ReplayFast.packedGroup 6 0x2a048ba84c10bee101c07d82191032207c406891f1392297c2f082330dde0f32119c39d0f621d942b2868b04650f3699c8747090604849a24243803600142f585f7079a090cab487f08e771f242bf95690bd6181431ac8cd2316024a2e2c7cd17e61e445f44099813218d203acbf300ea2f7a255c03303520094a0484aa8acb1cec39e86a9024112ae25587cd070912ae2bf87c4816f076444083d9016e07ac0fc43cdaa6217121c2c0d917e500ce0d48025070a0f342558ac519a220445f78033102e10fcaa08c2f052a0bf45ce86b10ac9205e01988eb185e17341f082fd0f724aca019c033167520461e684ab19dd1fee0fd8b3089570f342554753887e02e233fc8eb0c890f361c281a90ea60f3466887b919a22b1433f8d23173a13142c98b3a8cff17ac270867f173a0f8c376467f89c23b446fd867e8eb3030421d44e18b9633da1e6c753070a06a41e687b909c11bf6357856f1b4d13863fd8587170e15fc66687590f6645d427080fb1c6a043e37e810e89c3106420385eb04322064406922509c11fee2bf8de70b0e1e543f1c5e10146038c45d43cd870a06a43a987e3079a161c2bf87590ff5200e57b84c516bd1feeaa0857f2a961bb62038446879b0e140d48753080e15fc2c483cd0bee17843768285090a4ac407d956911b91f8e3a987e310fe17dc2f587f18c0a1f9e42788cc8fc706a4203857f2ad616242fb85e111ba1bb414280fb29051d4e0128959004a1d4c5f740f381e6033a3a9c57f070a00940d48bd70b0e1d643a987ae8eb3033c32247538f8a1fc22e1c5cf16a50f361e680a30f46170c36d822e8abf485c38b8928870b22641c244e18b122c921c2c3851a020e140d480250abe2fbc2708cd10ea62e72270cac519a21d644759479018213823acc1fb16751d4e18084070bd61c5a2afc385158a06a40128bef080e3344180855f1a4633dc39cc5cb01b10e16255802503521d6466a8bf30e720e14322857f2a960e14072899f02650e162c4857f0ea61f8c1c247538bd60fec3a947e3898a16e239cc1a90eb2335439c800515861f8a3acc1a90fce1d623fbc51919b11fae8c589ca8fcf0c043f1c5fd1c591f7e57388ff16a51f162e58be88f5f2a1c5d74759835215fcab580d88e730f342c3808a8e0b30745928ccd112a2e1a1e6c3f307990b2607282c88abf17ac38b8b9c8a9f2d342f4855e8a6f17dca4144e1985e1c1467744b189620c0417e8bac89632f5417f8ba88353018c61d40f3814e04da031c063004a03cca0f81a885af0c5439841a983522ee439c890f188e3c4c3ac4195829606520d4d41f17720b5c638890f0b9e0e8c2588519035112c62f58607212e2aec4668765231e4e849d284b1188d0b5e5b485eb25aa05b4587932b18c2319c5ff8c7101821b3427081a98b32316a016c74f005a14da094c16d035251e2079ca8f01e6314c16b8063004a2ee40948c6711d62da42e785eb13b618140adc5cf07fa17ac46688cf231e2034305821902b645e2079c0630b26314c3dc802500c603cc5dc8c5307fa55045b48c670bd607bc32d81c70a9e1c243d7834d0b1231b4290951f0e2e04046f0833521ce1da435f837f203623c442d47af8bd6311c41386048eb31624636454f98a60ff45ff89db0bd6153c638887110e60c0c8c7880d0efa182c10c815b82b655da270c51309c103ce62987b9151e018c0128bb918a60ff4172816d074603cca5841958736085c079c189076d00d62f5918f2742182c10c80f31902065401a465b8b9e172c5b240639876018c32d9455121d1cae1ac83c72831196e58280250cb6018a369c8cd1191196e5dc86d30bd60e745b4865b0df3173c46d46d383f651ac547465ba31e26d4623840d12a9018e03182d78f72314a01ac0350041018e58280250cb62ee42f581fb16b60b9430286d305ae0e2c46683fd1bce0fcc5478d1502ca018a16bc2e505ad1b4e172840b0cca31342a3c5470669196e5dc8c53098a2da22a7cc5318e218ac5ff424f849e151e98b88dc87330fa450642e58b96319a06ec30315d1009601280dd05ca221462942e5951e037606e888505c9059e066839902ce0874782812e81bb037454c42e581ba009463f40158bf60fbc43e8015254500c614480312a0d06864678e1281bb037409e81a0844f0bfc17241a181ba068411344418a322ada219c5991989089e0128aac8343104421982270f1e27ca06ec02501ba06844428441143e1d64220c1fb020e2e1a0d0c02501ba0682119c6b70f4106860d08aac8367172c44e41a1873a068456b84111b75068620881fb0466297a06ec025034211043d989d7143e1ecc4eb88990bf6045c0fa81fb01ba0bb49808419199a1bf4912880b2316151c08b85fb26021bbc0d98cd126e63292220c1a1004a11040fd854e8c8726ec589454f910a2c92220c1a108121eba177c54f09ed0bb60fa85fb08ca13da0d0c02503422ab432d87c8834707ec52441a18346173c20481a11591068e01281a284870bbc23285c28347196c556407b8dde13da012c07b004a30ea084c1170bf6221c71b83bd033a068c19284410fce090a012c025027a04220cdc0e52939042603d810903350b962f486f10d9a51da084c10900f600940578b74821301ec084819b83f62c42084c7b90f8a0092067c0e50dbe0bb4015407b80f6009417284ab0a4e))) (q (ReplayFast.packedGroup 6 0x51ac07682bb0e06163c2208609119a463c4da8aa2857755a43324251807e51ac0768323005615fc0d88243aad22052076c0b717e600fc05b80ed16b61f145eb8baf06060f846d040ed807e51ac05b8a6e807f0c8c015803f0f6610a444c403f81da2d04076803f04862e8c2628cd4848702dc5f940ed807e02dc076824315ce2c9456b8af707fa0c0c6cf82510a32163c596424381da00fc05b832300562b9c5928ad715ee0c0c5248d9f0e56042e28c8b2c81db0aec121803f081603b41cc8b8702162e721ccc5cf098a199466842bb807e090c05b8bef16a62ebc5eb85e706060ffc38b4243848617ac01f83230056102c1cc8b8716be550415d862b16f621c422ec413062a1e5a1ccc2430bd600fc262857f0e09090e01f80b717ae2ebc18185fd07fe1f1c3ef888117d100fe01f8b41007e02dc1218bf31a020ae45d14243816e00fc5f9840b0bd62e8c619845d103220344e4857f19f900fe05b803f04862b9c191802b167650341b04243807e02dc57381510816093a076cc2f16be173c721403f848603b4191802b281a00fc2e785090ce500fe2058e43007d090e07683230056090c3bb8400848715fc12140ed816e1d8439d8baf0bd2170c5f78b530bbe03b446785b3101a0e623b0c0b70e760f345f7473b8afe17a405b80ec8c2720344678db917d103b62e18605119e203407644c387fa17ac2e58db91c86235c3098c12821746148c8862a81a707ec00d8b3a817f0a7408584c301a602fa39ccb9d1ab22dea395c1191ca91bf62608d728d8f0764562467f8f72331201cc315104a00e41a146718f722e1a2b2d3c5119d099e13386ad051d141e977823c88cf1e4c1a3424b8136092a100c3e90b9e0802231c387280510a61f59472816f0c8c111802b80561cec0159409035200ac05b8a490852054406c8b40885351ac1e9cb4101f22cca15bc3e9056d05462e78ad6816f00aca0d80b681df17742608113021a0c1c2338028816f00cc01583eb0bce156c0d4802503f60e7421484070322222c01b881b0b3e1f743d585610eca11cc077840d062a02dc4cb89c10b6631cc98a80792a960f4c0de946b02a250744d3850a81df101c01b888b103e247c2e585cf0a0e03bc231850985822dea077c55b16b603ba283cf13196510a6015802503520fac283946d08521c0c2e1838488531f141c24151862a0e7471c840d07d607cc6ce8e3b02a210a2283c025079a00ca231c39d07d61caa1e6c2c1179d03b65a98be913922eba015c0ed0f7203b4015803303520f3428383fb1e262c6c381846315ad141e1fd85e7166e172c78989312a3e2c6c16c8a490ce2078c28343cd805608ee0128ae681db2c94015c025035200cc11d802b0f7203b2140c88b1036201c40c88af079903b60158bd701da07ec3d987610d6e1b5c652873d0dde1422076cbd7080e00ac0768ccd1116206c4038819115e37745c387652ad61ecc0aa828081db2f5c0fd80ed00550f366ee87650503156c2fe943329460dd43a781b38f421ad42cd40ed87e61eccab584071116206c3ee8807103222bc0c88ccd0a4237746d28765155a34540a594330a72528c0e88375091e1d3c3d086b5198900ae0fd81b307f60a0444584c5231e21c454380ed16b6200c122802b14bd03b601b856501da552a140c1b303f60f345ad85c30bbe233c46b880d0fc20a0436f877516a50f360d981fb0f8a177c46788d7101a1f84140917d17d248a45a942818f5e06ce5eb8037036621fa11dc03303520094140823b096a2c941e68b4107f6179c18086718e2e2b5a1e6c4b516b62d0439c8b36847722640fd823b079a19c401b84c5230a552c8c78ba3119a182428c8a5f098236ac072921e8ce3179c5f983fb06021c5c5a9423b879a21fc11d43cda2fa07ea140c033035200941408b250d8e2d02140c28111320f3230cccc50a3233521e6c3cd0b9e170c43f8b5f034e101cab29184879b00dc1e64281850218645ad88990ac9186630c84b5896a2c9230cc5b90502101c592850716b62cda283c5e70b96141c90b4565880e222c8c788cd10e200dc709956b150e30b2140c281079a2d6c3e243cd8962177c46b87e12a4e2f5a1cdcee5199502de0a584070bce156c01b81910b3e37943d583750eca4e1c87a91f6807f52c40c48b3b1c22213430c8cb8806700cca2a81a9006602dc2b2803f1a0219fc339839b086e1ecc06c403f88360f34264803e8acb02dc2b284c90dd2340461785171d2900fe01f8b3a8acb00940d48033016e2fbc2b2867119de34046178ac509560e6c5ce83e90b9e1bc44e58e63123206244068a0d076d15960d48033016e0f3633883cc895751ac56243cd8ff60f3468085cf01b10f36562946b173908ce09a8133011a0c1a0cac5191719043e467880d119a463c1f48195040102de2c48033003612ac11986fd016e1ecc8ba810f0ac902de2558233003600cc37e946b0352101c05b83cc8e8f08bc2b243cd8036552c46e80fb073a1f041e646fd83521bf439dc39d21e1117610b921d0312117465f46fd8afe006ca3586fd01f638d4aa586ef12611bf620385eb0432237440f85cf0b96247ca3f8b96848717acaa58605119e20347088cb3182a27245bd4233806606a4012873b03520094121857f00361ecc00285eb073a0f34524823315810f368ba85f71c6a4ac437e822e8467) (q (ReplayFast.packedGroup 6 0xc8c02b80630456002c01985e7004a181446b87e1150e2f5a170c00b0646015c01280630072507c1c2422b80160c8c02b8025175d002e1918039001638fc115423d9e263292115c2e1047a0c8c01c800b00ae018c01985e70ab6181446b87e1150e2ab4094822a85c30c8c01c800b02da015c0318407074652c40c483b7150108f619180390016015c0318033283e249c087c4072962066406c8cbe80170c8c01c82e1047a0c8c02b80630066043c1ad834d0bce181446b87e1150e2e1c2f38605119e203414a84190a06031c20394b1032e237407e800b15490d6e191805700c600cc11e810f080e179ca5886050332235c3f08a871949043e02b810f081a0c541918039074600cc2f3835b0c09043e19180570066179c3028063080e52c40cc823d00722a8c0878b7a847b08f41b4832300ae018c2038c1d2a82111a1b4c315064600e41d1805700660fac39883691c2630b21b4c40d062a0d6e72f88cc847b0c8c02b80630066101c11e43518b3229e20b8ca8710ee05c2005c7670015036e8c88a86818733440cc8ca480af0c8c01c859304460c8c01c80c300ae036c3e285890bd218141a5c8cd23160bc65e789bb17dd0b563e288fc855339f401441e9aab207a2115c2a919a1015e1918039018608ac02b94a1233d08ae0618323007238fc06183230072036c16a8ac50bd619dc3024057864600e4061805705aa036c8cf85c905e20d2c1158d0086970f841918039233e172418192b285e330bc60a83230072467c2e483fd033252c2133c6e90f8e43546178f13197e16fc608422b87c20ff4a5892b3033208aa11ed4b10332305206dc16d07e607cc18a84130a0e393a02bc23d01860c8c01c947901b616240b68cd7237617f43e383a3213e3f8c0e38323014a3a342cc838303d23d34133847114ca218485790b90fda015a154c5eb0c0a23348c78d59194908f616a8ac51df208f47098aa8847b23348c78d590c8e3292094c389025100761fe83e10bd61814080823d003a233211ec3e10bd61814959882704570c0c65f415b919e1d2c0ad40358b9e0ff401a822b06b5030e11180c3175e030caa5832300722d7c61691bb183a270c168815b1269030e11180c316a60fa40f680c32a96088c191803923762f5c49a8de10cd20ffc11e88cd119e1d9440682a308020aa45e7835110c508f62f483ff0abd030eaa580c30bd61814466918f064600e48dd8b8707c2547c30580fb0312118c4138b7a801717ac30288cf119a07bca5888dd0e96218c02f800a8187552c2f58605119e203449982a30186031c1f488cd231e07bc1918039038e08f41fe951f0696182c02f813b104e0dfc42e874b0d3908f61918039237617ac30288cd231e290c07d823c85ab0c8c2c48038857716245624021a74a0084521429d833215e2140c9bb1965099616a8ab8818b172c7098521266d02de1788aa6807300ac07680391df2287a01cc039064600ac0c580ed016e031400d8426818b00e4191802b04ca0a5c062426584ca03b401c83230056537c50f426580720c8c015818b01da00e4002828081db07ec01c832300560a5c13280ed113203b43d980390646508c01540ed83f600e4191802b052e03b4132c6df105903b601c832300563be42fe87c71c8a17f4191802b1df21f1c05b826501da156c0c881bf2031099605b83cd01db00e43228323005600e414b81fb018b03948d74039818a00e407681fb064600ac3938a1e818b03b4132829d0e0602dc0fd8ae707160c54191802b0826397c40580c516650a7607681fb00360a0605b842684cb03b40fd8901064600ac076801b016e17a40fd8605119a462c573840b29621eb40c487650d4a0da2128d3a110e103b601c832300561c9c0768a1f007203b405b832300561c9c1328b5b02a20942132c0ed0072090c191802b016e1c9c128c5e90c0a2334573845d15ce2bdc5928b1b07c2209c49a42438b962cda110c7b919990596205828081db00e4191802b125a059411080ed064600ac1218b5b04a2191c1cc4251864600ac110816504864b4c1fe951f066a03ec377939104ba099417a4243898a55046cb864716f5059611080ed04862d6cab58e1102c9090e076887f0442102c07683230056384442694b10eca06243528ca4847b1814467880d05461e2c5564165a5a605946f3840b064600aca5888dd109a062407d8765272200a4652841304da0dca110c0b7047a2d6c3e285e9016e03b4191802b0c0a235c3f08bd7175e37841f087651d92088211ec0ed016e2f5c5a985c30bd202dc191802b0c0a235c3f08de1058a1d94110c401179d03b601c83230e4e00aa01cc0b7007203b4088c1fb096a034c2f388bf16822b9c57b8b2516660f8418183fd0a2e4862076c03903f62d0401c81fb0f5200e405b80d3007e179c191802b081e07ec59982bb0c4100fe0fd8ae6807300e444c8039007e1ecc1f9832328e600aa01cc03f0072041c5244039822200fc12892d302ca2d6c0768de707e607cc01c83990486113a01cc3230056104c18a838b25de08f401c8343053a00a4136849f0441090e1cc8e11194a130c6594111807e4b4c0b28b5b01da379c191802b0362090c05f8029022214da1ccc5eb0b9655ac61683c519650aee1ce918f1ab2255458d425184a200fca358a4884a300fc128946b1591094601f82510956) (ReplayFast.packedGroup 6 0x40409d809f0b9a040406b800b17ae31fc6688e13119a463c6ac8ca5072e03142268432818b384c46788af0a42002c0628539065a0cbc1ed413b8b26333204fc101013e3322080c5890b32058c6178163040e08341e6809f0b26002c0e185eb0b9a0ff46128513045a040438483750016070c2f5829d182a173430388cd04ce04ec9ef8bf884cf173400581c30bd60aaa116c00b038617ac2e683fd0a2604041ba85eb0b9a181c466918b0016070c91c86e907fa17f413387c721aa25a409d93df0e1e2ff2106c163013e30a2103c0d702c62eba100c5130c1102de2f480b682c716240b141718b322f7a0b1c163158a08b404f954d02e20e5c1f0820082e3002c0cc8a9882c7164c2f4809f040e08340b18cef2a4a0f8416a8c6d02e204ea16ad52507fa181408088cd104e0dd49ef8cb882c7549438483e102c63c4c15582cf08ba319a167c3fd07c2111a155c3fd03de384c29088cd10d2111ca8f83351bc252c425d84bd00be19e43fe4163aa4a1c241f08ceb07fa07bc7098521119a21a4376951f066a3784059867902c5083610385e9013e54941fe83e1041a1494223801d18e1083630288d70fc218ac543801d18bd081e06b800b040e083416a4207813e035c3ea85e9040e09961708606841b23348c583ff12d21bbc11c4207919a0d2c8c58bf31226272c3b288a71771058e35f86f7097e23da04fc163013e2ab20b1c163013e2a020b1c1630016027c54c859307fa17ac1f0956925660404a58951f05fa0dd41bb818901f62a3ca018aa284030ff42238935094e2a3a0b1c09f045902de1ff8100813f027c04ac7810782335c0af90e901c6234ca238617012a1f8a055c5c51771027e05580fb013e058c10080d717ae02dca10880a840302ac07d809f0402058c08c820d0b2617ac005820707d5058e04f8aad0402027c055820d04ca16040778163047a3342132c0fb0016290c40c880d070a31fa106c0d7013e2f5a103c80b18a6463c7004201970e027e04f8265059e17ac05580fb07fa08648c78819101a2334155800b14e64f3453e85810419027e16782ab04ca173c2f580ab01f60ff410c918f10e23e441ba8819101a45e40a581e900162a1c54c82010fca027c5518a8f02c6081a167c0d714de0aae13285cf015603eca8f830501ae099415580ab02322ee47238be48557035c5d780ab0982035c13282cf05560e6400582d90bba03bc0088beb28c50b661b984aa82c7067c0b142cf84ca0f8c05580d70232109c1678bad174a0fec21287eb10e10b3e08c85cf01ae002c1ff934310e2462c16784290b2201d424f8c70859f2f044e581a8855704640554265815603ec00582ab077617ac1fe8219231e207c438891f149a0f8454389bf14a2293c1bb826514a50aae05583bb0bd603ec1fe8219231e21c408c8b5f150e2da2132d47d0dde0bca11cc383293902ae9628aad04ca173c96282cf0bd602ac00582ab14e608e453d86070a260d42155c2d9258a02ac167826500162a641f185cf0622118c16f8a41153a1beca9e40ab859e099496282d9150213041fe83e30b9e002c218831105fa118c1bf8a8307260b7c8bc9577279a052c1558a8b03d216042ee809f17d602aa1bfc00b0b9e0f8c21882fb158a113c1bf83750cd1113e9c987010a160bd42c88eb686ff118c10093df06fe2a7a218d2b305fa06a438082fb29562b147898a9085b34b1413282cf0bd60f8c00582d914e629fc329844f14e210c453a42d980160b642318311151a0c0c5508431872610c2188c3e30b9e4aca16cc0c7152d0b3e06b92c514dd09969628a5e8473233c40693cd0b260992116c0d714dd080640593cd158104eea97923905b20b3a07ec0fd0dea1bcc1888238818f17ac2e7860501b223348c793a5119e20342e783e904020a8c063813b231e07bc010c40b045a0082255c8730d21127e1ff8d4d10e21fac5dc447181ae2f92182c0d7175d00d61c185a680130f8c1fe85eb279a0574405880d0b4a1df48c78035119e182c10c8e13060a017c004884688c707bc26b844e88bb1acc659444f87c61f9401a8870853b0ddc14e41718d620bf40b884d90d8110c673383cf0f9500263fa87ff001110a61ff877d02ba2f9c2a78bb4884f12c428d43eb87d6305c9e68c0287d729041008cc702ba31da1e6c00b18190f1605381348777035c5a9439980162f0a1c2d3cd19990e0ea3186b708610dce40693cd17d10d6e06085a685770c341bb83ba8357396c0124199955a0da4551410987f6042206bc59301ad042617e871681af035c0848ac081af042406b82bb24da066455e85992ae506662f485cb0cee180206bc0d703310426084819986e6088c01283e706b62a4c0f68199027a2a2c53e8aa908122a1c14a84d710e61f4c54f830b082a06aa1adc223004a0dcc0f68199027a2a2c562835b14f90dce0cc813d14b506661b985e903324f3440688cf1b710dfe0058e13119a233c8c5880d279a26ec5484373a4da0dcc1bf8a93170d0dfe2e5813d0bd21814466918b158a26ec5bd43738bf6466c2f48223004a0ffc09e85cb07be04041bb8a5286d326ec8bf87e4844f31b46178409283e089c680435ba4da2a7c2968756813b037c04e812e85c32fcc28b8be484570d2c30041998446009202bc1990ed9002e115800b0646015c01280392a764b542e1422b85c2))))) (q (q (q (ReplayFast.packedGroup 6 0x454719850d00e9029e069815b0012029c5688afb03da544c08840a781a6056c2f3800906d2132c084855b0012544c053415b80122bb41b4834e81a7034c01f413b815e00fa088cb130a5a190a069c0e5095100fe069813b022227b4069803f02c6002459985eb02b62b5c57b85ff1681056e20785eb052e52dc4668a47168104ee004816302222c14004816307a50446a0480d2821f00e458840e980122c92069c10f0012058c074803f0426034c1b0811129b600fa096d3df06ea02da087c0e90012006c08c831b0e02142c09a80a9156503ce78980b7003a18da074c00902c62c94004816300722c44004816303f600fc07483df0dd903a6004852681870f7c32940ab8d5e1cfa053cb0115f60da457c408180122b9a01fc00902c62b9c442803f044600240b1823b02c6006c71b951300eb062403a403f801200fa03acb1b164a0aec59d4009814a027ca1a809f00120fb4a0f94850b3201d40408cd918b603e46724075814a01d42f580ab0b9e002404f8607119e20341f683a9085e0fdc42080fb03d2371409640818a26146467940758012027c2cc83ed283e52148de80ab0b9e01d2004c5990b12002405385eb01561be48c793a501860e5c01ac40b231e462c040821928fa2acc2b14009814e027c07985930532166404f829705a202ac00480350bd6056c523836719b100d61f185eb19d6145c523823901d2104c6594009813e00d40878cfd013e062c05581f1038e002464c410f813e00d405583e30b9e043c04f803501560f8c2e785890275056e1fe83e303da056a09dc13b19563c4c676413b8bd60aac66f8cb701d20802087c5eb196233a466d80e9055903ce04f819b014e03cc087859909be1fdc679410f8b32164c38480f301560f8c2e781f1038e1bb40d4800918aa144c62e40f3815617ac2e78607119e2034abb80c12a5e03ec2d340a7814e027c1898bd6814f027c079829901e6043c2f480ab0b9e029c08c8131018255dc40688cf013e00d41898264821f17a404f80f3006a0c4c15280ab0232173c30388cd23160ffc90686ef09c6104c2c482f0806b0464380803481e7027c1898bd702ba027c18980ab021e03cc09d80ab17722fcc1fd87348277179c0198bb917e62fa45e183fb06021e1a079c0e501e5043e055809f02ba03941ea831308760764104813b17722f7c5f98519021d057604f831302ba2f5a0b8c3f10e610576055809f0626164c0b88bb905c22fcc5f483fb021e0c042f3877d006605745e142a5918a144c28b8bdc82e3027c1898be517d217a40b880ab013e144c44f843f1785043e1f185cf021e2fca0afc01f02bd0a7605383c5026e03ec060821925e21d42133c729219d08e62f485cf129102ae04f80ab045f0294a914035a8c6091401a42098dbe47e4067415f873e058436440eb87120cea055c0ab013e17f406880a5087e1a6432683ab0c7216a4a1a92c50472115401485930a0a08bc9eb84ff0bc61dc43a4831e81c3164c16640ab813e02ac1f680e1174602ac04f83ed01d6038605280e10412039c096815f032b03441dc40eb832a03e40754195813e0294a1a8b9281d72da404f8d0f0157099c5c38ba301560f7c07585eb032a194c5b44195813e02ac07581950532553a0cac19507be2da418092b2832b027c14e851702320654053813101ca2e4a14ec5eb2a5e181c07d88d70fc21f9450c8b7a81d7027c1898b5281572e8c055829d0b9a145c5ba80eb1afa06a2075c5eb148e233404f918f1c9203ac39c429d853a06a42c9954b01b10a7604f8b93053303949a740ab813e02ac5a94267813e1a7c07083f50412057c052866b013d08b617e86c081b31ed406c422b8bda0cf2113c5d323cd08360898536840f0fb436141fb917e08120f8c2a5013d03b60e380ec80570c8c0154039864600e2019c3230065018e191806281a3034414c4163838e07ea087c7bb0c95040617e81f081d31ee441340c585fa1442055c5bb0049027e2c9809e80eb01d45dc409f815630b4087809f01562a0204fc0ab186602ac06285eb01d2027c1d483ef24e251ac61485170b9618043c68bfe81d302ac06283cd16be0f9c07440c5860a02ae06280ab158103162cc80c481d3172c0ae80c6818b027ca0f85890156040404f83a90b96002c5628a99018a384c466918b013e035c5378ab7012611345478677157a103c074410fa83e027a080c0ab01ae04041f28a5f0b9605740638a6e820302ac0058a98818f17ac2b286048157162404f941f018e027c05581011a0233f402b866d197d031e08085eb018e173428b8601119a462c04f80ab02c619b4103810f0501081e113809e821f027c0b185cd0cda043c02b8c46820302ac063809f01ae17a4080816387de521209dc5e717dd040626482e117e6228c5dc40c7813e031ca35810119de027ca358ceb013e249c04f946b00ae32b2080c09f018e51ac23840c7813e507c055c09f0156040409d85eb2a96058c30288cf101a4f340638cfc82c70ea4aa58ba30b32102c20685eb171a1464222860116d22334938918f23160efc1e0899912d203ec3779404827717acaa5813b0c0a2334467918b101a4f341408cf682772e745bd805717310406055800b16ea031c64c40ab81ae05c406b809f020202ac9ff80a504c61b8a080c0d70b322f7caa58bf30bd21464115409f8b12) (q (ReplayFast.packedGroup 6 0x5b433295110b96207c48f839a82db2c8c59080f98b960362031c6bd0d4100160028a6e805b173c02f4005800a00b401580311d82292452f8a9900bf0b7c297402d8b2600b202bc5eb006248ea019d17d02c500160f9802d0062001402b8031001600cc54c8f1300be279c1908aac80bf00c404f8a4880af00b48be81630b262922002cac503b20012016ca8f158200b4018840b0066015c04f805f00c6068a02bc40b0bd600c43228e1300ae233428780311546297c1748717155902ce6dc85f70fcd024e01887d8805b00cc016840b1da2017c031cac5081655a4018854680bf00c404f95691c862922016ca8f0346507c5608031013e0fd40028ac51e26102cab485eb03de384c29088cf21ce2374a588aa5066a22bc05986bf00be065c3b4876700c605b455e894f154600b47274063aad200c455686ed07be2a62019ca6f01f2024c0318033007200c40058f1315420c5411b8171157d08de01886351c2503e60498063006600c400582371e2603e411c8d511d82036211cc031001600e41f882d7153908de018803300c617ac690891f10de384c5604227806236fa110c1f30d8d024e5478a990442024c562822701b22b22113c0311d8218b4ab44093844200c456480930de2246448f8e63101a21bc0c88e1314922b0404f82c31d82297c6be87510eb21102110ca8f159203e455e4219806208060048b10834303b463f4183806218242c78440828b20340d0401b828a060a002c0310036001404f4177876205dc0f241fb9436297a0f8c03128d600fa018d41b00621e520d5c6b50e021cf2088c80d0ea102e603681bc8063506c44c892d0061028e08c82fa80631ee4629820103e206ac3d980a3006607ec00d8707143e044405c8671052a14bc40588430d6e0e54934873d00621bbc12c82690afe0604204806505ce0c1ca52420183561ecc051803303e207ec00d870703e6038c2f086b7072a1b5c934873d00621a1c3d184c10bee18748f041ab98a6028c019811103f606ac2b587b303e2006c3838a1f194a02e43388667061a0a540f688130a5d06ae3d980a3006607c40fd801b0e0e287c0888ca5017208044ac81ef136a06ac40c420183e207ec057801a83f716240f8c0a30f7233420f4cca5199a226c59240a38f664a14051889883ab0efc23f41a783221942051d41b0145033e22c81651151028e0678039014604463dc8c7e8147028c33880cf143e04440b185cf05da25642058dae82231ee40518671019e287c11085cf00721ecc0b187070d8a489440788b1044e1d3c63f81110dae32920b3c701063604646ec40cf8f72164c0b38599019e04f44ac85e70816069c405918f043203ec96241a7814619c405c85cf05460304a4e417f846e4e7c9ed82b482cf028c3388cc902fe059c520875282cf203446780a30ce2173c2f3816682ff028c338813d12b231fc33385e70b9e102c0bf8513053a19fa0bfc5cf0c062334467918f101a086410180fb06b5059e30185130b3219fa0b2c15302ae2e02088c1930639028e2fe80a3022251ac0c3415b832231c466a8c9902b60df41ef814b0dd636740d3415b99aa37cc64c41118222028c0b187a88223028c3d993ff1131028e3dc815b02ce00ac0bf946b18fe1ecc38380b9143e1784071855b02ca04444ac81ef0816222c40c80a311de06ac0e28c5329f20c2c9f187468357314c35d8ca482cb056c0b3802b02fe51ac63f8a1f0f660884ab58157015e05944ac417f82ce058ca048a1e82cf1ee404a85990b26507c664867f04421134289949d277e428a0aec31b02321c0428583c51565056e3d9864f0dfe2262087c0a7004a0f7c1be85e7021e00fa053c03f015e221401f8009164a05441ff82ee80eb01d405380ed007e0574a358c7f02ba01d4053815b01da00fc2f38bc3032246143328e631036463c2cf86ef0fba21c42b08ed108e63034543850b023206a20aec075014e056c0768bc305722dd20adc03f014e06aa096c5e70c0a235c3f08a1b0cca1fcc5a441118f020ef466b80e302cd029e01f811102b6029ca3580e300ea0b040968ca517ae104c0c8840b1c86398cab586ef1142525a096c075058200fc088815b014e0c8c4f3812d179d056e0ad803f022251ac07180750bce05746298bd7081207bc0c88e4312f2167cab588191036463c768843b100e1f744668c1d198a158430494f90926075419381d082bb01d4160815b007e04442f080e30646179c1be83df13ce02dc3f98bcf1772168c3e288711da2462c5d79459014623bc8f080c50eca1b54555830b27c6016c354826b1169056e09d811180ea286c0888b870582112c5bd411180ea286c2f3803f06fa0f7c4f38b53021f01ec9c240758012043c03a83b5001200fc03a946b15ae2c140f683e708121f043838af7052a22145738361081a0e4437086d28213030421d8b2c80eb002401c8b1100122c9403a8109007e0444004803915ce0d84096c17f0d6e098c1ca828900622aac8f74111807e038c2f3855b00122b9c58283611da2044457b8243150e10ec43883950069042603a8109001205441ef85e715ce0d8409688da821300240a88075021204465738b05059e2bda084c009007e1adc0a890fb0dde04244988afa8213002458283fb0012054419a40d380122b5a03ac13b00e9029e08a86d880eb002401f855b014e) (ReplayFast.packedGroup 6 0x3540c282c6803b0014011803100120074012803f0bc2038c0f98223023223bc5718e350d12114a012c025003a008c01880b2804b009400e8031004600fc004800500561784071811923c22d04051870102ce0954098402b8062002412183ff007e093c59d401d8062008c00480a715ce00c40118075007e1784004800508160074012836102ee163c5968b4115ee14644fb4025806203a4011401d8062008c03a803f0bc2002401c81f104862c945fb81c3004a0014018801d15e5009600280311c2603cc466402394920014018809f00ba29bc00a80311e2600140f9809f1a1e008c54c81dd1545008e0188005013e017453780150062027c00294db03310056018809f00121912002c0050056221402b802302c617a400a802503ea00c45278a1b0a5e2b1440681d9119e36e4545402b80ae008c0b18015000a00940fa8031012607640578031189a2d9c1ff802a815f00940188a1b149e043c5b0409380ae005432d802302c617a400280250062024c27b86ef0cce20ac629409380622a1452783ff13c9015e0028057002a2a3a02fc8cf11ae20343f0852f0fe62e1a00ac02302c617a400280250062017c00a88851d82254452f405f80be008c0b184090bd200140128031015e024c27b82ed0dde25a448c891f1242203443787e10a5e36e43f98b80812702bc0118163081217a4002802503ea00c4049803103f502be0118163081217a4002802503ea00c405780c301272b140ec80928187008c0b1800500be3b4405785e10bf610242f4802503ea00c44e9809308ca4cec980847300ee030c2cf85a3155a2a8c540837d0fe6031420a8871061622dc2c7856101164c742ba80551db1030e002802302c6009405780310bbe235c3f087f31559024e0188aad2ad21f6a02fc02302c617a4002802503ea00c402f8015110a030c56281d9012614bc405880d2316233c4e5880881273b0404940c39d8200c450d809381b2297202fc02302c610242f48005004a07d4018805f0b9e286c29789e5101620348c588cf139636e466781d91995017e02f80050046058c20485e9004a00c404984f707ae1bbc4b4891f124221bc3f08db90fe62e145c086fd06ce2df2049ca550186297202fc0050046058c05785e9004a2ab40618ac8806f017c56b4023806e008c0028031014e292202fd3cd166d008e00280250b2600c4004809f0c8a297c5608031004500de00280310bf6015c01b84112546484c7de811d1492067401480e7013d00de0028057006200dc32280d71491015e018813a806f00140128031014e06649368a488057173c4f24023828a4f32002c0231772008c0188005001200ac5e1805f00ae00dc0118031000a00fc077808180622d4c50d8bee80bf001401880090056008c5e18057004600c4002803f01de017c03a8bee80bf17a402f83df0ca62fca02fc1f117ad015e01b802300620014004802b00ae2d4c5e185e90062184c2974057806e008c0188005001200ac5e181f1081217a43e2809317ad00de0118005005b00c40404023804606a40188037005a0014011803700ae2da40188005007e03bc01b802303e2038c21d8c6d035200c403a89e7044e314428c8c4880af0b9420585eb16d206a40f8809318a500de0118031000a0024582402380620014004802b004600dc02b803101a601d401f805f01de3252069c03100ea02ce01f800901de2cea02bc005004600dc01880090056015c0188075007e17ac02f8c950166324202fc5cf0062017a02bc0310012034a01bc0f900ae00dc2e78031001200ac0808d17192a32642be8d7d0a32321a080c03105bd015e01b85cf0062002459d8b410afa042c6be40378b9e00c4004802b007e00dc02b880d16822c446be851902121d4207cc5cf0062002401580d304f6203468b80d91931034e2e78031166e2c44a4d827a8047008c0188005007e034c03a80fd006200fc03a85eb173202cc5ce40d38062008c002803f01f2034c07ecb9d01df07640fb83d901de07e2069c03101a6064473186f1174503e6aa580d91745034e01880d2804700c400280090056008c07c81f3006200fc071816d03e201d40ad85e1080e17ac0f78ed1268a076461781c30d9628b464a822d06fa15e49c2952b020203140c680fc82db00c403a803f0012076459d415b83b2334207cc0050046056c01880090056068c07c803f0bc2038c0f985eb268a076421d86cb02da0f7c3298d0082db324c64285190e59056e01881f3007e056c0ec81f119a1056e0b880f9806200fc0f885eb001200ac0c88e630de2056a049c3df0125008e2f584070062001407c80090056008c0b68197007e3b442fb884f10e22a1c1058c0c832f00c40028075007e00240158ed1038613840498c9482db00c400480f9004601d401f8b3b1da217dc57b884f0d9d008e018807503e233442f58031007e17dc666884f004503e601881f10bd60024015816d032e068c07c8219193200c4004802b1396247c4378db91921086601884070bd600fc1ef837d270a4c5ca9540f98432323407c8c92843317ac01883df06fa194c2508db919e9068e01885eb00122d040618218832f07c466a956b01b105c601880e983e203a20b6c031001205b40b8866513ce06442e58e630de2323a0b8c031001205c41ef8b1082e317ac0188653166a172c376416d8062))) (q (ReplayFast.packedGroup 6 0xd43d99268805b001464b802108da32f2015c00517e1009e0028c30804b00146714021800a525200ec005192d00560028ac680270014669400b800a165c6694009823217dc10684c10aa204ca002c0050446007401c80052376005400985cf004200240058bd708c22f3a005c031003a002c0c580048013007401c80150062002400580051e262a8c1a483d901d50086018801d007200245378031003a00e4004802102f60052010c005006200740058297007246ec1f885fd0f8e38a471588248027004c0108b53006200740058005007200540098f13004a1b7c6e180eb16f50096018801d00720054789800b000a0024009835306922dea010c01316a600c400e800b007200148dd80130bfa005478987c71c8a2dea00ec02b003a0ed4002401d804a00ac0028021003a009c018807519290086002802b0062009401f801d0012008403a80a300622efc58684c518f500ae012802b110a00ac0108031004a00fc00e8c7f00f60692015c01d1786007464c802b006200842e7840b004a093c01f402b806200842e7802b0cca007464a402b803a00c41008025803a2a62010c01d00262dd200ec0050062007401280210bd200ac0f685cf07ce181446688cf101a14bc0198405061a0cd443186ef05261c2c0164033806200240538adc805700840128031003a004c002802b006e00cc1608057004e2d4a02bc013106d00ce0098885168d00ae00e8025006200fc0048013006600ac160805700ba03bcaa5405d8062007400485e90056004c02f860480af004c5ce403380262dea010c0250062007401f80130042015c019954b16f60b0407e40338042015c01880131c2219940198b7880af008401880090057004c56b40218bd607bc00282d10062173c1f380c70c0a05640a788cd119e00840884025806200742f480250b9e1814018800505a207b42e783e7119a233c4068751196a05640a780210a5e00240538ae68043463c0104025803a0094015888500262d4a01bc0310012004c0538aca805700ac012c03700ae00c4012801c80af0174009867300ae2e0a02ec05d0062007401f80370bba00140098081023e004c01885c30259020601889e710fe199202ec031003a00240098151012500de2f48031003a0024009954b00ae00dc3024033881600c42a3803e804b03bc01f401d806200942c985e9003a173c019401d804a00742c9801300622b5c5bd82c10c35007600e80810b9e00c42f480338c0a233c406852f1491007600e80050062027402e85cf013e0ffc33480331bc1027e2e785e900621814467880d0a5e2c9204ec5930049024e02b8ad080bb004c760805714a9009600980312a9600942f48605119a233c8c5880d010201749e682808103004c52f40378026017c56840258026552c01885e90c0a233c40680810a5e00dc009954b0062001404f801d004a00c4009954b0bd21814467880d070a02060408ac50026552c02b8005170e50340db8b528103004caa580571732156c04980132a9600c42f48605119e203446688b72316463c0028521006e2e1c4bc808101923a0452b40938026552c0028031013e024c012c3ff004a0cd2049c031013e004c002838f170d017600a80130062173c30288cf101a0b7465a405787fe0f7c00280311bc202dc019c3350eca0dd437784d2803b00c4002838f013d004e009801d02c6015c04e80048027015c0f8801d01da004c01992b501260174002803107fe378419a80b70eca1bbc1ba837b09a631d2049c5cb1921017602b81f10026068400e4057802600740768a988027001400e816300ba024c009801d02c6001402b80e3014610ec0b3405780ae29ba049c005003a058c0098e5b0125017672d8013800a00740b1805d0026027607180bf0f0250ac2b3401380ba007400987f310f221bc0c18ac880bb004c1ef801d06fa058c002803100ba17a49c286ef02de00c400985e9003a0df41ef93850dde017420d80ed02c6071c00285fd0f8e024c20b8115043a1e0466b909f02820f043c1814d0381024e018801d0bd2004c3f9887910de36e402b8be880bb015c00983df003a0df40b18005006217a43f9938510f21bbc4378db900ba2fa42fc8e5080bb00c400e85e900261fcc43c886f1b7221c48c5805702c60014562860900ba00c43ab405d957e29ac28c8ab10982250409384f50eb9015e018801d02c607cc02b81d90062004c00e83df0bd619044f38cb9003a058c02e80e30062004c1be83df137e21c48c585eb28b21d949c286ef07fa015c002952b01f64e442bc81890efe159a02ec0570062007400989e70442058a02bc031002600741be83df137e21c48c585eb28b21d941fe887910de36e4a9580fb0c820014a848cb28027015c009403380660072009c01d02c607cc018801302b6017401880751559004e002801d02c601740e3801303d2396c5eb4013800a01742f48031199a36e446686b900262f5a02ec05d000a024c556802719a1024e02e801d02c607cc018815b00ba2f5c00e81630062102c66a956b049e334202ec01d0062274c652805d01260334556409380ba2f5c00e82270b1e186202ec05d155a00742ad8163038e00142fe80bf022a0d9404e859a80bb333400e80310b9615da02bc9ed000900aea068004804b1bbca6c4023852e104c3688173052e104c368891504de) (q (ReplayFast.packedGroup 6 0x18fc01387b310a6218c428803902460b4c199852b0ede0d7c3a7874d03120f1c184404b8146012c01c84d7004d024e00a888507fe004a037c117041d008e00a80d10045016635b83a1141634e40378714809739541044023802a047c2c48127004602dc00280a30125008e0938015022e22344428013023e012c1ba837b015e008c35b84170e02531c12582da8097049c00a888500260ffc0ba811f025a012c72d8038809707d40c3805903b226c4025412d802a047c01b8015022e04cc00a812702ea045c01c8417292e1c04a6383cf07820e84aa94127802a05d44428013022e22341ff858900bb047c01b80b3014e0204013837b05fa1ccc02e80b505da027a091c4cd09a103460688117110e38dc1e481af036a048c78082a6824b0e1c3aa411f84462214009870902061edc716411d9bce1f8a08dc57b0b0611ba08ad0131e9207247ee4111a02207247ed410f8b62407a085d18510361f744038819115e06442f78521234e174429c856103a21da422684512491042664c8157172d030e1ff84ce80f7074c2ce81fe80bf017c03d83010185040e00983010071017e17f830300bd012601280490de2544c71b81890202040c58a85850b162ca459393730ed617b429094528207042408187b7004a0124a8983fb060246b4085842110e232a44ab8c248217040ca89810a8213040ca89810902170dec6544109804a50a45c681030f6e009402483fb136200942c58cdc8207221466241018b2e0092024c8850b2e500402481010b162bfc6258c630206544c62141038f6e0ffc1bd89bb12421f84162847b16ca50a45fc4101809250042bd8c66809301242c2940118d90126005859728022c1429087b704565004a898c46806b30cc0138c2f0bda00d4aa0865317fe01245d79401150101262f6865317fe1edc7898647182900d661787b7006a009ca468af716b630b4290822b182a19ec3238bae806b009c024817900690126a468c2f15ee2ffc7728049123e2ebc40f951080930fcc0248c2f185a2ffc60a86f10b5d03f63e1947481f317c420590e3042d03ce1be81571bd103c63128d1e81db1764a3340eba00a414c0e5914681d306440c98bcc81cf368c68681c91b9d0386442801481b3426c7a481cf1fb9035e20a825325c500fe374911c8067035c2c4822f006602942c480d7033616643bd8ab3004a00fc07087c7030e42e47a6848f215d00fe01f81350b52057c0ca40d78b1222140158207014e0eac04e84370f663c4a06ac74511be1c64394916e81a70efc7cd40cd804a113404f40c98ef202d2002c0050409031e0028ae4818b0014a7940c3800a2fea05bc005160502d60028cf0816700145d040af800a3112053c0051979027e0028cfa813b001467f4093800a2cf2040c005167d01ee0028c1a80eb0014634405f800a313a02cc005173d012e0028cf88047001465d40178be20ff41bd818f1b2e48741d79378801f005ca6c8773001e1a1447385570045003e00b94d90ee6003c6ab82bf04920efc131804b072a0a3a025c263082609fc1b5868d00470a7c2784017802e104c1fa829703e61b44a6c8263072a21ac11a401784c6005c15e8a1900460e541434023816a04aca254017943202d4a6c82970826005c01182c700b2012c0b980f109b62382011c6cb0dba000c0114017a9b228641318297023202d400b94bf24f2512c19c8247264a1964145400f852e539c8d9400b800a334c005858519a1002e0028cd300162f5c2fa855b00be165c2c58b25199a148403995130c2232943d9822a8017002c5928005001e32943b5840319a6377403d400f80ea33240058b2512f200140058b2519a62064457858b00be3314666800f0a4211342e8853f170d01d6002834d19a601d466a855b00be3314040847308ea11dc2f9800b02ce082499c92b1164a314c2058c1d0dde03ec0c88295042a207440f8845123e0b9ca3e82610f7a230c41a4081800a334c2f78597164a0644040843912f101d60028cd30b2e0014592807501262e1c3d9819119a608f44bc8e630b16206437786f1199a203462992250232104c271841881270014669805f198a162c0074075800a2c9402f8cc519a604947549475199a33245c380750a2a11343e790a28103001466985610a4201ee2c58ccc80eb05540088fd880bf00142ca8cd2802305542e985210bde07bc08d822513c5003e0028ccd19a650a460e800f0912017c664846b089a004474e8cd480bf122400787e280231c2428a86cd0dd2453a007caad000a017c5eb807519a217bc0068011001e334c2ed8325050a159c98893eb18fe3334021816b077e0ef40978b250bca03ec0c88211042a329440d87dd234e1d941b6879d28e901d6002858519a5017e0028cd30b2a33142c58ccd00be1ecc3df814719aa3324341879a80bf0014a3a8cd280b71e8c3d2805a80bb0f8c2aa922880af01c4243403f87e20e7ca3d83370caa1aac18c8184807300146374037800a340a01ac5db1a7900ce0098031800a00c43848597030e325c67f8ba107be0ffc2f6803317e2194c0168c6f072e4f7c4388d4d05d630c2019c00519fe17b41ef870902060c4c1118cf129e630c42d58c6e806300142cb8d03000a164c2cb8ba1006204f45f84031800a325c1ff8cff0bda33ec01693cd1016463c6b180fb072e518c2d385990d4e) (ReplayFast.packedGroup 6 0xe2c18a80ff090a0aa207fc77702c206e408980fe82c30e2c18a82a882930c9412681490542511a02fc7c703c6024402f803681570fcc381831501560d0c02789c5029a09d435b80c2829b1ddc9859359037220c41929446824b104c08c831b0e02531c136855305090316062800f0166009c01581250bee191c01c8a871c8e21c442780b4824b191c2f8801507c600e417e8653150e0a54723803710e221cc05a918f2396213c04685ad0d620532007c00f018b544c00a400f818a003a064c01d010217c41be8160818b00ac05983e3002a00cc072934f007202042f885a50ca6489401b91b7013d003e062800f0071031601583ff01660f8c05a85d50b4a00540648033029602044f281250039017e06286e900be449a0b0c5351f2102660158db70139023601c80812a22027202ec08d00ba007c086823280bb05840ba819f0856026409b404b809601720acd13f2262056489d411f823e0676015818f014d008e040801d013e029c059837907ce35ac912809d1016463c76a8022833742c48518159217506667bb815b22b9065e7508080832b17642c5818c81ab16e406a8afa831b4784477923f026d062e04587e883130ca480141879ece05547b74185a2a2456c0ad8f74830742ec0b790a281bb0a3c1488ab301b9034e020804501a505fe9a68ab306dd05f62c4853c82f71bc419841798e423342068c0d1005905de3478a6482eb0e241db40c1813e174c14a838b0dde1a2c4db8599101620ec5208933040602d40a580c102fe0d1a0b8d2d902e105ce0f3809a82e3122423c4025894600920b7c49b004905b624c802482d7125c0124165892a00920b1c4930049057e248802482b7123c0124159891a00920aac48b0049047624e8024816f02dc22c404b8bee012a067cd23023900c620d803080b7016c17b406180c2033a0a8c72f0aad053e0058aac829b0f8415941478be21ae209dc05b1ac1049e00c817c81bb4e7c06140d58b72037204dc0d511be049c46f87130e364492047ca9514a100a604d808f0051041e85f893f21090126083813b0091024e0498024828b1454012413f8a5215249b1413b8e52238a085c09719e6042c098d089217a1ca4863410b8216045e38d871d2109042e852908721761c8c3514107a10e11f485d408d811a49ba080c1bf018e40c207cc663247d03863848090816f071c05b4093812652b47ac8493225d030e25b8849004902ee2268024811317c40f786f128fe21b417f891d108a0eca039c5410fa101268428713211500960248ea1004901266628ab70112309402480c301760f8c03987b701c232a46cb8101000903864a9807301760f8c02485f10ca6316a024c07300922f7a061c07300922f7c01285d9011202ec1f180730f6e022c1ff85f11b52194c438842306ea316c08c8d070dde398c0c480090186308ca0183168187286418b8ce08113030c03987b70176022466c40c380e601241ff87b71a9a21c40128da917bd02ee0128597018602ec0398049004a00140708ae0818700945c680bb2852040457740bb818600945c6942900e61edc02485850f3a03e45ef80bb184903e60e38ca9037e2f1c6ca40c3804a51d45c6407380e6161401240738202009467283ff0b1601cc6708cdd165a03cc44580c310322e348d18d8680e72f7c039802481c31edc2a2813e8187321c2ed8b5b1a7a041c0a58cd919c2042c66e40bb881617c41f08d4d0ca621c48c7918b14864e944bc87ad28fa03ec0c4871118ad02ae9cf80ba80e71efc03992b6815315ec235407d8066005203dc40908be1ec202ec0ab0e8d00b600a802d010200dca3186b70d3202942c9805d00fa1a5c240405d8b3200949cf884880b3018443d80ce805b005405380e100260dec016802b006e030c07c809d032602a4059876b00b201ec00e4059814e0fe40e386ff0072045c02c805c8153029c054801d013a0c34009837b114a4a0a054c1c716b6166c05480bc825f1c1c05a40f9805a008e011802a81870384016802b0f66029c009837b004602742f6876b28760ebc06140e1805a0384015402d825e4a140978037002a00b4053800b06f60fe476a918f10e203e420f83e3026103e600580a71daa206c3ee8819101a063c1bd82130276009c17e8039074205140a380f9013a076c747809f06160d6207cc3a10d6e40ec8ba814d0f42161c2b780f9004a125481b414d8d6e05320a3c3a10d6e071c0df9175028e05363af81730e79051e2b987a0828b029c1bd81c7016648a4804809f0afe06fa09dc00b014e063c1bd8213038e0fc412286b7074234e40478ec5201104c61f08131016500b600a800b003a029c016809d0276055c09ec57f013d04ee2f8920a825f005409787b3006e002c0538d9707c60f7c1f080b3003a04c63738026825f1f0401b412182421f0c9fb4121871a098c0908765081e514421b930507821ecc0c487cb1d5a03ec10d802a825b43141339090824f4484386912282430e44209893d24e104262ec84c10fdd034608f802a819f19f499840cb95921edc55640b7819e05945b540af9932054c08440a38bae4a3a049d1312276123c7ae406f8dd20314844404b8db6222409040238046162400a811f022e22144468013012600dc0538081003a008418683df00de02cc0f68153009602d406485d5019608fc405880f0446)))) (q (q (ReplayFast.packedGroup 6 0x247c053947f1cc63c4c377928900e9005e00b839d27e600b48c380270046004c018824502b64b6a013c013002a03948d783c9230e003a011cef9001d004e018802d006e005400986cb01361bbc013802300960244068811f00f9004e0198015004e0464099802700264be40074023806200b40488037002a0484034812c8027005403780e30006009c08c801300460bd46bc850b0b1e0152011c06f005a024400a80e3002603bc06f8089251613b40788027017e046402581c7006223ec0408661027e163c2ac8127090e017a009c02700f6012c0e38015002604840114081802a046409a406f804e003c2079187004e00540079285023201bc1d38080811300c40168131006d02060139271001d01f6731802a80df009c2078015024200b4374804b038e00c406883c107de10b409a89250046483c00f93c9037603ac2bf804b038e00b401b80d10202031c3949048804f01ec0a78039005a00dc013804b038e024403780b307d2023402e804f081a0e440c880890eee0272037c039005a00dc01382ff002a00b4a35806e80f7106c007404b8132020400780150d860f7403e8121081a0e5c0168091006e03440158027009600e42f882950de202243b2807b04b2025204cc099010200c400a83ab014a0a3c12c80b100fa00b401b80d10056029c04e804b02f600e2058c00f002a00c41d580a5051e09648dd802d0122034401580a7013a007418683628133162404040958062005405283a4811b03440154069805a1f1a027c02d012200dc068804f005501760168091006e03440158081033a013e3408038809700b401b802705fe00e2018c03100670e9c0074031911e003a016d409001d0086491800d06e1003e0688015001600ac00b801d036a003c01680a700421c240708d970f8e0204019802706060eac888400f802a002c0078031009600cc04a80b50b1205740e083970b26027c2cc80bb00ca231c88b8799036d012e040804b002e007400a800b06fa034401581b50be20ffc02e804f04f24e1401c86ef02e1013e00a800b07fe005c00e800f009601743d986e5009d01761be80d10056096c4388875231e201c52180fb027a00540ab853a809f1ddc1be81c10e0e0e5435b8123099a161c3d081df08d203343a7809f0346055c03f851d100a075a025c017003a0054005837d001e06d4068802b013a02640cd80f30f66027c06081df02460702018c015001e005c00e800b07fe034401580b3006202041be80c90f66012c04e80c11b5e066c2ea812f0381012e00e80b30102054c1be80150dca06e40c081df0246012c01381c10e6602d2018c0150b1200c2007c015001600dc04887c700ba003c027405d8f8e005c0488037003a06d4068802b0be200540058653007204640f2804f804e0c0c848401781a200ac2f880150016005c0278037012203140f18647004e1c9401c404f80ba020406880150016005c01585f100d21ecc062804f0e06027404f89790322148440d8e630fba1bbc2b084730a164a1c26e4069802a0174005801700d2031400a80d1005602c402781230182023401380db007101a600a805d002e002c1ff80b10246009c0348147024a02ca058c38b0ee21d6c8ba81df036501a601c801501020344005834d005617c401381c1052a02c4059804f0e060274046809f0322207440d85211bba21143ee85610f4e1da417180690b3502c635b92690e7a1b2c34582b70dae02d202ec017002a002c09480330166031420c87b30122162406081c1002a00cc0138589018200e402e80b0818306ac0b340b18b2602d400a81290166034401580b101821d0200bc01500160ffc068802b005a029c38480e10f8e005c04083a30066009c1818d4d04a2444200bc02d01c2029c068802b0be20054005819d020a005c731810304b2250a064c081003a034401583ff002a0324a5381fc828f0c54068802b0716051c733840110161ecc5209269038a02d20e9cd1b03a3011c0e840d181a200520c5c5d9256e1ecc26085f3041a160c0c58306833314843174145828a2b220bac175033107460268136838720a4987417185e600aa066c0cd016901a603481708383009c17e8038827738e409d41b9872a3f4a0dbc0a501b906d61ef801281a3084ca8980d082b7079c0ad41b18bb24d1a07ec0fd222906660cc915282b70ef4a0540fd9eae056c88c403f81fa002c2c5803f032b038c0ca403f8b2a06c42ed8bf70d0600fc6778145017644541818c2e807f1c246158ce706061b340a2803e83633a7468041af9e8205ac7a341a99e66057c79741a59fb23f6c08e8f2c834706940d1816d02d63d7a0d2d1311eba05bc89f41a39eb204748994111a17604440b18571216506860b690a4833f411c0b6903e83370f7c37541838f3e119a0bac17502aa058c7b441759ee205b48a6414d829a45020b0cf49214e056c85a414d9ec205b489a414982ca3d12054c4a50152121a086c1831e8903fe9df8457038e04dc16e40cf877a47da055d0af218a055485c4065a77e115c09b405f8336017c85281552165017e0b5815f2141013e1f98315071645d40d88587019e017c0328343009e27140a68275015612140a48d6480cb06c42c380cf00be45d43af868b295208c408680ff04ba019207fd1750362161c067805f0ebe1a2c118810d01fd017e9f9805e81ff) (q (ReplayFast.packedGroup 6 0x11c028808680cb004c03a809908d5005e21a8191002d0026806901102be403a001c01300ea019401e8023002601d403281d1287e46649cf82c9018a074c01580a101fe023401c805d0102000c004809b18660ac427480f5068e02e2004d29d0012029205ccc99015e53c466a40a1817200e43eb801300ea4e7c03781f5037e0f0c1e883411b9e368c6fb80a11c0902e60fb81f5002601d49cf806f0072042c2f280b9037a346c1a2410b8b7a0f2c2da83d106da1e1402740ff80de01d40098ab30c464e7c07f8923051903fe0098075273e01bc3118ab3001a346c14640fb812a03ec73081c9039e058c81b40fd9e7a057c79d40fb812a03f473081cb1e7a057c79c409581f602547fe8163200103c6002956f01fe0692043c09900c1020e02684e508de020c314808680c3001400a80611e89025607d80f1023a3fea003cb590c7a14f40038095089200f4015931c806f00dc8b48f7b02c6458206cc0d9033e05bc08e903c82130c5455985b721d90416086811d0341040e0b18165208d03be08280ef0206058c7be4105a2d645740b28f768207057c07740fd9eba3d6c0af8f5e8147028c0ac406780ce03f2066d0852106055484040a3814605540b5913c818f0a0c1a340c583a211ba051d13302be44ba03ec12b018d01ee9be873c80e700f4027406780ce05540b68f5480cf3d4c0b191128013044c00440619fb2073c84b4021804201840b190bc8043008485a406180c2019c3cc8f8280cf019c0108d2b00c2058470e80730f66019c01e8e41009d01ce0268d1b00e60312033c02102c2018403a920680c300840308f6d1ee6057c7bc406180c204740b1915e80c345940b2915880433d24010816d217901663cc8022804338740818059004203342608069007a1a542b681008043040c01080599e1a3b1c32e829a8043008402c810322aa48048208039000a07343cf814c804301a402c81031c3a008403080a30f9e481c088807a80c3387429e8067145d00868f4810309fa13ec03e8ab30a7a00842a6939d21fa3f2c8b7910d22e240140309197048101f602c8103090605a403e939d00f6481c80281c920a5040e08280599eca01642b88103273a045403d410380b215a46958e1d018901666958e1d02062acc7a88d2b1c3a47a49ce853d1e9e3cd4033854d0a8201a498e8f810b8e3cac12084fb104601647bf4105823a42f2081c1010a820312080c033018a013423786290c4a0c3c298407b800a01ec0be403b82d6057c7fa8fff00e2011c01d402f80e200ba07dc1a91e6100de01b8f6f023a456a079c185030e05b40b1914a81e305940af8f3081df458c08e8f7081d72b540758b7881db107484340e3a01e038c80640eb8326063c5a740e581762f22071c155201502a617a827118b2445201dc03b01510386604825f008610540d6843c81b7036c85540dfa12e42640b5909281b743040b590ca81b33cec79b816b1e7901de02e807703ce212c037879900ae017a03bc077002a01d43cc9543021901de0f380d900de121c03880770269036606c879900bd03660e8936c81ab43dc257813481a30cac0c4400f8362003a066c0ed001d02a6054800e807f00fc00740c9a03a003a063d25f001d028e051800e818b042400740c1821e003a05fc683001d02d61aa800e81671a4c00740b18c2a003a053c45b001d029695f800e810b0214007409f9b6a003a04ec381001d0266754800e812b341c0074091a7d6003a046cfe5001d022e988800e8113478c00740818c1a003a03ec57b001d01ee2c6800e80eb162c007406f8b0a003a034c5f3001d019e2eb800e80bb1efc007405b8bea003a027c611001d012e307800e8093176c007403d8bb2003a01cc597001d000e5a0803d0092003c00284c10bb2000ca338d05007204ac0c5925f0966197a01cc003007a012c00780050006341409a8119032e00e2025d089022e421a001c00f000a17643658003009623bc8f08137001e011c02792bf0226046c259802e809f1a3c02d404b801e0014275804f00ba012c038818b005d0176002803d09d60172027c005007a13ac027805da4ae030a020c02f00e2012a017c00f005601048f1804b02560172004c00f005617cc2ec8119001200ba02ed37d1a0d01560ca800e809f12b4025c00f0bb2478409592be8083003c2ec85f300824afc09581eb0d2a0632020c00f0be601c431181390d2900f600780050be61e646c640398e12001407280d4806f057c0b28f74806734140074031801e429c01e814b211242f486387290c9205ac0e385830062045406c8f490186148c564907709f204d2018c00f0e5219240b58041095a42d497286751f5a04ac69685a11a1613240339279251a18ec809402d89e6042a00dc5c70a86006a015c00f01161ecc4f04027a862003a011d2b7001d0076a3a800e802f2f5c3db8bf2802b051455e40138b2a003e068802b001e00540118121081e005c009804b005a024400e80a71dda0c341bc82592a19008e01c8023016a0344015802d006e0244a3f8919101a005c00e800f0096071c02e866d2a1e02ca011c0d1005600b401b809128fe24644068017003a003c011804b002a51ac05983e7244a03bc04f4023801e008c00a8121011a012c02781910139008e04685f10026012c0e3802d012200dc0688015001e031c2058217103e) (ReplayFast.packedGroup 6 0x600080030f320262001c01300de000c03a80dc8007000c038800100d60292001c0390002000c009806f001e010478f400f800200f400191e0801701c40178f1f01110006001808d002601bc01c8075000a002c559801f001e009c025802500524d34038805702fe1e849be86310c4a1d8c01880df039600047ea4031867e0a22000c00106ae224c018816b218a1e9c85f403181da433a014c1a3039a06bc7a24027804e1e14011402780b2004c037807501ba004c037800b1566007c1b7802900b2009c0078039000a01d4018803500e24df40b98056806b03a465b818f17d900c602b863100d207d410f8e37263a195c8c4402980ba008a00bc01702f1009e009802a803f004c013802b003d009e009800b240201bc0b480750052078401380dc8053002c00981690c4a18f403a931b2402012c3d0876300de2acc505824503ce0a34013c01300de002c0bb920100961cdc2a98003130600b200fc013001601a403a863d089200e4037817713664c742e384b9098e007c013809f002600e4005920100de05dc31e81691566000c03a80291f3248ba014c6250cde147c0f38271013631946358cf30a4202ec2e885ed01523f1c75d91090ff21702013c01f0026002c900806f02ee05a400180310052027c0f38027013633cc0a080350076401201ac4d51fa900c6005801302d2189431e931b240201bc01c8075245e014c00a85e5082a017408494d4804f004c01c800b240205a4337806f02ee4c6c55980050006027c0f3809b19e6008c3c7809b05ea025c06d880112720004018874313aa14ca00fc01300164804037854a801f003c00f8025802601bc005892321ee00e403a80491052035435b8060803f0164007c00300260364009800b00de015c337807126fa4d340078ab30026007c013802502d6415c3d39054804b412c3d3904e803f004c012801f209d009e828816b20b10096009878f00ee007c823904d205a412c82486490e8608a40318256803f05ac808400f8006402a005c0130006002c07180370f321e243c9800b00720014001808d002601bc03a8045004a00fc007804700aa01fc026836f01d6009c0c080431bbe0a0c35b86ad003e07dc0a1831f0a0204ec37480f702f200d48ab8f9f055e445a013c3e3004e01940e58ff9083a3fa2032d1071b260d74657404d8026000c3cc827d00a9011e03a819117d206645a9400f807e009401b8789001600e4002800300ea0134023800f1a7e0602026c06f009900fe037803f002601d467b80bb19dd00fe01c8005002601d40c88193007e003c0728be8801f00dc00980030f3201140078055812605d420e8066801f00dc01c8005032600943c9800b002601d414186b71c6e070c00a80c720ca003c63a403f807200140c8800b0c3e004c03a805517d1009601b879900720014009806f00ea02c401f819117d2009402ac0bb17c9009601b8799016200e4002806f007e06440058be500061e24037803f0f3202c403a819117d2064c00985d1004a2f3a023c0270aba44bc0e58ff2804f44dc0e58ff6804b148434d836f03aa009c29c88b3112e09f404980f3039a157401240278296009a01fc03f15890116005806f008a011c026ce371589011e01c800b008a0234002819300b618cc652404580720014046804503222f5a022c08d00de334201bc0030067004c02f400b8072000c009806f001601b4019922f00a628ac78f80450bca1054045804700be1e4c3c486b7006e09f400a836b20ca013406980d1011e3e1a026c039000a004c03a82f900be025c3cc86b702a2041c0574047802600e400180750146013401b82dc8067002c03780331812016c0704033801600e40028003011a004c03a803301461e6414180470306022c02680b705f2425422188c702aa425a026cff11fda05547f74033801601348428003011a004c01c807500be3f643cc8283008e02ac0c1808b006501360058003011a004c01c807500be03343cc8283008e02ac0c1808b083a02dc7eb81551fa9011e3cc80c100f9002e009800301861e640ba8093011a002c35b808d0195002e033841d001500de3c4879303060eb413b80ce8067107405b401b81fa3ce200cc103208a0474821400f81a243e2001c075007201bc00980a10006006c007805b003203fc9cf8037009a011c512800901e2484c0428417014e00cc954828c806f01d401c806f0026000c007802b01fe11bc2358085016600f402d84e5135a105c94e80a68037016c015939f00a24ca43e7846f287e18a400d93a909d1006e01e9347013a0ef428080910301003e001805b0032004c03a800e8033004c03a879900e6481a007c00f008e4e7c148400fa87e11ac06b80b5001d000e0098075000602fc02a80750026000c004846f0c5202fc01580a100de00e40328785010201e400c80ad016603fc00980750012346c01b9199007201bc050802b017e11bc3148079138a006402484e50106006c01380fb03aa09ca03cc0090092244429884e880cb00740014009809a0144045400380061adc001805d0072004c03a8009008e014404c80f08013000c02e8064800700e4001806f158a004c07f8075273e021c3cc8785010200242f281bf245e11bc277828d0c4e468403c92ae80130004004855d216242cc00a811d1e86011c8c480a4810f00e4001801300ca))) (q (ReplayFast.packedGroup 3 0x30c028809500ea1e74077806f007217940088017073a0e440d382ca8023006400d400f800e00043cf801300ea03e402f4007802200043cf8013000e01d4007845700bd004600380010f3e030c0098075001e4efc09b80152162052485d4007803e0014000879d0f3e004c037803900ea00ac01180110a7a001c08087d701cd004601080c1021a032438f801519e602f400e8d0119fa2e8c0088bf28047188c038802d26fa008c78f812b0aa5001e0bb8006803f00043ce879f002601bc03a801f218a433c0b5811d215e188c7a6401f80021e743cf8013218a433c0af90b8800b00e4002800f807a000e000879d0045) (q (ReplayFast.packedGroup 2 0x34038807a800f00043cf803300070014000879d0f3e1cfc03a801309ce000a002c0010f3e004c037803900ea001c0028009287e002c006c10d020a06ba005c0570016079a004c01300de00043ce800d090e02640f34005800e0014000879d0f3e004c03a800f018650fc2738009009e016c00980010f3e) (ReplayFast.packedGroup 0 0x140378013000600043cf879d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38443 : (runProg 6 (evenMask 217) (s38443,get4 s38443 0) p38443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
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
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h62 h63 h80 h84 h88 h103 h104 h108 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s38443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R Z7266 u104 104),(R u1 Z3 1)⟩,⟨(R Z694 u16 16),Z4532,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),Z5431,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2456 u44 44),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3633,(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1030 84),(R (R (R Z4811 u8 8) u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u103 Z1798 103),Z5608,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2590 49),(R Z6458 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3847,(R (R Z7570 u88 88) u104 104),(R Z321 u8 8)⟩,⟨Z1210,Z4973,Z1210,Z1210⟩,⟨(R u103 Z2021 103),(R (R Z5858 u62 62) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2823 103),(R Z6618 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z508,Z4134,Z508,Z508⟩,⟨(R (R Z1438 u20 20) u60 60),Z5141,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u108 Z2272 108),Z6126,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 Z3082 124),Z6875,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3467,Z7310,(R u65 Z29 65)⟩,⟨(R Z773 u80 80),(R (R Z4614 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1628,Z5466,Z1628,Z1628⟩,⟨(R u49 Z2502 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z182,Z3679,(R (R Z7444 u16 16) u80 80),Z182⟩,⟨(R u93 Z1088 93),(R Z4845 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1840 u44 44),Z5657,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2651 u20 20),Z6496,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z343,Z3886,(R Z7673 u88 88),Z343⟩,⟨Z1304,Z5005,Z1304,Z1304⟩,⟨(R u45 Z2084 45),(R Z5998 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2855,Z6696,Z2855,Z2855⟩⟩,⟨⟨Z542,Z4214,Z542,Z542⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5185 u62 62) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2299 45),Z6170,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3100 124),Z7039,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3534,Z7357,(R u65 Z62 65)⟩,⟨(R Z906 u20 20),(R Z4733 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5523,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6382,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3733,(R (R (R Z7465 u16 16) u80 80) u104 104),Z247⟩,⟨Z1140,(R (R (R Z4887 u8 8) u62 62) u126 126),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5708,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),Z6546,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4013 u8 8),(R Z7707 u104 104),(R u65 Z434 65)⟩,⟨Z1354,(R (R Z5052 u62 62) u126 126),Z1354,Z1354⟩,⟨(R u108 Z2164 108),(R (R Z6044 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2893,(R (R Z6783 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z562,Z4354,Z562,Z562⟩,⟨(R u93 Z1486 93),Z5243,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6210,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3308 124),Z7106,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3586,(R (R Z7401 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z960 u20 20),(R Z4769 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1753,(R (R Z5557 u62 62) u126 126),Z1753,Z1753⟩,⟨(R u113 Z2553 113),(R Z6420 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z287,Z3794,Z7492,Z287⟩,⟨Z1169,Z4927,Z1169,Z1169⟩,⟨Z1947,(R (R Z5777 u62 62) u126 126),Z1947,Z1947⟩,⟨Z2779,Z6582,Z2779,Z2779⟩⟩,⟨⟨Z488,Z4071,Z7785,Z488⟩,⟨Z1383,Z5104,Z1383,Z1383⟩,⟨(R Z2211 u44 44),Z6084,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z2988 124),Z6834,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4416 u62 62) u126 126),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1502 29),Z5278,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z6256,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3339,(R (R Z7200 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3439,(R (R Z7296 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z718 u80 80),(R (R Z4548 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5436,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6309 u16 16) u80 80),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3642,(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R Z166 u8 8) u20 20)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4817 u8 8),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1818,Z5618,Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R Z6470 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z328,Z3854,(R Z7589 u104 104),Z328⟩,⟨(R (R Z1227 u8 8) u20 20),Z4980,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5962,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2840,(R Z6626 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,⟨Z1442,Z5148,Z1442,Z1442⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6134,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z6932 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z7318,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4667 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1632 u16 16),(R (R Z5479 u62 62) u126 126),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2508 113),(R (R Z6346 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3696,(R (R Z7449 u16 16) u80 80),(R u84 Z186 84)⟩,⟨Z1098,(R Z4852 u8 8),Z1098,Z1098⟩,⟨Z1848,(R (R Z5670 u62 62) u126 126),Z1848,Z1848⟩,⟨(R u124 Z2659 124),(R Z6504 u104 104),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z347,(R Z3978 u8 8),(R Z7684 u88 88),Z347⟩,⟨Z1321,Z5015,Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z6010,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2859,Z6712,Z2859,Z2859⟩⟩,⟨⟨Z546,(R (R Z4247 u62 62) u126 126),Z546,Z546⟩,⟨(R u124 Z1458 124),Z5211,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2308 45),Z6180,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u63 (R Z3232 u61 61) 63),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u63 (R Z3232 u61 61) 63),(R u63 (R Z3232 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R Z7372 u104 104),(R u65 Z66 65)⟩,⟨(R u84 Z922 84),(R (R (R Z4749 u8 8) u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5532,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6390,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z266,Z3741,(R (R Z7475 u16 16) u80 80),Z266⟩,⟨(R Z1144 u88 88),(R (R (R Z4899 u8 8) u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,(R (R Z5723 u62 62) u126 126),Z1924,Z1924⟩,⟨Z2731,Z6554,Z2731,Z2731⟩⟩,⟨⟨Z455,(R Z4028 u8 8),Z7735,Z455⟩,⟨Z1358,Z5062,Z1358,Z1358⟩,⟨(R u108 Z2173 108),(R Z6054 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2927 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z567,(R (R Z4364 u62 62) u126 126),Z567,Z567⟩,⟨(R u93 Z1490 93),Z5249,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6220,Z2329,Z2329⟩,⟨Z3317,(R Z7148 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,(R (R Z7406 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u84 Z970 84),(R Z4775 u8 8),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1759,Z5572,Z1759,Z1759⟩,⟨(R u113 Z2557 113),Z6432,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z291,Z3800,(R Z7503 u88 88),Z291⟩,⟨Z1186,Z4952,Z1186,Z1186⟩,⟨Z1968,Z5798,Z1968,Z1968⟩,⟨(R Z2784 u126 126),Z6590,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z495,Z4078,(R Z7806 u104 104),Z495⟩,⟨Z1407,(R (R Z5113 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u108 Z2217 108),Z6092,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3016 63),Z6847,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4462 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5296 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6264 u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3353,(R Z7228 u88 88),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R (R Z7301 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z722,(R (R Z4582 u62 62) u126 126),Z722,Z722⟩,⟨(R u93 Z1582 93),Z5445,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6314 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z174,Z3649,(R (R (R Z7433 u16 16) u80 80) u88 88),Z174⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4826 u8 8),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1824,(R (R Z5636 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u113 Z2614 113),(R Z6478 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z332,Z3868,(R Z7642 u88 88),Z332⟩,⟨(R u29 Z1261 29),(R (R Z4989 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2029 103),Z5974,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2845,Z6660,Z2845,Z2845⟩⟩,⟨⟨Z519,Z4167,Z519,Z519⟩,⟨(R u124 Z1446 124),Z5161,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2283 108),Z6146,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u124 Z3091 124),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R Z7338 u88 88),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4687 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u88 88),(R (R Z5501 u62 62) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),(R Z6354 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3710,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u1 Z195 1)⟩,⟨Z1114,(R Z4861 u8 8),Z1114,Z1114⟩,⟨(R u108 Z1858 108),Z5689,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u84 Z2667 84),Z6520,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z3991 u8 8),(R Z7689 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1328,Z5023,Z1328,Z1328⟩,⟨Z2133,Z6022,Z2133,Z2133⟩,⟨Z2868,(R Z6756 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z554,Z4318,Z554,Z554⟩,⟨(R u29 Z1471 29),Z5223,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),(R Z6188 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7080 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R Z7376 u104 104),(R u65 Z70 65)⟩,⟨Z926,(R Z4755 u8 8),Z926,Z926⟩,⟨Z1730,Z5538,Z1730,Z1730⟩,⟨(R u49 Z2529 49),(R Z6402 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z276,Z3761,(R (R Z7479 u16 16) u80 80),Z276⟩,⟨Z1148,Z4910,Z1148,Z1148⟩,⟨Z1931,(R (R Z5741 u62 62) u126 126),Z1931,Z1931⟩,⟨Z2757,Z6562,Z2757,Z2757⟩⟩,⟨⟨Z466,(R (R (R Z4042 u8 8) u62 62) u126 126),(R Z7746 u104 104),Z466⟩,⟨Z1364,Z5069,Z1364,Z1364⟩,⟨(R u108 Z2178 108),Z6062,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R Z2968 u60 60) u62 62),Z6813,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4384,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1494 93),Z5259,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3321,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R Z7410 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z988,(R Z4799 u8 8),Z988,Z988⟩,⟨Z1763,(R (R Z5582 u62 62) u126 126),Z1763,Z1763⟩,⟨(R u49 Z2576 49),Z6440,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z295,Z3818,(R Z7510 u88 88),Z295⟩,⟨(R Z1195 u88 88),Z4957,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1972 u104 104),(R (R Z5809 u62 62) u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2796 63),Z6598,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z499,Z4099,Z7834,Z499⟩,⟨Z1411,Z5121,Z1411,Z1411⟩,⟨(R u108 Z2224 108),Z6108,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3029 124),Z6855,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4472,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6278,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3373,(R Z7240 u104 104),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R (R Z7306 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z748 u16 16),Z4596,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1604 u127 127),Z5458,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2493 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z178,Z3668,(R (R Z7438 u16 16) u80 80),Z178⟩,⟨(R u93 Z1076 93),(R (R (R Z4836 u8 8) u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,(R (R Z5648 u62 62) u126 126),Z1831,Z1831⟩,⟨Z2626,(R Z6486 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u103 Z336 103),Z3882,(R (R Z7652 u88 88) u104 104),(R u103 Z336 103)⟩,⟨(R u93 Z1287 93),Z4998,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2047,Z5986,Z2047,Z2047⟩,⟨Z2850,Z6676,Z2850,Z2850⟩⟩,⟨⟨Z531,Z4200,Z531,Z531⟩,⟨(R u84 Z1450 84),(R (R Z5176 u62 62) u126 126),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6156,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z6947 u88 88),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R Z7345 u104 104),(R u1 Z42 1)⟩,⟨Z900,(R (R Z4704 u62 62) u126 126),Z900,Z900⟩,⟨(R (R Z1658 u80 80) u88 88),Z5515,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6362,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,(R (R Z7460 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1120,(R Z4869 u8 8),Z1120,Z1120⟩,⟨Z1871,(R (R Z5696 u62 62) u126 126),Z1871,Z1871⟩,⟨(R u84 Z2673 84),Z6536,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z406,(R Z3998 u8 8),Z7696,Z406⟩,⟨Z1347,Z5042,Z1347,Z1347⟩,⟨(R Z2158 u44 44),Z6034,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6770,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z558,Z4330,Z558,Z558⟩,⟨(R u29 Z1477 29),(R (R Z5233 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z6198,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 Z3274 63),Z7084,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,Z7387,(R u1 Z90 1)⟩,⟨Z936,(R Z4759 u8 8),Z936,Z936⟩,⟨Z1737,Z5547,Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z6412,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z283,Z3765,(R (R Z7486 u16 16) u80 80),Z283⟩,⟨Z1158,Z4923,Z1158,Z1158⟩,⟨Z1940,(R (R Z5759 u62 62) u126 126),Z1940,Z1940⟩,⟨Z2770,(R Z6570 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z476,Z4051,(R Z7771 u104 104),Z476⟩,⟨Z1375,Z5092,Z1375,Z1375⟩,⟨Z2187,(R Z6070 u104 104),Z2187,Z2187⟩,⟨(R u124 Z2975 124),Z6829,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z593,Z4408,Z593,Z593⟩,⟨(R u93 Z1498 93),Z5268,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),(R Z6246 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3327,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R (R Z7419 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u84 Z1023 84),(R Z4803 u8 8),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1788 u39 39),Z5601,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),(R Z6450 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z299,Z3825,Z7533,Z299⟩,⟨(R Z1199 u88 88),Z4967,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1976 u104 104),Z5843,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2816 103),(R Z6610 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z504,(R (R Z4116 u62 62) u126 126),Z504,Z504⟩,⟨Z1416,Z5132,Z1416,Z1416⟩,⟨Z2241,Z6118,Z2241,Z2241⟩,⟨(R Z3051 u127 127),Z6869,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4507 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z5424,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3385,Z7256,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,(R Z7269 u104 104),(R u1 Z4 1)⟩,⟨(R Z695 u16 16),Z4538,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),Z5432,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R (R Z6304 u16 16) u80 80) u88 88),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R Z163 u8 8),Z3635,(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z163 u8 8)⟩,⟨(R u84 Z1031 84),(R Z4814 u8 8),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 Z1808 103),Z5610,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2591 49),(R Z6460 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3848,(R Z7576 u88 88),(R (R Z322 u8 8) u39 39)⟩,⟨Z1216,Z4974,Z1216,Z1216⟩,⟨(R u103 Z2022 103),(R (R Z5864 u62 62) u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2829 103),(R Z6620 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z509,Z4136,Z509,Z509⟩,⟨(R (R Z1439 u20 20) u60 60),Z5142,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u108 Z2273 108),Z6128,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u124 Z3083 124),Z6877,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,Z7311,(R u65 Z30 65)⟩,⟨(R Z774 u80 80),(R (R Z4615 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1629 u16 16),Z5467,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2505 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3689,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u84 Z183 84)⟩,⟨Z1091,(R (R (R Z4847 u8 8) u62 62) u126 126),Z1091,Z1091⟩,⟨(R Z1842 u44 44),Z5659,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6498,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z3890,(R Z7674 u88 88),(R u103 Z344 103)⟩,⟨Z1307,Z5008,Z1307,Z1307⟩,⟨Z2107,(R Z6000 u104 104),Z2107,Z2107⟩,⟨Z2856,Z6698,Z2856,Z2856⟩⟩,⟨⟨Z543,Z4227,Z543,Z543⟩,⟨(R u124 Z1455 124),(R (R Z5188 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2301 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7054,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R Z7362 u104 104),(R u65 Z63 65)⟩,⟨(R Z907 u20 20),(R Z4736 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5525,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6384,Z2522,Z2522⟩⟩,⟨⟨Z255,Z3735,(R (R (R Z7466 u16 16) u80 80) u104 104),Z255⟩,⟨Z1141,(R Z4890 u8 8),Z1141,Z1141⟩,⟨(R u109 Z1906 109),Z5713,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z6548,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4016 u8 8),(R Z7709 u104 104),(R u65 Z440 65)⟩,⟨Z1355,Z5058,Z1355,Z1355⟩,⟨(R u108 Z2166 108),Z6046,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u49 Z2895 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z563,(R (R Z4361 u62 62) u126 126),Z563,Z563⟩,⟨(R u93 Z1487 93),(R (R Z5245 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z6212,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3309 124),(R (R Z7110 u88 88) u104 104),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R (R Z7402 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u84 Z967 84),(R Z4770 u8 8),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1754,Z5566,Z1754,Z1754⟩,⟨(R u113 Z2554 113),Z6426,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z288,Z3795,Z7495,Z288⟩,⟨Z1170,Z4931,Z1170,Z1170⟩,⟨Z1950,(R (R Z5781 u62 62) u126 126),Z1950,Z1950⟩,⟨(R Z2781 u126 126),Z6584,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z489,Z4074,Z7786,Z489⟩,⟨Z1386,Z5106,Z1386,Z1386⟩,⟨(R Z2212 u44 44),Z6086,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2997 u126 126),Z6842,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u108 Z606 108),Z4422,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1503 29),Z5281,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2381 u126 126),Z6258,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3341,(R (R Z7201 u16 16) u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R (R Z7297 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z719 u80 80),Z4553,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5439,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z6310 u16 16) u80 80),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3644,(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z167 u8 8) u20 20)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4819 u8 8),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1819,(R (R Z5623 u62 62) u126 126),Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R Z6472 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z329,Z3855,(R Z7608 u104 104),Z329⟩,⟨Z1254,Z4981,Z1254,Z1254⟩,⟨(R (R u103 Z2026 103) u104 104),Z5966,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2841,Z6654,Z2841,Z2841⟩⟩,⟨⟨Z513,Z4148,Z513,Z513⟩,⟨(R u124 Z1443 124),Z5150,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6136,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3087 124),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R Z7320 u88 88),Z35⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4668 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1639,Z5488,Z1639,Z1639⟩,⟨(R u113 Z2509 113),(R (R Z6348 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3699,(R (R Z7450 u16 16) u80 80),(R u84 Z187 84)⟩,⟨Z1107,(R Z4855 u8 8),Z1107,Z1107⟩,⟨(R u108 Z1852 108),Z5676,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u84 Z2661 84),Z6512,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z380,(R Z3979 u8 8),(R Z7686 u88 88),Z380⟩,⟨Z1322,Z5017,Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z6012,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2860,Z6743,Z2860,Z2860⟩⟩,⟨⟨Z548,(R (R Z4248 u62 62) u126 126),Z548,Z548⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5212,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6182,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u63 (R Z3233 u61 61) 63),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u63 (R Z3233 u61 61) 63),(R u63 (R Z3233 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3547,(R Z7373 u104 104),(R u65 Z67 65)⟩,⟨(R u84 Z923 84),(R Z4751 u8 8),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1712,Z5535,Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6392,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,Z3756,(R (R Z7476 u16 16) u80 80),Z267⟩,⟨(R Z1145 u88 88),Z4904,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1925,Z5734,Z1925,Z1925⟩,⟨Z2734,Z6556,Z2734,Z2734⟩⟩,⟨⟨Z459,(R Z4034 u8 8),Z7739,Z459⟩,⟨Z1359,Z5064,Z1359,Z1359⟩,⟨(R u108 Z2175 108),(R Z6056 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2933 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z568,Z4374,Z568,Z568⟩,⟨(R u93 Z1491 93),Z5253,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z6224,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,Z7158,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R (R Z7407 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u84 Z971 84),(R Z4777 u8 8),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1760,Z5573,Z1760,Z1760⟩,⟨(R u113 Z2558 113),Z6434,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,Z3811,(R Z7506 u88 88),Z292⟩,⟨Z1190,Z4954,Z1190,Z1190⟩,⟨Z1969,(R (R Z5800 u62 62) u126 126),Z1969,Z1969⟩,⟨(R Z2785 u126 126),Z6592,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z496,Z4080,(R Z7807 u104 104),Z496⟩,⟨Z1408,Z5116,Z1408,Z1408⟩,⟨(R u108 Z2219 108),Z6094,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3018 63),Z6850,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z618,(R (R Z4463 u62 62) u126 126),Z618,Z618⟩,⟨(R u93 Z1527 93),Z5298,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z6270,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3355,(R Z7237 u88 88),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R (R Z7302 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z724,(R (R Z4583 u62 62) u126 126),Z724,Z724⟩,⟨(R u93 Z1590 93),Z5448,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3651,(R (R Z7434 u16 16) u80 80),(R u84 Z175 84)⟩,⟨Z1042,(R Z4828 u8 8),Z1042,Z1042⟩,⟨Z1825,Z5639,Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R Z6480 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3875,(R Z7643 u88 88),(R u103 Z333 103)⟩,⟨Z1278,Z4991,Z1278,Z1278⟩,⟨Z2041,Z5978,Z2041,Z2041⟩,⟨Z2846,Z6662,Z2846,Z2846⟩⟩,⟨⟨Z522,(R (R Z4182 u62 62) u126 126),Z522,Z522⟩,⟨(R u84 Z1447 84),(R (R Z5163 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6148,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z6941 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,(R Z7341 u88 88),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4688 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),(R (R Z5504 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),(R Z6356 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3712,(R (R Z7455 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1116,(R Z4863 u8 8),Z1116,Z1116⟩,⟨(R u108 Z1859 108),(R (R Z5691 u62 62) u126 126),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6524,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z3992 u8 8),Z7691,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1330,(R (R Z5027 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2136,Z6024,Z2136,Z2136⟩,⟨Z2871,Z6758,Z2871,Z2871⟩⟩,⟨⟨Z555,Z4319,Z555,Z555⟩,⟨(R u29 Z1473 29),Z5226,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),Z6192,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3264,(R (R Z7081 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,Z7383,(R u65 Z71 65)⟩,⟨Z927,(R Z4756 u8 8),Z927,Z927⟩,⟨Z1734,(R (R Z5540 u62 62) u126 126),Z1734,Z1734⟩,⟨(R u49 Z2530 49),(R Z6404 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z277,Z3762,(R (R Z7481 u16 16) u80 80),Z277⟩,⟨Z1149,Z4911,Z1149,Z1149⟩,⟨Z1935,(R (R Z5745 u62 62) u126 126),Z1935,Z1935⟩,⟨(R Z2760 u62 62),Z6564,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z471,(R (R (R Z4043 u8 8) u62 62) u126 126),(R Z7747 u104 104),Z471⟩,⟨Z1368,(R (R Z5071 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2179,Z6064,Z2179,Z2179⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z6819 u88 88),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4388,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1495 93),Z5262,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z6238,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3323,(R (R Z7191 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z125 65)⟩,⟨(R u84 Z1017 84),(R Z4800 u8 8),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1765,Z5594,Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6442,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z296,Z3821,(R Z7511 u88 88),Z296⟩,⟨(R Z1196 u88 88),Z4959,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1973 u104 104),(R (R Z5812 u62 62) u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2802 63),Z6600,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z501,Z4106,Z501,Z501⟩,⟨Z1412,Z5123,Z1412,Z1412⟩,⟨(R u108 Z2225 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3033 124),(R Z6858 u104 104),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4474,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5308 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6280,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3375,Z7248,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,Z7307,(R u65 Z26 65)⟩,⟨Z750,Z4602,Z750,Z750⟩,⟨Z1606,Z5459,Z1606,Z1606⟩,⟨(R u49 Z2495 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3671,(R (R Z7439 u16 16) u80 80),(R u84 Z179 84)⟩,⟨(R u93 Z1077 93),(R Z4839 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z5653,Z1834,Z1834⟩,⟨Z2628,(R Z6488 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z340,Z3883,(R (R Z7661 u88 88) u104 104),Z340⟩,⟨(R u93 Z1292 93),(R (R Z5000 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5990,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2852,Z6680,Z2852,Z2852⟩⟩,⟨⟨Z536,Z4206,Z536,Z536⟩,⟨Z1451,Z5179,Z1451,Z1451⟩,⟨(R u108 Z2290 108),Z6158,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 Z3096 124),(R Z6951 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,Z7347,(R u1 Z43 1)⟩,⟨Z901,(R (R Z4714 u62 62) u126 126),Z901,Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5519 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6366,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z232 65)⟩,⟨Z1128,(R Z4872 u8 8),Z1128,Z1128⟩,⟨(R u45 Z1879 45),Z5698,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6537 u104 104),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4002 u8 8),(R Z7697 u104 104),(R u1 Z408 1)⟩,⟨Z1348,(R (R Z5045 u62 62) u126 126),Z1348,Z1348⟩,⟨(R Z2159 u44 44),Z6036,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6771 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z559,Z4332,Z559,Z559⟩,⟨(R (R u29 Z1483 29) u61 61),Z5235,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),Z6200,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3284,Z7086,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,(R (R Z7398 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z957 u20 20),(R Z4761 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1749,(R (R Z5549 u62 62) u126 126),Z1749,Z1749⟩,⟨(R u113 Z2550 113),Z6414,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z284,Z3769,(R (R Z7487 u16 16) u80 80),Z284⟩,⟨Z1160,Z4924,Z1160,Z1160⟩,⟨Z1943,Z5770,Z1943,Z1943⟩,⟨Z2772,(R Z6572 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z477,Z4062,(R Z7774 u104 104),Z477⟩,⟨Z1376,Z5093,Z1376,Z1376⟩,⟨Z2189,(R Z6072 u104 104),Z2189,Z2189⟩,⟨(R u124 Z2976 124),Z6830,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z594,(R (R Z4413 u62 62) u126 126),Z594,Z594⟩,⟨(R u93 Z1499 93),Z5271,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),(R Z6248 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3328,(R (R Z7196 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R (R Z7421 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u84 Z1024 84),(R Z4804 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1789,Z5602,Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R Z6452 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z3826,Z7537,Z300⟩,⟨Z1200,Z4968,Z1200,Z1200⟩,⟨(R u103 Z2015 103),(R (R Z5845 u62 62) u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2817,(R Z6612 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z505,Z4123,Z505,Z505⟩,⟨Z1419,(R (R Z5136 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u108 Z2269 108),Z6120,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3079 124),Z6872,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z671,(R (R Z4508 u62 62) u126 126),Z671,Z671⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6298 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3388,(R Z7257 u104 104),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3433,Z7278,(R u1 Z8 1)⟩,⟨Z696,(R (R Z4546 u62 62) u126 126),Z696,Z696⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5433,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6306 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3639,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1035 84),(R Z4815 u8 8),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u103 Z1809 103),Z5611,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2602 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3849,(R Z7577 u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4977 u62 62) u126 126),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u103 Z2023 103),Z5954,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2832 103),(R Z6622 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z510,Z4138,Z510,Z510⟩,⟨Z1440,Z5144,Z1440,Z1440⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6130,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z6902 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z7314,(R u65 Z31 65)⟩,⟨Z776,(R (R Z4616 u62 62) u126 126),Z776,Z776⟩,⟨(R Z1630 u16 16),(R (R Z5471 u62 62) u126 126),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2506 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3691,(R (R Z7447 u16 16) u80 80),(R u84 Z184 84)⟩,⟨Z1095,(R Z4849 u8 8),Z1095,Z1095⟩,⟨(R u108 Z1846 108),(R (R Z5661 u62 62) u126 126),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6500,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z345 103),(R Z3974 u8 8),(R Z7678 u88 88),(R u103 Z345 103)⟩,⟨Z1309,(R (R Z5010 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u109 Z2110 109),Z6006,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2857,Z6700,Z2857,Z2857⟩⟩,⟨⟨Z544,Z4231,Z544,Z544⟩,⟨(R u84 Z1456 84),Z5208,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2305 45),(R (R Z6176 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7068 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,Z7364,(R u65 Z64 65)⟩,⟨(R u84 Z920 84),(R Z4738 u8 8),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5527,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6386,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z256,Z3737,(R (R (R Z7467 u16 16) u80 80) u104 104),Z256⟩,⟨(R Z1142 u88 88),(R (R (R Z4892 u8 8) u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5715 u62 62) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2719 113),Z6550,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4024 u8 8),(R Z7711 u104 104),(R u65 Z441 65)⟩,⟨Z1356,Z5060,Z1356,Z1356⟩,⟨Z2170,Z6048,Z2170,Z2170⟩,⟨(R u49 Z2907 49),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z564,(R (R Z4362 u62 62) u126 126),Z564,Z564⟩,⟨(R u93 Z1488 93),Z5247,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z6216,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3310,(R Z7117 u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u1 Z102 1)⟩,⟨(R u84 Z968 84),(R Z4773 u8 8),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1755,Z5568,Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z6428,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z289,Z3797,(R Z7501 u88 88),Z289⟩,⟨Z1172,Z4932,Z1172,Z1172⟩,⟨Z1957,(R (R Z5784 u62 62) u126 126),Z1957,Z1957⟩,⟨(R Z2782 u126 126),Z6586,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z491,Z4075,(R Z7803 u104 104),Z491⟩,⟨Z1394,Z5108,Z1394,Z1394⟩,⟨(R Z2214 u44 44),Z6088,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2999,Z6843,Z2999,Z2999⟩⟩,⟨⟨(R u108 Z607 108),Z4426,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1505 29),(R (R Z5283 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z6260,Z2382,Z2382⟩,⟨Z3351,Z7202,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R (R Z7298 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z720 u80 80),Z4556,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2467 108),(R (R Z6312 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z172,Z3645,(R (R (R Z7431 u16 16) u80 80) u88 88),Z172⟩,⟨(R u84 Z1039 84),(R Z4822 u8 8),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1821,Z5632,Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R Z6474 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3861,Z7618,(R u103 Z330 103)⟩,⟨(R u29 Z1255 29),Z4985,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5970 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2843,Z6656,Z2843,Z2843⟩⟩,⟨⟨Z517,Z4162,Z517,Z517⟩,⟨(R u84 Z1444 84),(R (R Z5155 u62 62) u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2281 108),(R Z6138 u104 104),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z3089 124),(R (R Z6935 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R Z7324 u104 104),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4685 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1645,(R (R Z5492 u62 62) u126 126),Z1645,Z1645⟩,⟨(R u113 Z2510 113),Z6350,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z189,Z3707,(R (R Z7451 u16 16) u80 80),Z189⟩,⟨Z1108,(R (R (R Z4857 u8 8) u62 62) u126 126),Z1108,Z1108⟩,⟨(R u108 Z1853 108),(R (R Z5678 u62 62) u126 126),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6516,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z3984 u8 8),(R Z7687 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1323,(R (R Z5019 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z6014,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2864,(R (R Z6749 u16 16) u80 80),Z2864,Z2864⟩⟩,⟨⟨Z550,Z4314,Z550,Z550⟩,⟨(R u29 Z1468 29),Z5218,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6184,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u63 (R Z3234 u61 61) 63),(R (R Z7077 u16 16) u80 80),(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,(R Z7374 u104 104),(R u65 Z68 65)⟩,⟨(R u84 Z924 84),(R Z4753 u8 8),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1723,Z5536,Z1723,Z1723⟩,⟨(R u49 Z2527 49),Z6394,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3758,(R (R Z7477 u16 16) u80 80),(R Z270 u8 8)⟩,⟨Z1146,Z4907,Z1146,Z1146⟩,⟨Z1927,(R (R Z5736 u62 62) u126 126),Z1927,Z1927⟩,⟨Z2750,Z6558,Z2750,Z2750⟩⟩,⟨⟨Z460,(R Z4036 u8 8),Z7740,Z460⟩,⟨Z1360,Z5066,Z1360,Z1360⟩,⟨(R u108 Z2176 108),Z6058,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2942,(R (R Z6792 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z573,Z4378,Z573,Z573⟩,⟨(R u93 Z1492 93),Z5254,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6228,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,(R Z7180 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,(R (R Z7408 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z979,(R Z4780 u8 8),Z979,Z979⟩,⟨Z1761,(R (R Z5575 u62 62) u126 126),Z1761,Z1761⟩,⟨Z2574,Z6436,Z2574,Z2574⟩⟩,⟨⟨Z293,Z3813,(R Z7507 u88 88),Z293⟩,⟨Z1191,Z4955,Z1191,Z1191⟩,⟨Z1970,Z5803,Z1970,Z1970⟩,⟨(R Z2786 u126 126),Z6594,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z497,Z4082,(R Z7808 u104 104),Z497⟩,⟨Z1409,Z5117,Z1409,Z1409⟩,⟨(R u108 Z2220 108),Z6096,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3023 u60 60),Z6851,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4470,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),Z5299,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6272,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3357,Z7238,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R (R Z7303 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z746 u16 16),(R (R Z4584 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2491 49),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z176,Z3652,(R (R Z7435 u16 16) u80 80),Z176⟩,⟨(R u29 Z1044 29),(R Z4829 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,(R (R Z5641 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R Z6482 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z334,Z3880,(R (R Z7644 u88 88) u104 104),Z334⟩,⟨(R u93 Z1281 93),Z4992,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2042,Z5980,Z2042,Z2042⟩,⟨Z2847,Z6668,Z2847,Z2847⟩⟩,⟨⟨Z524,(R (R Z4183 u62 62) u126 126),Z524,Z524⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5172,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6152,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3093 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3503,(R Z7342 u88 88),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4702 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5510,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6358,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3715,(R (R Z7456 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1117,(R Z4864 u8 8),Z1117,Z1117⟩,⟨Z1860,Z5693,Z1860,Z1860⟩,⟨(R u124 Z2671 124),Z6528,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z3994 u8 8),Z7692,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1341,Z5038,Z1341,Z1341⟩,⟨Z2156,Z6026,Z2156,Z2156⟩,⟨Z2877,Z6759,Z2877,Z2877⟩⟩,⟨⟨Z556,Z4322,Z556,Z556⟩,⟨(R u29 Z1474 29),Z5228,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z6194,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u63 Z3272 63),Z7082,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z88,Z3574,Z7384,Z88⟩,⟨Z929,(R Z4757 u8 8),Z929,Z929⟩,⟨Z1735,Z5544,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6408,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z281,Z3763,(R (R Z7482 u16 16) u80 80),Z281⟩,⟨Z1154,Z4915,Z1154,Z1154⟩,⟨Z1936,(R (R Z5748 u62 62) u126 126),Z1936,Z1936⟩,⟨Z2763,Z6566,Z2763,Z2763⟩⟩,⟨⟨Z472,(R (R (R Z4044 u8 8) u62 62) u126 126),Z7754,Z472⟩,⟨Z1369,Z5089,Z1369,Z1369⟩,⟨Z2180,Z6066,Z2180,Z2180⟩,⟨(R Z2970 u60 60),(R Z6820 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4405,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1496 93),Z5264,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),Z6242,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3325,(R (R Z7192 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z126 65)⟩,⟨(R u84 Z1018 84),(R Z4801 u8 8),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1773,(R (R Z5596 u62 62) u126 126),Z1773,Z1773⟩,⟨(R u49 Z2578 49),Z6446,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z297,Z3823,Z7513,Z297⟩,⟨(R Z1197 u88 88),Z4962,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1974 u104 104),Z5839,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2805 63),(R Z6606 u104 104),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z502,(R (R Z4114 u62 62) u126 126),Z502,Z502⟩,⟨Z1413,(R (R Z5125 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2229,(R (R Z6112 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u124 Z3034 124),(R Z6861 u104 104),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4487,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z5418,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),Z6288,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3382,Z7252,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R Z7308 u88 88),(R u65 Z27 65)⟩,⟨(R Z771 u80 80),Z4604,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1624,(R (R Z5462 u62 62) u126 126),Z1624,Z1624⟩,⟨(R u49 Z2496 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z180,Z3672,(R (R Z7442 u16 16) u80 80),Z180⟩,⟨(R u93 Z1082 93),(R Z4840 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z5654,Z1837,Z1837⟩,⟨(R Z2649 u60 60),(R Z6492 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z341 103),Z3884,(R (R Z7662 u88 88) u104 104),(R u103 Z341 103)⟩,⟨(R u93 Z1293 93),Z5002,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5992,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2853,Z6692,Z2853,Z2853⟩⟩,⟨⟨Z539,Z4211,Z539,Z539⟩,⟨(R u124 Z1452 124),(R (R Z5181 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2297 45),Z6162,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6991,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,(R Z7354 u104 104),(R u1 Z44 1)⟩,⟨(R Z904 u20 20),(R (R Z4715 u62 62) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5521,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z6368,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z233 65)⟩,⟨Z1138,(R (R (R Z4874 u8 8) u62 62) u126 126),Z1138,Z1138⟩,⟨(R u45 Z1880 45),(R (R Z5700 u62 62) u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2682 49),(R Z6538 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4006 u8 8),Z7699,(R u1 Z414 1)⟩,⟨Z1350,Z5047,Z1350,Z1350⟩,⟨(R Z2160 u44 44),Z6038,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6773,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z560,Z4334,Z560,Z560⟩,⟨(R u93 Z1484 93),Z5238,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),(R Z6202 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3290 u60 60) u62 62),Z7089,(R (R Z3290 u60 60) u62 62),(R (R Z3290 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3582,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z92 1)⟩,⟨(R Z958 u20 20),(R Z4764 u8 8),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1750,Z5552,Z1750,Z1750⟩,⟨(R u113 Z2551 113),Z6416,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z285,Z3773,(R (R Z7488 u16 16) u80 80),Z285⟩,⟨Z1165,Z4925,Z1165,Z1165⟩,⟨Z1945,(R (R Z5772 u62 62) u126 126),Z1945,Z1945⟩,⟨Z2773,Z6578,Z2773,Z2773⟩⟩,⟨⟨Z478,Z4065,(R Z7775 u104 104),Z478⟩,⟨Z1380,Z5098,Z1380,Z1380⟩,⟨Z2209,Z6078,Z2209,Z2209⟩,⟨(R u124 Z2986 124),(R Z6831 u104 104),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4414 u62 62) u126 126),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1500,Z5273,Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z6252,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3333,(R (R Z7197 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R (R Z7422 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u84 Z1025 84),(R Z4806 u8 8),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z1796 103),Z5604,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2588 49),(R Z6454 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z314,Z3830,Z7552,Z314⟩,⟨Z1203,Z4970,Z1203,Z1203⟩,⟨(R u103 Z2016 103),(R (R Z5848 u62 62) u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2819 103),(R Z6614 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z506,Z4124,Z506,Z506⟩,⟨Z1425,Z5138,Z1425,Z1425⟩,⟨(R u108 Z2270 108),(R Z6122 u88 88),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3080 124),Z6873,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4516,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1556 29),Z5427,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R (R Z6300 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3390,Z7259,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3434,(R (R Z7293 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z715,(R (R Z4547 u62 62) u126 126),Z715,Z715⟩,⟨(R u29 Z1567 29),Z5434,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2459 u16 16),(R (R Z6308 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R Z165 u20 20),Z3641,(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z165 u20 20)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4816 u8 8),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1815,(R (R Z5615 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3852,Z7578,(R (R Z325 u8 8) u39 39)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4979,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5958,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2835 u127 127),(R Z6624 u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z511,Z4143,Z511,Z511⟩,⟨(R u84 Z1441 84),(R (R Z5146 u62 62) u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6132,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z3085 124),(R Z6909 u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z7316,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4666 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1631 u16 16),Z5474,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2507 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3694,(R (R Z7448 u16 16) u80 80),Z185⟩,⟨Z1096,(R Z4850 u8 8),Z1096,Z1096⟩,⟨Z1847,Z5666,Z1847,Z1847⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6502 u104 104),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z346 103),(R Z3976 u8 8),(R Z7681 u88 88),(R u103 Z346 103)⟩,⟨Z1310,Z5014,Z1310,Z1310⟩,⟨(R u109 Z2115 109),Z6008,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2858,Z6704,Z2858,Z2858⟩⟩,⟨⟨Z545,(R (R Z4246 u62 62) u126 126),Z545,Z545⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5209,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2306 45),Z6178,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u63 Z3216 63),(R (R Z7069 u16 16) u80 80),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R Z7371 u104 104),(R u65 Z65 65)⟩,⟨(R u84 Z921 84),(R Z4741 u8 8),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5530 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6388,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z264,Z3738,(R (R Z7474 u16 16) u80 80),Z264⟩,⟨(R Z1143 u88 88),(R (R (R Z4896 u8 8) u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5718,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2720 113),Z6552,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4027 u8 8),Z7718,(R u65 Z447 65)⟩,⟨Z1357,Z5061,Z1357,Z1357⟩,⟨Z2171,Z6050,Z2171,Z2171⟩,⟨(R u113 Z2921 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,(R (R Z4363 u62 62) u126 126),Z565,Z565⟩,⟨(R u93 Z1489 93),Z5248,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z6218,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7129 u104 104),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3593,(R (R Z7405 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u84 Z969 84),(R Z4774 u8 8),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1756,(R (R Z5570 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6430,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z290,Z3799,(R Z7502 u88 88),Z290⟩,⟨Z1174,(R (R Z4935 u62 62) u126 126),Z1174,Z1174⟩,⟨Z1967,Z5796,Z1967,Z1967⟩,⟨Z2783,Z6588,Z2783,Z2783⟩⟩,⟨⟨Z492,Z4077,(R Z7804 u104 104),Z492⟩,⟨Z1406,Z5109,Z1406,Z1406⟩,⟨Z2215,Z6090,Z2215,Z2215⟩,⟨(R u63 Z3011 63),Z6846,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4442,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1506 29),Z5294,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),(R Z6262 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,(R Z7203 u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u65 Z20 65)⟩,⟨(R Z721 u80 80),Z4576,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1581 93),Z5444,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2473 108),(R (R Z6313 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u84 Z173 84),Z3647,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u84 Z173 84)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R (R Z4824 u8 8) u62 62) u126 126),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1822,Z5634,Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R Z6476 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z331,Z3866,(R Z7641 u88 88),Z331⟩,⟨(R u29 Z1260 29),Z4987,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5972 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2844,Z6658,Z2844,Z2844⟩⟩,⟨⟨Z518,Z4164,Z518,Z518⟩,⟨Z1445,Z5158,Z1445,Z1445⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6140 u104 104),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z6936 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R Z7332 u88 88),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4686 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5497 u62 62) u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6352,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3708,(R (R Z7452 u16 16) u80 80),Z194⟩,⟨Z1111,(R Z4859 u8 8),Z1111,Z1111⟩,⟨Z1854,Z5687,Z1854,Z1854⟩,⟨(R u124 Z2665 124),Z6518,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z3990 u8 8),Z7688,(R (R Z401 u80 80) u104 104)⟩,⟨Z1327,Z5022,Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z6018,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,Z6755,Z2867,Z2867⟩⟩,⟨⟨Z551,Z4316,Z551,Z551⟩,⟨(R u29 Z1469 29),(R (R Z5220 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),(R Z6186 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u63 (R Z3235 u61 61) 63),(R (R Z7078 u16 16) u80 80),(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,(R Z7375 u104 104),(R u65 Z69 65)⟩,⟨(R u84 Z925 84),(R Z4754 u8 8),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1729,Z5537,Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z6398,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z275,Z3759,(R (R Z7478 u16 16) u80 80),Z275⟩,⟨(R Z1147 u88 88),Z4909,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1928,Z5739,Z1928,Z1928⟩,⟨(R Z2756 u62 62),Z6560,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z465,(R (R (R Z4041 u8 8) u62 62) u126 126),(R Z7743 u104 104),Z465⟩,⟨Z1363,Z5067,Z1363,Z1363⟩,⟨(R u108 Z2177 108),Z6060,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2946,Z6801,Z2946,Z2946⟩⟩,⟨⟨Z579,Z4382,Z579,Z579⟩,⟨(R u93 Z1493 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3320,(R (R Z7188 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R (R Z7409 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z980,(R (R (R Z4782 u8 8) u62 62) u126 126),Z980,Z980⟩,⟨Z1762,(R (R Z5579 u62 62) u126 126),Z1762,Z1762⟩,⟨Z2575,Z6438,Z2575,Z2575⟩⟩,⟨⟨Z294,Z3816,(R Z7508 u88 88),Z294⟩,⟨Z1193,Z4956,Z1193,Z1193⟩,⟨(R Z1971 u104 104),(R (R Z5805 u62 62) u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2787,Z6596,Z2787,Z2787⟩⟩,⟨⟨Z498,Z4094,Z7833,Z498⟩,⟨Z1410,Z5118,Z1410,Z1410⟩,⟨(R u108 Z2223 108),Z6106,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3028 124),Z6854,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4471,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z6276,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3359,Z7239,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R (R Z7305 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z747 u16 16),Z4595,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),Z5457,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3656,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u84 Z177 84)⟩,⟨(R u93 Z1070 93),(R Z4834 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,(R (R Z5645 u62 62) u126 126),Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R Z6484 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3881,(R Z7651 u88 88),(R u103 Z335 103)⟩,⟨(R u93 Z1286 93),Z4997,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,(R Z5982 u88 88),Z2044,Z2044⟩,⟨Z2849,Z6674,Z2849,Z2849⟩⟩,⟨⟨Z525,(R (R Z4184 u62 62) u126 126),Z525,Z525⟩,⟨(R u124 Z1449 124),Z5174,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6154,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z6945 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,Z7344,(R u1 Z41 1)⟩,⟨Z883,(R (R Z4703 u62 62) u126 126),Z883,Z883⟩,⟨(R (R Z1657 u80 80) u88 88),Z5512,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6360,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R (R Z7459 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1119,(R (R (R Z4866 u8 8) u62 62) u126 126),Z1119,Z1119⟩,⟨(R Z1867 u104 104),Z5694,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6534,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z3996 u8 8),Z7695,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1342,(R (R Z5040 u62 62) u126 126),Z1342,Z1342⟩,⟨(R Z2157 u44 44),Z6030,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2887 u104 104),Z6769,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z557,Z4326,Z557,Z557⟩,⟨(R u29 Z1475 29),Z5231,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z6196,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u63 Z3273 63),(R Z7083 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,Z7386,(R u1 Z89 1)⟩,⟨Z934,(R Z4758 u8 8),Z934,Z934⟩,⟨Z1736,Z5545,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z6410,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z282,Z3764,(R (R Z7484 u16 16) u80 80),Z282⟩,⟨Z1155,(R (R Z4919 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1937,Z5757,Z1937,Z1937⟩,⟨Z2764,Z6568,Z2764,Z2764⟩⟩,⟨⟨Z475,Z4050,Z7762,Z475⟩,⟨Z1370,Z5090,Z1370,Z1370⟩,⟨Z2182,Z6068,Z2182,Z2182⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z6821 u88 88) u104 104),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4406,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1497 93),(R (R Z5266 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z6244,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3326,(R (R Z7193 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R (R Z7418 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u84 Z1019 84),(R Z4802 u8 8),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1774,Z5599,Z1774,Z1774⟩,⟨(R u49 Z2579 49),Z6448,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z298,Z3824,Z7516,Z298⟩,⟨(R Z1198 u88 88),(R (R Z4964 u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1975,(R (R Z5841 u62 62) u126 126),Z1975,Z1975⟩,⟨(R Z2810 u39 39),(R Z6608 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z503,(R (R Z4115 u62 62) u126 126),Z503,Z503⟩,⟨Z1414,Z5129,Z1414,Z1414⟩,⟨Z2235,Z6114,Z2235,Z2235⟩,⟨(R u124 Z3035 124),(R Z6862 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4506 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,Z5422,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3384,Z7255,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,Z7309,(R u65 Z28 65)⟩,⟨(R Z772 u80 80),Z4608,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1627 u16 16),Z5464,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2497 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3675,(R (R Z7443 u16 16) u80 80),(R u84 Z181 84)⟩,⟨(R u93 Z1083 93),(R Z4842 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1839 u44 44),Z5656,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6494,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z342 103),Z3885,(R (R Z7663 u88 88) u104 104),(R u103 Z342 103)⟩,⟨(R u93 Z1299 93),Z5003,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨Z2854,Z6694,Z2854,Z2854⟩⟩,⟨⟨Z541,Z4212,Z541,Z541⟩,⟨(R u84 Z1453 84),Z5183,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2298 45),Z6164,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7000,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,Z7356,(R u1 Z45 1)⟩,⟨(R Z905 u20 20),(R (R Z4716 u62 62) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5522,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6378,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z244,Z3724,(R (R (R Z7464 u16 16) u80 80) u104 104),Z244⟩,⟨Z1139,(R Z4885 u8 8),Z1139,Z1139⟩,⟨(R Z1894 u39 39),(R (R Z5703 u62 62) u126 126),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2693 49),(R Z6540 u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4012 u8 8),(R Z7706 u104 104),(R u1 Z421 1)⟩,⟨Z1353,(R (R Z5049 u62 62) u126 126),Z1353,Z1353⟩,⟨(R Z2162 u44 44),(R (R Z6042 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z561,Z4336,Z561,Z561⟩,⟨(R u93 Z1485 93),Z5241,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R Z6204 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3307 124),(R Z7099 u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3585,(R (R Z7400 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z959 u20 20),(R (R (R Z4766 u8 8) u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1751,Z5555,Z1751,Z1751⟩,⟨(R u113 Z2552 113),(R Z6418 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z286,Z3793,(R Z7489 u88 88),Z286⟩,⟨Z1167,Z4926,Z1167,Z1167⟩,⟨Z1946,Z5775,Z1946,Z1946⟩,⟨Z2776,Z6580,Z2776,Z2776⟩⟩,⟨⟨Z486,Z4070,Z7782,Z486⟩,⟨Z1381,(R (R Z5100 u62 62) u126 126),Z1381,Z1381⟩,⟨(R Z2210 u44 44),Z6082,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z2987 124),Z6833,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4415 u62 62) u126 126),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1501 29),(R (R Z5275 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6254,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3337,(R (R Z7199 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R (R (R Z7423 u16 16) u80 80) u88 88),Z141⟩,⟨(R u84 Z1029 84),(R Z4809 u8 8),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u103 Z1797 103),(R (R Z5606 u62 62) u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2589 49),(R Z6456 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z317,Z3843,(R Z7567 u88 88),Z317⟩,⟨Z1205,Z4972,Z1205,Z1205⟩,⟨(R u103 Z2019 103),(R (R Z5855 u62 62) u126 126),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2820,(R Z6616 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z507,Z4130,Z507,Z507⟩,⟨(R (R Z1437 u20 20) u60 60),Z5139,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6124 u88 88),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6874,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4528,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5429 u62 62) u126 126),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2443,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2443,Z2443⟩,⟨Z3422,Z7260,Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38443 ok38443)
