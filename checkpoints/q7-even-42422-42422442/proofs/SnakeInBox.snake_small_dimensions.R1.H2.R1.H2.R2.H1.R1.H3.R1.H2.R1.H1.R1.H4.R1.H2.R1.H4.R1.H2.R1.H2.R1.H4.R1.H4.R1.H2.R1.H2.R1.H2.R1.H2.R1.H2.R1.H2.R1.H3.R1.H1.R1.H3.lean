import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s31473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 855771350710796430) (lf 7527055291976643887128) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548349) (lf 109963377180726) (lf 1548349) (lf 1548349)) (node (lf 1810637) (lf 82473304375316) (lf 1810637) (lf 1810637))) (node (node (lf 92919001325703) (lf 878288798956634136) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112224777) (lf 7084369465202851627036) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027664485213765386246) (lf 698139315632504846) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 16375513156) (lf 7449927751) (lf 7449927751))) (node (node (lf 663561) (lf 783720904101576748) (lf 663561) (lf 663561)) (node (lf 1071961176664227982) (lf 112160789856286) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939107644646129676) (lf 7674476113383164837896) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16309182643) (lf 7969930279830390702118) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145159) (lf 1008913531800387648) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015642742935) (lf 8265006130714777223212) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 1153030365385375752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326211) (lf 8707836094666878156880) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3539287) (lf 1335435) (lf 1335435)) (node (lf 99517413531813) (lf 9298023787849274884120) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058205) (lf 117660629778496) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457315920) (lf 101165136543766) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9597722763) (lf 10939990040) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962468516) (lf 9298077833243826683932) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 40136939708425) (lf 11141341222) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 127557845188696) (lf 7047028777) (lf 7047028777))) (node (node (lf 10182836929063844724740) (lf 13087637548) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388627) (lf 8264925063722461151272) (lf 12282388627) (lf 12282388627)) (node (lf 16040730823) (lf 7674512142180183867400) (lf 16040730823) (lf 16040730823)) (node (lf 16577880247) (lf 8707836081472738623544) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092846101) (lf 13690830915) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543159) (lf 7084360467899201519662) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 9003083039456151584776) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 1153056760509939822) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3260777) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 7379409283991684235292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292335) (lf 9298167937122211463254) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1153030366324899862) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093899) (lf 918841536836894748) (lf 112710479093899) (lf 112710479093899)) (node (lf 7315234853) (lf 7379472335485979164702) (lf 7315234853) (lf 7315234853)) (node (lf 57730333745161) (lf 891802896575283236) (lf 57730333745161) (lf 57730333745161)) (node (lf 1071986469458493610) (lf 17181818990) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10537312389) (lf 1135002771931029550) (lf 10537312389) (lf 10537312389)) (node (lf 134702322573461) (lf 105564391079976) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 129751499767816) (lf 6510223433) (lf 6510223433)) (node (lf 1693418338862694456) (lf 972891874627551300) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 828746454143238280) (lf 5829873772398985314328) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 7896125293534955274286) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509721) (lf 7969930265536739541004) (lf 123709622509721) (lf 123709622509721)) (lf 3522847))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 7527046286976412385308) (lf 1384489) (lf 1384489)) (node (lf 1597507) (lf 1071941932593037320) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 127554489745446) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480971) (lf 918841536971112478) (lf 10671480971) (lf 10671480971)) (node (lf 1433647) (lf 98966650126366) (lf 1433647) (lf 1433647)) (node (lf 1044953874766045320) (lf 127553751547972) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 201218077835366) (lf 9002983975657512042532) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 84023517546404981246148614) (lf 900827140072210486) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 9297942734051098345516) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482329) (lf 1153012773199069192) (lf 16443482329) (lf 16443482329)) (node (lf 1139544861982818492) (lf 8707800060372300988486) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10478164998020038606860) (lf 9297870665461944008728) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1007677) (lf 7527172400960118521908) (lf 1007677) (lf 1007677)) (node (lf 1810587) (lf 1153012773601722382) (lf 1810587) (lf 1810587)) (lf 3359031)))) (node (node (node (node (lf 548883) (lf 3211591) (lf 548883) (lf 548883)) (node (lf 417827) (lf 9297942723055982067736) (lf 417827) (lf 417827)) (node (lf 8389140541) (lf 8265105215404137693238) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 118757188632596) (lf 14832738461) (lf 14832738461))) (node (node (lf 110511187370117) (lf 810731500307120152) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999369) (lf 9297978754052024352796) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430052551) (lf 85221681168398) (lf 14430052551) (lf 14430052551)) (node (lf 6912794663) (lf 118760544075846) (lf 6912794663) (lf 6912794663))) (node (node (lf 10134659219) (lf 864785690951942188) (lf 10134659219) (lf 10134659219)) (node (lf 4362461225) (lf 9298167906335885885470) (lf 4362461225) (lf 4362461225)) (node (lf 130306960662733) (lf 78074452492296) (lf 130306960662733) (lf 130306960662733)) (node (lf 16980549875) (lf 9076770953051996094502) (lf 16980549875) (lf 16980549875))) (node (node (lf 7896026202252887867526) (lf 1135012667535679552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 8265042159511796252716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 8781587002582412951560) (lf 135804250415315) (lf 135804250415315)) (node (lf 3514795) (lf 9003074071839315427408) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 112160387203096) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091037) (lf 112163608428616) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474257) (lf 118757322850326) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624270987) (lf 1135014318682636312) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 123155772080156) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 1007684) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108541542568) (lf 135254426697816) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516071190675) (lf 878301994572759086) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 7084360464600666636328) (lf 1482805) (lf 1482805)) (node (lf 13624729743) (lf 6124994647185017716744) (lf 13624729743) (lf 13624729743)) (node (lf 1112522164304265398) (lf 1153040264211398712) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330573028832560988180) (lf 1008923970718318659) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542185) (lf 9297969756748374245422) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973401673) (lf 78074720927756) (lf 5973401673) (lf 5973401673)) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 86871887822876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564847) (lf 698136016694919176) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 101166076067876) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 10469531676) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 6641611579735509680158) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 828753601303609382) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639757) (lf 6789149506826970382372) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 878307492533633076) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 9298059825442386935848) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 17180983304) (lf 123709085556937) (lf 123709085556937)) (node (lf 2072701) (lf 1098992666072973380) (lf 2072701) (lf 2072701))) (node (node (lf 972878684850651272) (lf 7526974227183351070744) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288703145) (lf 123156980039726) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564270233) (lf 1153003977508569102) (lf 14564270233) (lf 14564270233)) (lf 3260709))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241189) (lf 9297933718055750565916) (lf 57727112241189) (lf 57727112241189)) (node (lf 680003) (lf 698136016963354636) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 12348588088) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745222791) (lf 10603749406) (lf 11745222791) (lf 11745222791)) (node (lf 25841409253391) (lf 100066161770526) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925323) (lf 936857584546742342) (lf 1925323) (lf 1925323)) (node (lf 1958123) (lf 1153055656032239652) (lf 1958123) (lf 1958123))) (node (node (lf 87421443301511) (lf 12215148598) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104703966975552176150) (lf 7896017206044386557996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 120960776290452) (lf 936823494653018120) (lf 120960776290452) (lf 120960776290452)) (node (lf 17181884606) (lf 8560262136579375169606) (lf 17181884606) (lf 17181884606))) (node (node (lf 990895282651873420) (lf 7084306412609045069848) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 94905178124558540946620442) (lf 112162266251316) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 120960373571738) (lf 140747018371086) (lf 120960373571738) (lf 120960373571738)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 98966247473176) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 9298167919530025418806) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 135249863294996) (lf 6376054815) (lf 6376054815))) (node (node (lf 900803497552822404) (lf 878307490654584856) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716168335497) (lf 105563585773596) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503909063) (lf 1044920335231418382) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 17181491270) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 918841537910636588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 368681) (lf 7084324435803647606824) (lf 368681) (lf 368681)) (node (lf 1062970472298815690) (lf 8781289765007005958152) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104664461493) (lf 972878680487919672) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13745439023113) (lf 13422362691) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 8265060173910305767468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 8560262102494514708488) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 8781713147352444665944) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 9298122867041077215256) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592287) (lf 123158724870216) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652184) (lf 17181098006) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 5167489035) (lf 878296495806578716) (lf 5167489035) (lf 5167489035)) (node (lf 11611234443) (lf 6420223629252828135454) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 15570526312) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108407095464) (lf 134155988795496) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 12147925139) (lf 918841538044854318) (lf 12147925139) (lf 12147925139)) (node (lf 64324987297813) (lf 98967321215016) (lf 64324987297813) (lf 64324987297813)) (node (lf 114362766901390) (lf 90169080578056) (lf 114362766901390) (lf 114362766901390)) (node (lf 7986815065) (lf 1153052358839484472) (lf 7986815065) (lf 7986815065))) (node (node (lf 101715094462613) (lf 1135024766928781398) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639465) (lf 100067235512366) (lf 3825639465) (lf 3825639465)) (node (lf 53332287234073) (lf 127552744914956) (lf 53332287234073) (lf 53332287234073)) (lf 3391773))) (node (node (node (lf 2617319431) (lf 3309935) (lf 2617319431) (lf 2617319431)) (node (lf 127005875314855) (lf 7527028272577902870556) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197744825) (lf 747682759421771784) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 129753378816036) (lf 1990891) (lf 1990891))) (node (node (lf 918828891447050372) (lf 774708756708950046) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739076749) (lf 7895990176750040891422) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668971721) (lf 1044926383417786406) (lf 128107668971721) (lf 128107668971721)) (node (lf 139104127590573) (lf 7969822192339821985828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830433718279) (lf 1008913530995081268) (lf 47830433718279) (lf 47830433718279)) (node (lf 9002857885867424759972) (lf 8265105207707556298792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761491) (lf 8781388844198808289288) (lf 1761491) (lf 1761491)) (node (lf 14020088513050138345532) (lf 1098997064119550020) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1286299) (lf 6346391613663047041048) (lf 1286299) (lf 1286299)) (node (lf 7084382990303170461848) (lf 7527091336166825705524) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 761939) (lf 114358739402766) (lf 761939) (lf 761939)) (lf 3211559))) (node (node (node (lf 13355901063) (lf 3441021) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174537) (lf 95667980976156) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336097181701) (lf 747682759690207244) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241445) (lf 127555697705016) (lf 15638241445) (lf 15638241445))) (node (node (lf 122893) (lf 774711505823563816) (lf 122893) (lf 122893)) (node (lf 131403384971407) (lf 8265006123018195828766) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 1071965573368102982) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 1153022670817132582) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879239) (lf 900827140743299136) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015777091751) (lf 7084369473998944649260) (lf 105015777091751) (lf 105015777091751)) (node (lf 134155184308372) (lf 140746615717896) (lf 134155184308372) (lf 134155184308372)) (node (lf 17249050817) (lf 9076770970644182138950) (lf 17249050817) (lf 17249050817))) (node (node (lf 10551960965571011592206) (lf 6641602569237720039448) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548443) (lf 9298122882434240004148) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 7969930266636251168782) (lf 6510321693) (lf 6510321693)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 100065759117336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559213) (lf 8265060184905422045248) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 1098959680724041748) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900812294652502148) (lf 963853888912908312) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 128105521160357) (lf 9298059818845317169180) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 936833944576983060) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 130855843250256) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004497941) (lf 1008900880973979692) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 94569274638376) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472298815628) (lf 81372987424776) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 2023543) (lf 9076689898154307928120) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 963882483530252364) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813337) (lf 117659287601196) (lf 31339772813337) (lf 31339772813337)) (node (lf 972895731106496662) (lf 1153040260990173192) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3457297) (lf 9076897090125446414440) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 6198817663272125448220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575607) (lf 123158993305676) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 7969822184643240591382) (lf 876647) (lf 876647))) (node (node (lf 5167751181) (lf 878301993364799516) (lf 5167751181) (lf 5167751181)) (node (lf 15771984011) (lf 8264898036627138740254) (lf 15771984011) (lf 15771984011)) (node (lf 57729259970569) (lf 16510050422) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 134156257230956) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190661) (lf 11677319203) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 8264961092519480180776) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 108860778528776) (lf 1712209) (lf 1712209)) (node (lf 7852597305) (lf 1044943972181000260) (lf 7852597305) (lf 7852597305))) (node (node (lf 101715094446217) (lf 1135030259721961539) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543129) (lf 105564793733166) (lf 4362543129) (lf 4362543129)) (node (lf 15101272279) (lf 9002749775282748817420) (lf 15101272279) (lf 15101272279)) (lf 3522845))) (node (node (node (lf 4764852231) (lf 3277175) (lf 4764852231) (lf 4764852231)) (node (lf 8486322024707362447522) (lf 6641602571436743295004) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231151800) (lf 936833943771676680) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 101166210285606) (lf 1990819) (lf 1990819))) (node (node (lf 3154239499) (lf 878301993499017246) (lf 3154239499) (lf 3154239499)) (node (lf 1062944631225090188) (lf 7084360459103108497438) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044953874766045382) (lf 140749837656120) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1135037413930598572) (lf 7969885242734605287460) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 30238650327047) (lf 1135006070465912884) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002857885867424645268) (lf 138549740404776) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 7305658325498614562824) (lf 14430134419) (lf 14430134419)) (node (lf 1153060609204256988) (lf 140753461166148) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1286173) (lf 7084261376612771282968) (lf 1286173) (lf 1286173)) (node (lf 864792845361676440) (lf 7527136372163099492404) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 680011) (lf 135249460641806) (lf 680011) (lf 680011)) (lf 3375413))) (node (node (node (lf 2751668233) (lf 3383707) (lf 2751668233) (lf 2751668233)) (node (lf 2751766537) (lf 7896017197248293535772) (lf 2751766537) (lf 2751766537)) (node (lf 11953940559313576148996) (lf 936833944040112140) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 13288128580) (lf 1892455) (lf 1892455))) (node (node (lf 663567) (lf 918841537642201128) (lf 663567) (lf 663567)) (node (lf 855780147877691534) (lf 7896107270340352737310) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947140) (lf 1044953871208480856) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443662547) (lf 140748628983846) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145171) (lf 963875879145439267) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 8264961094718503436332) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 8707754990291166740488) (lf 65426915254295) (lf 65426915254295)) (node (lf 3162371) (lf 1153052359779008582) (lf 3162371) (lf 3162371))) (node (node (lf 855771350710796430) (lf 8264916047727113371672) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466539) (lf 7527136373262611120182) (lf 1466539) (lf 1466539)) (node (lf 1843421) (lf 1153040261392826382) (lf 1843421) (lf 1843421)) (lf 3522881))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 155653) (lf 155653)) (node (lf 303139) (lf 7895990173451506008088) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 8265060179407863906358) (lf 4362575925) (lf 4362575925)) (node (lf 2072797) (lf 101165002326036) (lf 2072797) (lf 2072797))) (node (node (lf 110511187370119) (lf 756688304778575896) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825541129) (lf 7527091322972686172188) (lf 3825541129) (lf 3825541129)) (node (lf 12027736542807803314182) (lf 10403037198) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 16509747268) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225023080049508360) (lf 878297596391964716) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 8781505959233624260750) (lf 9298077834343338311710) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 8707493781512778776584) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1108019665060905138) (lf 8707836071577133973542) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 6715326495144419672198) (lf 12886237248) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 105564659515436) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511405016791359471638) (lf 7969930263337716285448) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3350935) (lf 8781623070961850581072) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3211609) (lf 1597579) (lf 1597579)) (node (lf 95119098552453) (lf 7896107267041817853976) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980091061) (lf 123158187999296) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401323098192) (lf 10066886678) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11476770955) (lf 10201096216) (lf 11476770955) (lf 11476770955)) (node (lf 1044928033423917192) (lf 8265105201110486532124) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852103) (lf 12349300792) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282128667113555558440) (lf 129756868477016) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10182836931262867980292) (lf 1135001675037114412) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16308953267) (lf 95668786282536) (lf 16308953267) (lf 16308953267)) (node (lf 14027382927) (lf 8707529810309797806088) (lf 14027382927) (lf 14027382927)) (node (lf 16577781975) (lf 8781623057767711047736) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846089) (lf 13691805772) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772715033) (lf 7527082325669036064814) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287348809) (lf 9076870015751124008968) (lf 53332287348809) (lf 53332287348809)) (lf 3211543))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952419553314) (lf 7526983236581629083676) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819292319) (lf 138552827412566) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 8707800033984021921814) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835723) (lf 963877533110681628) (lf 112711552835723) (lf 112711552835723)) (node (lf 7315234829) (lf 7527046288075924013086) (lf 7315234829) (lf 7315234829)) (node (lf 99135754527527676485861384) (lf 1044925283906158628) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 135256305746036) (lf 1941613) (lf 1941613))) (node (node (lf 12147990677) (lf 1135014320159031342) (lf 12147990677) (lf 12147990677)) (node (lf 103916265447589) (lf 7527172394363048755240) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432137) (lf 130851011411976) (lf 14027432137) (lf 14027432137)) (node (lf 1693418338057388088) (lf 1044949469739221060) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 972861642219094152) (lf 6346382606463792283672) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719529) (lf 112161863598126) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311441666201) (lf 1153052355886694412) (lf 119311441666201) (lf 119311441666201)) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3506553) (lf 10134560903) (lf 10134560903)) (node (lf 2751782949) (lf 7895981168451274506268) (lf 2751782949) (lf 2751782949)) (node (lf 565315) (lf 1098963530357309448) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 130853024677926) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745222795) (lf 963857187447791646) (lf 11745222795) (lf 11745222795)) (node (lf 3154436111) (lf 7084369466302363254814) (lf 3154436111) (lf 3154436111)) (node (lf 1679563) (lf 129752774836292) (lf 1679563) (lf 1679563)) (node (lf 1648378493627318318) (lf 9076770951952484466724) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 87421443301523) (lf 918834384642531382) (lf 87421443301523) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 7084360466799689891884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832836757) (lf 7674674271766769500168) (lf 14832836757) (lf 14832836757)) (node (lf 17249001711) (lf 8781587036667273412678) (lf 17249001711) (lf 17249001711))) (node (node (lf 846763051944411276) (lf 6420223625954293252120) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516147) (lf 109963242962996) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 7969822180245194080270) (lf 1728715) (lf 1728715)) (lf 3408183)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 6715425574329711493144) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 117659958689846) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 127553281785876) (lf 16980353181) (lf 16980353181))) (node (node (lf 110512261111941) (lf 878300893584719896) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168335525) (lf 7527136358968959959068) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 891797947900542990) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 127556637229126) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 878307491996762156) (lf 12013707411) (lf 12013707411)) (node (lf 385065) (lf 138549069316126) (lf 385065) (lf 385065)) (node (lf 121510062301325) (lf 6051171642093026263048) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104664576181) (lf 1153051258119880742) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551489900678) (lf 1135014321366990912) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 109962706092076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 9002947931467330224136) (lf 119311441649815) (lf 119311441649815)) (node (lf 3547567) (lf 9003056061838852423768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 125905424130181) (lf 9298077831044803428376) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564735) (lf 9298077857433082495048) (lf 1564735) (lf 1564735)) (node (lf 141302345441489) (lf 127553416003606) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 7453250302387237781643) (lf 878288799225069596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 9298167905236374257692) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 13288824902) (lf 48933166964745) (lf 48933166964745)) (node (lf 1049465172316979368) (lf 17181638744) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10268876947) (lf 864786790463569966) (lf 10268876947) (lf 10268876947)) (node (lf 31339638464533) (lf 7379508369780556333096) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040681615) (lf 7305586267904576503816) (lf 16040681615) (lf 16040681615)) (node (lf 7986913385) (lf 9003056044246666379320) (lf 7986913385) (lf 7986913385))) (node (node (lf 10330573028832560988168) (lf 14362001475) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542169) (lf 7084369475098456277038) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106505241) (lf 101164465455116) (lf 48934106505241) (lf 48934106505241)) (lf 3490073))) (node (node (node (lf 738671712145571973) (lf 3162479) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 100617059377319) (lf 9297870667660967264284) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564831) (lf 698140414741495816) (lf 1564831) (lf 1564831)) (node (lf 1990887) (lf 114360215797796) (lf 1990887) (lf 1990887))) (node (node (lf 112711552966797) (lf 13087506460) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125901) (lf 6715398556030482104350) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906183) (lf 91269867536422) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127639725) (lf 8560036937906308562980) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830433718291) (lf 918841538447507508) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702591025301) (lf 7896125290236420390952) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 6125057697579801018376) (lf 123159329734856) (lf 123159329734856)) (node (lf 14020088513050675347548) (lf 1107999865461932100) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 237595) (lf 85772107743256) (lf 237595) (lf 237595)) (node (lf 106115288703129) (lf 138550143057966) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622395033) (lf 90169483231246) (lf 123709622395033) (lf 123709622395033)) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (node (lf 3825541159) (lf 7084333436405832597532) (lf 3825541159) (lf 3825541159)) (node (lf 1630403) (lf 698139315498287116) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 108863999754296) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745353871) (lf 13087522846) (lf 11745353871) (lf 11745353871)) (node (lf 61026049777679) (lf 7379562407478526738462) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 972886381565771846) (lf 1663115) (lf 1663115)) (node (lf 16040943791) (lf 7674674288259443916838) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985504407) (lf 12214362166) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407757334) (lf 8264952087519248678956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269854691476) (lf 972852292208853000) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17181819070) (lf 8707836089169320017990) (lf 17181819070) (lf 17181819070))) (node (node (lf 8117414155484147122316) (lf 7379454317788934766616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564861) (lf 9298077846437966217268) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 7674737325460087685134) (lf 1810525) (lf 1810525)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 7084369463003828371480) (lf 1351717) (lf 1351717)) (node (lf 8389107757) (lf 138550679928886) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 17181081620) (lf 1843297) (lf 1843297))) (node (node (lf 900812293645844612) (lf 900803493190197272) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128105521160359) (lf 9298023790048298139676) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430036103) (lf 1062934733740933134) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 118761215164496) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 963864884028997667) (lf 1220629) (lf 1220629)) (node (lf 532525) (lf 7379472340983537303592) (lf 532525) (lf 532525)) (node (lf 990906280989769868) (lf 9002650693891923230728) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16980549813) (lf 140749836943416) (lf 16980549813) (lf 16980549813))) (node (node (lf 31337759301653) (lf 13423370312) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 112161729380396) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 8707836055084459556872) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293449) (lf 9003074076237361938520) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 123155503644696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309039) (lf 138551887888456) (lf 4228309039) (lf 4228309039)) (node (lf 140752589652176) (lf 7305658333195195957270) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 5167489029) (lf 878297595318222876) (lf 5167489029) (lf 5167489029)) (node (lf 15772000427) (lf 7084306415907579953182) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 15838961772) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 135255500439656) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657349) (lf 963865983540813870) (lf 86321931657349) (lf 86321931657349)) (node (lf 93089501971846011145191444) (lf 7084369471799921393704) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130855844003982) (lf 91268592222216) (lf 130855844003982) (lf 130855844003982)) (node (lf 7986815033) (lf 9076897063737167347768) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094462601) (lf 15033720928) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639449) (lf 9297978763947629002798) (lf 3825639449) (lf 3825639449)) (node (lf 6510288921) (lf 129751768203276) (lf 6510288921) (lf 6510288921)) (lf 3440925))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 8264898035527627112476) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197728441) (lf 828747552714588168) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 134151425392676) (lf 1925315) (lf 1925315))) (node (node (lf 918828892453707914) (lf 774706001822973982) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130304812884109) (lf 8264925058224903012382) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311039013001) (lf 1062940781927301158) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307497500845) (lf 8560118002699601379364) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47832447000599) (lf 12080930868) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 117659019165736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1990867) (lf 9002749773083725561864) (lf 1990867) (lf 1990867)) (node (lf 114852565098911132447113276) (lf 140751984590916) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302683) (lf 6420178589958019465240) (lf 1302683) (lf 1302683)) (node (lf 864792845495992472) (lf 8264961099116549947444) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761931) (lf 118756785979406) (lf 761931) (lf 761931)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3473789) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 9297942725255005323292) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953940561512800755778) (lf 828747552983023628) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443613413) (lf 129754720993336) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435940877) (lf 783718705078321192) (lf 5435940877) (lf 5435940877)) (node (lf 105015105872015) (lf 105563719991326) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 1044949473161969744) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 891803990382641190) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782161559) (lf 918839882200645667) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 7379517379178834346028) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 7674737322161552801800) (lf 1761367) (lf 1761367)) (node (lf 17248821441) (lf 1153040265150922822) (lf 17248821441) (lf 17248821441))) (node (node (lf 10551960982613777399830) (lf 7084324427007554584600) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564851) (lf 123157382692916) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 8781623034677966864398) (lf 8389369933) (lf 8389369933)) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 7527136356769936703512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559197) (lf 112163071557696) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517712) (lf 7674737328758622568468) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 963877532842246168) (lf 1138699) (lf 1138699)) (node (lf 128104447385737) (lf 7896125283639350624284) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453701) (lf 10403102742) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 134154378182736) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465157) (lf 1008913530458210348) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282405043) (lf 6715398561528040243240) (lf 12282405043) (lf 12282405043)) (node (lf 14027415751) (lf 6051198663690790535176) (lf 14027415751) (lf 14027415751)) (node (lf 7986667575) (lf 1153030368606601272) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846103) (lf 1008918477656555596) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655861) (lf 123156845821996) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270019068054) (lf 1153049057083326472) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178773) (lf 1153052362329145452) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 6346391615862070296604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 9298167931624653324364) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 9076626829067826954262) (lf 843843) (lf 843843))) (node (node (lf 24740957888517) (lf 864776894858919964) (lf 24740957888517) (lf 24740957888517)) (node (lf 8633859947400709554314) (lf 92369580261406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 2097307) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 135255768875116) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268876933) (lf 11678277678) (lf 10268876933) (lf 10268876933)) (node (lf 101716973740197) (lf 100066832859176) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 114358336749576) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852466233) (lf 1062958370958917700) (lf 7852466233) (lf 7852466233))) (node (node (lf 119307280490633) (lf 16912769148) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825541145) (lf 9298023799943902789678) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 1153011673955860492) (lf 14564384969) (lf 14564384969)) (lf 3359007))) (node (node (node (lf 2617434119) (lf 3375481) (lf 2617434119) (lf 2617434119)) (node (lf 8486285992611741450374) (lf 6715389547731715719196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140750441922748) (lf 972862740790706184) (lf 140750441922748) (lf 140750441922748)) (node (lf 8929278100447367282850) (lf 11140628518) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3154370575) (lf 864777994168983582) (lf 3154370575) (lf 3154370575)) (node (lf 1062952877763674252) (lf 7379508364282998194206) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 972891882211819656) (lf 108862053597252) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1067481769849749676) (lf 9002902910864219226148) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47830836371463) (lf 1135014320561684532) (lf 47830836371463) (lf 47830836371463)) (node (lf 1499191) (lf 7527055302971760164908) (lf 1499191) (lf 1499191)) (node (lf 16443449555) (lf 7674593206973476683784) (lf 16443449555) (lf 16443449555)) (node (lf 1153060609204256956) (lf 140753863868484) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10478020865789331144716) (lf 7379409281792660979736) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516157) (lf 7896071253637961613364) (lf 516157) (lf 516157)) (node (lf 104576584825608356753915930) (lf 17181032462) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3391797))) (node (node (node (lf 4899151881) (lf 112163272884259) (lf 4899151881) (lf 4899151881)) (node (lf 7046766629) (lf 8264952078723155656732) (lf 7046766629) (lf 7046766629)) (node (lf 11953940561512599404548) (lf 1044920335097200652) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449944167) (lf 13959299140) (lf 7449944167) (lf 7449944167))) (node (node (lf 106505) (lf 11275624488) (lf 106505) (lf 106505)) (node (lf 1071961176664260774) (lf 109961766567966) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344237589254090412032012) (lf 1062977065811017832) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443662515) (lf 7674737338654227218470) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488007) (lf 963875879145463872) (lf 100615985488007) (lf 100615985488007)) (node (lf 100617327796375) (lf 100067101294636) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 8781541966586139164680) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 1153055658313941062) (lf 3187075) (lf 3187075))) (node (node (lf 87421510402190) (lf 94568200896536) (lf 87421510402190) (lf 87421510402190)) (node (lf 1466523) (lf 8265006136212335362102) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1153051256509267982) (lf 15101305037) (lf 15101305037)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 548869) (lf 548869)) (node (lf 319523) (lf 8264925054926368129048) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 112162400469046) (lf 4362575917) (lf 4362575917)) (node (lf 1810589) (lf 9932668948) (lf 1810589) (lf 1810589))) (node (node (lf 110512261111943) (lf 774708756306296856) (lf 110512261111943) (lf 110512261111943)) (node (lf 7046897705) (lf 8264961085922410414108) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 738675560569667598) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 2097220) (lf 7986798663) (lf 7986798663))) (node (node (lf 1204243) (lf 810742501865848876) (lf 1204243) (lf 1204243)) (node (lf 4362461229) (lf 117658348077086) (lf 4362461229) (lf 4362461229)) (node (lf 114912724082829) (lf 5460875831733246869512) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 8781623047872106397734) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 12885450816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 9298023798844391161900) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 8560226073697495678984) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3416479) (lf 9076770976141740277840) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 109961363914776) (lf 125905692598437) (lf 125905692598437)) (node (lf 12684992669) (lf 9298167925027583557696) (lf 12684992669) (lf 12684992669)) (node (lf 123709890961617) (lf 108861718052886) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624254603) (lf 13087473688) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279962468488) (lf 117658213859356) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874311) (lf 12349038648) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474212521) (lf 130856380121176) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10182836931263069331460) (lf 1135001672419401772) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16308920467) (lf 9297942731852075089960) (lf 16308920467) (lf 16308920467)) (node (lf 16040730767) (lf 8781316786604770230280) (lf 16040730767) (lf 16040730767)) (node (lf 16577781943) (lf 9002983986652628320312) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428896601853558792) (lf 1135019264605519939) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655849) (lf 8264952088618760306734) (lf 3825655849) (lf 3825655849)) (node (lf 6510288983) (lf 1153052355618258952) (lf 6510288983) (lf 6510288983)) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 7895918118056491204636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564855) (lf 138553498501216) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 1153052356557783062) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 1008892084880957468) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403915789) (lf 8264916051025648255006) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013063) (lf 1062939682415673380) (lf 119311039013063) (lf 119311039013063)) (node (lf 68726792233005) (lf 17181868148) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147925125) (lf 819754092724666420) (lf 12147925125) (lf 12147925125)) (node (lf 103916265447573) (lf 7896107275837910876200) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206733) (lf 134149546344456) (lf 15101206733) (lf 15101206733)) (node (lf 1693417238545760312) (lf 1062963868517138500) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 972878684850667668) (lf 6420169582758764707864) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719513) (lf 9298077843139431333934) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272265) (lf 675618013994729486) (lf 15101272265) (lf 15101272265)) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3539321) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 8264916049926136627228) (lf 31338833174565) (lf 31338833174565)) (node (lf 581699) (lf 1107970729612066824) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 135251071254566) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911367) (lf 963877533244899358) (lf 96217938911367) (lf 96217938911367)) (node (lf 7449468967) (lf 7527091324072197799966) (lf 7449468967) (lf 7449468967)) (node (lf 15772262603) (lf 130852286480452) (lf 15772262603) (lf 15772262603)) (node (lf 201218077835310) (lf 1153051257985663012) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 100615582834835) (lf 963870381587324982) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 7379508371979579588652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443449493) (lf 1153022668803866632) (lf 16443449493) (lf 16443449493)) (node (lf 17248936127) (lf 9002947965552190685254) (lf 17248936127) (lf 17248936127))) (node (node (lf 990878240020267148) (lf 6641584554839210524696) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516123) (lf 9298059832039456702516) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 1153022669206519822) (lf 1728667) (lf 1728667)) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 7084360455804573614104) (lf 1368227) (lf 1368227)) (node (lf 4094074909) (lf 9298122883533751631926) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 129752305074196) (lf 6510338135) (lf 6510338135))) (node (node (lf 110512261243017) (lf 819738699561877528) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 7896071240443822080028) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 936833944174329870) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 134153707094086) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 900827139401121836) (lf 12013723795) (lf 12013723795)) (node (lf 532527) (lf 6420241649148895789096) (lf 532527) (lf 532527)) (node (lf 130306155323533) (lf 7305550239107557474312) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662517) (lf 1153055656166457382) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026205551422750854) (lf 963880284506996808) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 9298059827641410191404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 9076734907762302648328) (lf 135804250415255) (lf 135804250415255)) (node (lf 3383707) (lf 9076843038133824847960) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 8265105198911463276568) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 117661166649416) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214430691536) (lf 129752439291926) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1155085) (lf 756694358065217564) (lf 1155085) (lf 1155085)) (node (lf 3154468875) (lf 138548935098396) (lf 3154468875) (lf 3154468875)) (node (lf 57729259986953) (lf 13959913552) (lf 57729259986953) (lf 57729259986953)) (node (lf 1049465172316979368) (lf 129757942218856) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516339626131) (lf 878307492130979886) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864357) (lf 7527082322370501181480) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040648847) (lf 7969669054559328321544) (lf 16040648847) (lf 16040648847)) (node (lf 7986913369) (lf 9076843020541638803512) (lf 7986913369) (lf 7986913369))) (node (node (lf 10330573028832560971784) (lf 14362894422) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543157) (lf 7527091332868290822190) (lf 4362543157) (lf 4362543157)) (node (lf 5973401625) (lf 114358605185036) (lf 5973401625) (lf 5973401625)) (lf 3522841))) (node (node (node (lf 1006706695) (lf 3244399) (lf 1006706695) (lf 1006706695)) (node (lf 96218610196615) (lf 7084306414808068325404) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581121) (lf 10402988040) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 118758262374436) (lf 1892547) (lf 1892547))) (node (node (lf 774704907278172292) (lf 1134992876326379548) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915460010125) (lf 7084333437505344225310) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502125705) (lf 891803996086911014) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307900154029) (lf 9002758795676143108132) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 30238650343447) (lf 963869282075697204) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322458773) (lf 112161460944936) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 7305649318299359805448) (lf 1728595) (lf 1728595)) (node (lf 14020088513050675347516) (lf 140751447654468) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 253979) (lf 9297861658262689251352) (lf 253979) (lf 253979)) (node (lf 101716973658265) (lf 7084369478396991160372) (lf 101716973658265) (lf 101716973658265)) (node (lf 1008925627905540248) (lf 101164599672846) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 2751782921) (lf 7527055294175667142684) (lf 2751782921) (lf 2751782921)) (node (lf 1663171) (lf 10403020812) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 114361557975096) (lf 15906709733) (lf 15906709733))) (node (node (lf 783713206178758790) (lf 1134993975838007326) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 96218744414351) (lf 7527136360068471586846) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772246155) (lf 1044943975603830854) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 7969822193439333613606) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171548823) (lf 1135007169977540662) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107957927) (lf 98967589650476) (lf 101717107957927) (lf 101717107957927)) (node (lf 134154915823764) (lf 1044909887320522760) (lf 134154915823764) (lf 134154915823764)) (node (lf 16510730430) (lf 8781623065464292442182) (lf 16510730430) (lf 16510730430))) (node (node (lf 1302559) (lf 8264898033328603856920) (lf 1302559) (lf 1302559)) (node (lf 1548467) (lf 8265105214304626065460) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 7969885230639977381902) (lf 6510321741) (lf 6510321741)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 7896026202248525037592) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107741) (lf 109964048269376) (lf 8389107741) (lf 8389107741)) (node (lf 53332690018385) (lf 7674674278363839266836) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7379454317793297612932) (lf 918817891968114712) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 7527172387765978988572) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503777927) (lf 1071941932995690510) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 127557308317776) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944596496403) (lf 963864884029186092) (lf 15944596496403) (lf 15944596496403)) (node (lf 532521) (lf 7895981175048344272936) (lf 532521) (lf 532521)) (node (lf 8707854109071898132620) (lf 9076437670186895654920) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443547829) (lf 7674737348549831868472) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945346069) (lf 1135017070347386952) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558581) (lf 9298077842039919706156) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 8781623031379431981064) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 9076870059731589120088) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 9298167903037351002136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309023) (lf 117661435084876) (lf 4228309023) (lf 4228309023)) (node (lf 140752589619408) (lf 828744799372115990) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 3020136461) (lf 810737553593761820) (lf 3020136461) (lf 3020136461)) (node (lf 11745452171) (lf 7379454321087469649950) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 15973179502) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 17181769832) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339658901) (lf 963877534318641198) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337380) (lf 7379517376979811090472) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130855843971214) (lf 101164197019656) (lf 130855843971214) (lf 130855843971214)) (node (lf 7986683961) (lf 936857579513495620) (lf 7986683961) (lf 7986683961))) (node (node (lf 119307280507017) (lf 15033172035) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953443865) (lf 7527136368864564609070) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973286937) (lf 135249326424076) (lf 5973286937) (lf 5973286937)) (lf 3473693))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (node (lf 127005875364007) (lf 92369446043676) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115624304824) (lf 85221278515208) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 135250937036836) (lf 1925283) (lf 1925283))) (node (node (lf 918828892453707908) (lf 783713201077731358) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 846771849111306380) (lf 95668115193886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035209) (lf 1071947981182058534) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127393965) (lf 1153022670682914852) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 30238650327059) (lf 12080144436) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002839869819446395028) (lf 123156577386536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728659) (lf 1153011673687425032) (lf 1728659) (lf 1728659)) (node (lf 141304224719085) (lf 140753058463812) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269907) (lf 6641539518842936737816) (lf 1269907) (lf 1269907)) (node (lf 833265998702641304) (lf 100067638165556) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1007709) (lf 127552879132686) (lf 1007709) (lf 1007709)) (lf 3309863))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 7084360458003596869660) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953832472922519257092) (lf 85221546950668) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676901) (lf 135252279214136) (lf 15906676901) (lf 15906676901))) (node (node (lf 122889) (lf 810740302842593320) (lf 122889) (lf 122889)) (node (lf 131404458746023) (lf 9298023791147809767454) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162573) (lf 1062963871671484496) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958063) (lf 936839987327434790) (lf 1958063) (lf 1958063))) (node (node (lf 100615985488019) (lf 918839882200670272) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 7527091331768779194412) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 7969885227341442498568) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304224555201) (lf 1153049061244076102) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10551960982613777399822) (lf 7379472332187444281368) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564843) (lf 138550545711156) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 9002983963562884136974) (lf 6241755165) (lf 6241755165)) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 8265006119719660945432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980123837) (lf 9298077853035035983936) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348696) (lf 8707800032884510294036) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1006739467) (lf 1008889885857701912) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160329) (lf 8265060165114212745244) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964805) (lf 85222218039318) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 135253889826896) (lf 15503777959) (lf 15503777959))) (node (node (lf 83417800140907063963435012) (lf 11544059948) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170899) (lf 7379481348182792060968) (lf 12148170899) (lf 12148170899)) (node (lf 16040730827) (lf 6124985639985762959368) (lf 16040730827) (lf 16040730827)) (node (lf 13798700558169410289718) (lf 9076734934150581715000) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 31337759285257) (lf 1008918473160097859) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 9298167914032467279916) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108004270018969750) (lf 9003074032256896827400) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3195157) (lf 1153055660864077932) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 6420178592157042720796) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 138552156323916) (lf 12953575583) (lf 12953575583)) (node (lf 942147) (lf 936831191234412566) (lf 942147) (lf 942147))) (node (node (lf 42334217805837) (lf 900827138327379996) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 6420241643651337650206) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 747687708499165220) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 17181802604) (lf 16040943819) (lf 16040943819))) (node (node (lf 12147957909) (lf 11677491246) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740181) (lf 7527136365566029725736) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448841) (lf 118756383326216) (lf 5436448841) (lf 5436448841)) (node (lf 7047159865) (lf 1098987168514752580) (lf 7047159865) (lf 7047159865))) (node (node (lf 119309428007061) (lf 16912449603) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719541) (lf 109962840309806) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564384921) (lf 1153012773467504652) (lf 14564384921) (lf 14564384921)) (lf 3408159))) (node (node (node (lf 4764917767) (lf 3408249) (lf 4764917767) (lf 4764917767)) (node (lf 8486322021408760414342) (lf 7084324429206577840156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441922744) (lf 1044920334828765192) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876069) (lf 114360350015526) (lf 1876069) (lf 1876069))) (node (node (lf 25840603750411) (lf 864777994370547742) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709974640019669132) (lf 7527082316872943042590) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747592) (lf 114359611818052) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413930401964) (lf 1153030367264423972) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 47832447049751) (lf 864791188308672547) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 8264925065921484406828) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352149) (lf 7969741112153366380552) (lf 14564352149) (lf 14564352149)) (node (lf 1153060609204125884) (lf 7969930297422576746566) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10478164980977407000588) (lf 7895918115857467949080) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499763) (lf 8265006135112823734324) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 1153011674090078222) (lf 1810643) (lf 1810643)) (lf 3424565))) (node (node (node (lf 40134926082057) (lf 878287699444989976) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 98966515908636) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 1062934733606715404) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 14496235588) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435924489) (lf 13087604776) (lf 5435924489) (lf 5435924489)) (node (lf 1071952929991475342) (lf 9298059819944828796958) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827885064449117683724) (lf 1071986464089030764) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577880275) (lf 7969885243834116915238) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532423) (lf 1008911880586788928) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968418983) (lf 7379562415175108132908) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151174) (lf 9002902895471056437256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 1153056757825585222) (lf 3260675) (lf 3260675))) (node (node (lf 104464276209814) (lf 9297933715856727310360) (lf 104464276209814) (lf 104464276209814)) (node (lf 1400987) (lf 105565330604086) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1153052356020912142) (lf 16980386013) (lf 16980386013)) (lf 3178821))))) (node (node (node (node (node (lf 548871) (lf 3162439) (lf 548871) (lf 548871)) (node (lf 352291) (lf 95667712540696) (lf 352291) (lf 352291)) (node (lf 4362575901) (lf 9298077847537477845046) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 114359142055956) (lf 16980353229) (lf 16980353229))) (node (node (lf 92919001325701) (lf 878297595049787416) (lf 92919001325701) (lf 92919001325701)) (node (lf 7046766601) (lf 100066027552796) (lf 7046766601) (lf 7046766601)) (node (lf 12027736550504384708614) (lf 747682759824424974) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 114362497499206) (lf 7986798631) (lf 7986798631))) (node (node (lf 1543675923) (lf 819749701120606252) (lf 1543675923) (lf 1543675923)) (node (lf 385069) (lf 123155906297886) (lf 385069) (lf 385069)) (node (lf 130305886871693) (lf 5534662808028219293704) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389566517) (lf 9002983976757023670310) (lf 8389566517) (lf 8389566517))) (node (node (lf 7896026205551489900690) (lf 13087801408) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 7527172396562072010796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 8707800026287440527368) (lf 119311441748167) (lf 119311441748167)) (node (lf 3449251) (lf 1153040265822011472) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 99517145063557) (lf 9298059816646293913624) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091053) (lf 138551351017536) (lf 16980091053) (lf 16980091053)) (node (lf 141302345474265) (lf 114359276273686) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 11476787339) (lf 1134990677303123992) (lf 11476787339) (lf 11476787339)) (node (lf 1044936279962452104) (lf 9298122869240100470812) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120453641) (lf 1269828) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 134154915053656) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86321931657363) (lf 1135014320024813612) (lf 86321931657363) (lf 86321931657363)) (node (lf 8929043885775664726162) (lf 6715425583125804515368) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040681671) (lf 82472499068936) (lf 16040681671) (lf 16040681671)) (node (lf 16577650871) (lf 9076770962947600744504) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330573011789929414664) (lf 1135019269370642508) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825655833) (lf 98967723868206) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348761) (lf 1153055654153191432) (lf 53332287348761) (lf 53332287348761)) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 8264852999531353325596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819226783) (lf 698134917183275016) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 91270471270436) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093893) (lf 10940022812) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 94568603549726) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 1071946881670430756) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429720636300764741676) (lf 17181884534) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6641530511650192507012) (lf 864790088998453300) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 109962437656616) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 135249057988616) (lf 15101206729) (lf 15101206729)) (node (lf 1024123) (lf 1071971067906097220) (lf 1024123) (lf 1024123))) (node (node (lf 972878684850667656) (lf 7084252369413516525592) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107875993) (lf 117659421818926) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272217) (lf 7305586271203111387150) (lf 15101272217) (lf 15101272217)) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 94568469331996) (lf 22542605918217) (lf 22542605918217)) (node (lf 614467) (lf 140747891343368) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 17181229094) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671480967) (lf 1008893184392585246) (lf 10671480967) (lf 10671480967)) (node (lf 7449468943) (lf 8264961087021922041886) (lf 7449468943) (lf 7449468943)) (node (lf 13758980235) (lf 135250333057092) (lf 13758980235) (lf 13758980235)) (node (lf 201218077802542) (lf 1153052357497307172) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 118207768879251) (lf 1008906378532118582) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 7527082324569524437036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134155184308434) (lf 891787497708224520) (lf 134155184308434) (lf 134155184308434)) (node (lf 17181884654) (lf 9076734941847163109446) (lf 17181884654) (lf 17181884654))) (node (node (lf 990895282651873428) (lf 6715371531134182948888) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1007679) (lf 7896125296833490157620) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 936826793187901454) (lf 1663131) (lf 1663131)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 7379508360984463310872) (lf 1400995) (lf 1400995)) (node (lf 8389107765) (lf 123157516910646) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 134150351650836) (lf 6510338079) (lf 6510338079))) (node (node (lf 756688309476966532) (lf 864774695835664408) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104447402149) (lf 8265006121918684200988) (lf 128104447402149) (lf 128104447402149)) (node (lf 118210990497927) (lf 972862741193359374) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 135253218738246) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 918828892922937388) (lf 14161207443) (lf 14161207443)) (node (lf 4362444841) (lf 6715389554328785485864) (lf 4362444841) (lf 4362444841)) (node (lf 130306960629901) (lf 7969633025762309292040) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980549861) (lf 936849882932084792) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 1008916274136809539) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 7896125292435443646508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 1153035862943596552) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178761) (lf 1153049062452035672) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 117657945423896) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 9298122893429356281928) (lf 4362592303) (lf 4362592303)) (node (lf 123709823844560) (lf 135249997512726) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1946263563) (lf 774708756574732316) (lf 1946263563) (lf 1946263563)) (node (lf 11745468587) (lf 6346436652957855711262) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 14496784472) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541313192) (lf 130857453863016) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10537312403) (lf 900827139535339566) (lf 10537312403) (lf 10537312403)) (node (lf 64325255864341) (lf 8264952085320225423400) (lf 64325255864341) (lf 64325255864341)) (node (lf 130855844004038) (lf 8781325793804024987656) (lf 130855844004038) (lf 130855844004038)) (node (lf 7986913337) (lf 1153051259327840312) (lf 7986913337) (lf 7986913337))) (node (node (lf 84122774184073) (lf 1135024762163740739) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638497305) (lf 8264961095818015064110) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288969) (lf 118756651761676) (lf 6510288969) (lf 6510288969)) (lf 3375389))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 127005338443943) (lf 7379454319987958022172) (lf 127005338443943) (lf 127005338443943)) (node (lf 1441187619047702584) (lf 738675560167014408) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 127554355527716) (lf 1892515) (lf 1892515))) (node (node (lf 918820095354028164) (lf 1135014318951071772) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130304812884133) (lf 7527055295275178770462) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 936839992360697894) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590605) (lf 1153012775078117412) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47830836387863) (lf 1008905279020490804) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 9298077839840896450600) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839151123) (lf 7969732104954111623176) (lf 5839151123) (lf 5839151123)) (node (lf 14020088513050675216444) (lf 1044953867785797700) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 221195) (lf 6198817661073102192664) (lf 221195) (lf 221195)) (node (lf 106115288604825) (lf 7379517383576880857140) (lf 106115288604825) (lf 106115288604825)) (node (lf 778333) (lf 9530015758) (lf 778333) (lf 778333)) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 7046766631) (lf 8264925057125391384604) (lf 7046766631) (lf 7046766631)) (node (lf 1728707) (lf 738675560435449868) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 118759604551736) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739465) (lf 1135014319085289502) (lf 1006739465) (lf 1006739465)) (node (lf 131403384971431) (lf 7896071241543333707806) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 1062958374113345606) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 8560118003799113007142) (lf 1958119) (lf 1958119))) (node (node (lf 100615582834823) (lf 1135014320695902262) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957911) (lf 9297969755648862617644) (lf 101717107957911) (lf 101717107957911)) (node (lf 134155184259220) (lf 1098953083654275080) (lf 134155184259220) (lf 134155184259220)) (node (lf 17249050849) (lf 9002983994349209714758) (lf 17249050849) (lf 17249050849))) (node (node (lf 10551816850382935736334) (lf 92369177608216) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548459) (lf 117659824472116) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 1153030365788028942) (lf 8389402717) (lf 8389402717)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 1138823) (lf 1138823)) (node (lf 29140078338053) (lf 8264961083723387158552) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559221) (lf 7896125303430559924288) (lf 12953559221) (lf 12953559221)) (node (lf 53332555800657) (lf 936830091722784788) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 900812294652502150) (lf 918841536568459288) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 101716168319113) (lf 109961632350236) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466154191170060422) (lf 10403086356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 129756331606096) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465171) (lf 1008900885470511148) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 8264916056523206393896) (lf 1466419) (lf 1466419)) (node (lf 1062970472097464460) (lf 1152999579059339272) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135041812513980596) (lf 7969885253729721565240) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31337759301641) (lf 963882476215304259) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813353) (lf 8265105209906579554348) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108004270019068102) (lf 9002983960264349253640) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3522827) (lf 9076897081329353392216) (lf 3522827) (lf 3522827)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 138548666662936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 9298122895628379537484) (lf 4228243487) (lf 4228243487)) (node (lf 827459) (lf 7305739397988488773654) (lf 827459) (lf 827459))) (node (node (lf 5167620109) (lf 878300893853155356) (lf 5167620109) (lf 5167620109)) (node (lf 15772016811) (lf 7527028273677414498334) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 16375832692) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 130857722298476) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537345173) (lf 1008901980485607470) (lf 10537345173) (lf 10537345173)) (node (lf 93091568025198314593337364) (lf 7527091329569755938856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130855441318030) (lf 9127362568) (lf 130855441318030) (lf 130855441318030)) (node (lf 7852597337) (lf 972886377069330500) (lf 7852597337) (lf 7852597337))) (node (node (lf 119309428007063) (lf 15033983072) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362543145) (lf 8265006131814288850990) (lf 4362543145) (lf 4362543145)) (node (lf 12691792317210438467608) (lf 17181016076) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3490077))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 6420241642551826022428) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1153027620231151800) (lf 891797947497889800) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 17181212708) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 878297595452440606) (lf 1171471) (lf 1171471)) (node (lf 1062952877763674276) (lf 9297942726354516951070) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906121) (lf 101165472186424) (lf 128107668906121) (lf 128107668906121)) (node (lf 1135037413930598604) (lf 140748494766116) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 47830836371475) (lf 1135006073083625524) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857884217955877012) (lf 9298167911833444024360) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 747672309497905160) (lf 16309215443) (lf 16309215443)) (node (lf 141304224653501) (lf 140753326932036) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269899) (lf 6715326495137909162008) (lf 1269899) (lf 1269899)) (node (lf 864792845495894168) (lf 7379562419573154644020) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778315) (lf 134149948997646) (lf 778315) (lf 778315)) (lf 3326247))) (node (node (node (lf 1677795333) (lf 3539325) (lf 1677795333) (lf 1677795333)) (node (lf 3825541157) (lf 7527082315773431414812) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 891797947766325260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 17181376568) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435940873) (lf 900812289282998307) (lf 5435940873) (lf 5435940873)) (node (lf 131403384938639) (lf 7527172388865490616350) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 1071971070926241872) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 972868784883269670) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532435) (lf 918841539252813888) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669479) (lf 7896026213243641315372) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 8560181037701221892104) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304157438144) (lf 1153051260267364422) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 86441664369572064459407374) (lf 7527046284777389129752) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 7379562420672666271798) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 9076770939857856561166) (lf 8389369885) (lf 8389369885)) (lf 3506497)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 105563317338136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058221) (lf 8265105220901695832128) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 1153055654958497812) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 80396297311661228071944203) (lf 1008913529116033048) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 828755251310133384) (lf 112160655638556) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259987013) (lf 11007123492) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 17181573200) (lf 1908841) (lf 1908841))) (node (node (lf 10182836931263069331474) (lf 11543273516) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 16308936883) (lf 7527055300772736909352) (lf 16308936883) (lf 16308936883)) (node (lf 14027415695) (lf 7305577260705321746440) (lf 14027415695) (lf 14027415695)) (node (lf 16577880279) (lf 8560262128882793775160) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945329673) (lf 1008918479804039244) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558553) (lf 138550008840236) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108003719927611542) (lf 1153051256106614792) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277077) (lf 1153055660998295662) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 7084261378811794538524) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581247) (lf 123159664394326) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 7674737329858134196246) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 918820090991370268) (lf 95118293049483) (lf 95118293049483)) (node (lf 3020201997) (lf 7084324430306089467934) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874249) (lf 90170355908644) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 135255903092846) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626117) (lf 13087653934) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025331) (lf 8265006128515753967656) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223437) (lf 127552476479496) (lf 6510223437) (lf 6510223437)) (node (lf 1693418338862825528) (lf 140750776483908) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119309428007049) (lf 16913031292) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974313) (lf 9298059828740921819182) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509769) (lf 7674737324360576057356) (lf 123709622509769) (lf 123709622509769)) (lf 3440927))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 7379472334386467536924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441906360) (lf 1062934733338279944) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047258181) (lf 118758396592166) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 900827138461597726) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062952877763625100) (lf 8264952079822667284510) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044953874296258696) (lf 118757658394692) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1135037413527748780) (lf 8707836070477622345764) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 84022336846697872777953286) (lf 864791188510081078) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424767508519) (lf 95669054717996) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443400341) (lf 9002758780282980319240) (lf 16443400341) (lf 16443400341)) (node (lf 1153060608667254972) (lf 8560226107782356140102) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10478164998020038606868) (lf 86871619387416) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499739) (lf 105565196386356) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 7969741115451901263886) (lf 1810635) (lf 1810635)) (lf 3506485))) (node (node (node (lf 79791760605869319544422404) (lf 711652308504789016) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 9297969746852769595420) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736550504451858498) (lf 1071941932861472780) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 15570108484) (lf 7047274535) (lf 7047274535))) (node (node (lf 663565) (lf 1134999476013858856) (lf 663565) (lf 663565)) (node (lf 1071961176664260750) (lf 7896125284738862252062) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939109294114947084) (lf 76974940848136) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577880243) (lf 1153030367398641702) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782210711) (lf 1008911876090257472) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418967) (lf 7527136367765052981292) (lf 135801968418967) (lf 135801968418967)) (node (lf 103366625961301253300994070) (lf 9076689871766028861448) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3293443) (lf 8560262142076933308496) (lf 3293443) (lf 3293443))) (node (node (lf 104464276209806) (lf 7084333434206809341976) (lf 104464276209806) (lf 104464276209806)) (node (lf 855787295240175770) (lf 9298023804341949300790) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101304989) (lf 1153056754067488782) (lf 15101304989) (lf 15101304989)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p31473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119402f8484a17b014402f8d7c9e3f0c6c1ff472d8e5e1cb478f50bb841a1a5c32d50b98f9e1e3a85bc2910d2e019412d50b580c24242859c8690f2142c63518245215f1f3c41e50ad855e0be2855c6f501da14c2854c65b0dfa17a2853c6130eed428e34586a890db158484a478587720e9c5fe42cb8ce61d5436b82cb2131087e101901f043d1d2e2fb874b10da1e14850c8310c391d2e2fb874aa13f101c227485f90e21d043c3c78710bd11de231847688ff119423f509d8f86285643388068ecb1d9473082631c9d1d9613d826f1c8d1be62f085e70a251ac6101821a85a7018c04842cb859619cc3aa86d70db2032416885070186143c16986b10ab7156c2f446b18eca1d8c0ea86f90c96195c32c80290d621aa450a909b80c2019c2984a15a136285484e909f00d214c284fc5e507f60e442cf90a0a13b01b484e4a15891a1372358c7650ec6426c50a8081053e0a8c1e683cf0d62172c3bb474b8e8e1d2a50ac70d142a0a8414f84d70d6128562f283fb142a0a8c031909f07221dcc1e9509b80d6426a84fc06300ce02142cf85cc942b159414986b1053a132c2e285bb0eee0f0c50a474d8e8e103c3a64a1583aa074c0c38cb9192e326c6508c4d19560d840c8857b14291be61fd87170aca0d3c84f86f907920efc3bb85b90b8a428c852c68b0d4d428e0ea81d3030e42860e98cad194e32c464d84b1185a2bec0ae8c00a13f171c1e587768df30fec3b287630df20ef43bb85b9213e0e4410686970cb6007437a825aa13f07540e9818500d2427237cc6ef0df1427665680f919051be60ea81d30d521be432d801b011e060c64b8c4d1936064445046f9803a11ac04784dd0df1426e03985308df3025c656810118990b2e33987550dae1b647d887630eca0b2c0ea83f10bc217942f3862f0a261ddc06484550df21c5c3258569028e0f3c354833e8df30fc422a85e50bc20d2c2b4433f997232bc3988cb085971d9433987550db21b5c84d85070a1e0b2c169862f0bd20ffc3bb86f908aa0cfc38b509b8ce61d5436b90998c02425284bc4630cbe12c423b509589c6144a849c32b0cc200e410e5091855e029c076508fa11e03fc0788dd0a11f36a407c8daca11b1c4c3ae420182da080206ac44b0ed5034e069800f01a93f262218fc8a117180428950898e4e1da2843c1cd086a05340f950858e1e1c2432d508388261b143a845d3906e20e43fb41fd83a607f2281c43f0ee61da4349841d0bfa1d7c35b845e89fb13f42e98502a1031dcc83fc43f0ed541f62c0907b903a1efa83cc6070ebd117e3ae875f0dee19cc32d445d8416010c33b8349052e08e204cc45f07d6117204bc099001a025a282c0a50a0a03423d4c8610f5141de224876ca0eb08341ba829304b941ce330821aa0e315442cd506f814e0bb4076506d86460ffa835c31b071141a62a885e8a0cf18042f4479d90d21e72425c8671095419628d85910bd1418e64a85e8a0471f1441f4803905a200a3e2c8690f8927961ca89e48f9b042c1ff47838f061f32055c1d701551eee81187baa0c31a5434e82faa0bf17ec27185450a2541761118028a0b7148c29082fe8f171f0430f878b1075412e82587baa0b319d436d505784be1a5c34d876ca0ab1a6c12e5053841a097a828c10d0305413e08481828f6f17fc3db504d884a079a825c879105d41260a0812f0051411e095813b005141163288716a0870abc17f41e78c0a079a820c6010ad140fe292852d1d0d40f6812861e83ff074c07581fea0771bd43b55039841a1a7412f50378836116a81ac5510add40ce20e845aa06330e43b98c1aa0430744810502f98721dbc61e4801824220043cfc84f0f3d211e42b8846a05b311436a8b9aa05721a43ff50298d3a097240cc8791031409e3d88830a04b3efc418502390f221aa40fc839103d20763c3881ca02b074480a5021883607a280fc803105a1f2a80ec6070a2d406e20c8ff290471ffc43488229f6318247d850198fba21843d950158c16405280bc7ff10d220fa80ac42903d1404e383840f0e9d404635b86d8a01f1f744308870a01b0abc17d500b8d1a1a9a804c2af0da6089416b46b18cde1c5c32586a68d5f1abc31f86b0a00f0b541ff8213062e0cd2802c78910e9400e05686c31fe540067df8fea9fff106422a4feb881a3faa7fec3cf08a93fee1e58fb49ff30fe41814ff7818e07a27fac20f04220ffa7f9c2af05b53fc61898b8a9fdf109c36a87609f9b1d1c7e64fed8e5a1cac7504feb8e8e17dc383874e9fd310b47e74fe79fa6113a7f2c7f10f6321bc3d84fe38442107c16a4fe1821e07f23edc86f0fb53f7e236846f0bd13f76064822d05b93f6e19d8fd69fb30c6c7ebc2af083e0ffa7eac1cb0bee077a7e9cfbf0fe13f4621081351f551e363c688190b013f3e18c83669f9b17dc3a74fcb827a07227e4c1d302d607f27e3c7c30f9f219c3e747f98f161fe20e3c08102de071a7e2c10900513f0e0e981fe9f8315442b54fbf90de21b27dec7ef1f7721e43dd4fb9815a0b6a7dbc3c91f6b105c22a4fb3883e0b5a7d8c1d101961ede21281e88f131e243db4faf8852182c0f3c1d1026e079a7d6c6510c92074c0fe816d02d61ca27d5c1d103cd3ea60e585f1080e077a7d3c1cd0c1e10c40f94623811a0722310c6230b9e18827d2c6c107fa17a27d1c4e90a5d) (ReplayFast.packedGroup 6 0x9ac76550578d2e096a809c03b08f13fde2fc86329fd3112c7e1400b8f3e002a0c2c1850312110c7e148798d3a125a437c68f092d219e0ca914890c301a488148598cfe42c2165c6b7059521561069056909f0144893483980be4542396c72b0e5920de1019072905b1d1c84145038a0642020efc1cb03bd07be0e681ee83eb07340fa482b8c123fda3a9c7470ea508661018218843b080c10e41e1839607820edc1cb03b507760e581dc88e7118c239447588c611d223dc46308f520a61ca8fe883ef07340fb41f3839a07ca0f8c1cd03e10926102824884830814120448588ca1212122c2050489090e1028242904f1d1c809474f8e8e1d3a243c465090d1d463a387508ff712d485b409f8ff6027a3e0c7fb0f811ee63fd87b88f5b1fec3d6479790721e5a3f6c839106d1eae41c87aa8f031fb43c047958fda1e523bfc82d0efd2036416880c902b215440a481190aa20423ccc8550f311f7643087dc8efb21bc3be43e990de0fa2409c86f10251fa643c87e88fc321e43f04825909e21623bcc8670ef1176e41585da8fd320942ed47979052176a3bec8270bb50fa63f483e8813f1e5c04f400b8efa002a3bcc77900151dfe3bf800a8f031e0400550eb83a243aa89ec059227946162ff862ea25316e486a50f9837e43e2849c05f22510e3e235838e8437199410d4f9780be3e5a100c1d3040109fe13f9092a30710ec7ff506f80d641ba3dbc1d10f6d04460ea81108577083c15d425b841a096a12cc20d04b1078e0e881e283cb07440f241eb83a207aa11dc20b047508e61058238846b082c11a4237841608da12bc20d04ad125e2358496864f08441934233841608ca0fdc1d303f507e60e981f89f9b10547e6505580de41528adc69922b541d60379074a1131114844503980e640e27f7c6071fdd46061fc83f5071145fe2a8859690db058c01442df8ce621b216cc2d907de0b7a8bec4b522cd42de01d9166a16309bc8584fd98bbe14c217ac4411fb109761488065041a42dc34b82ef05ea09728bdc065052244ca3ebc7ed0fad097612e836d86da0ffa858c20505ca42c2857d0af0d4545e635b8fa2a2ef1a4c35b865aa0ab08341c29054a2eb178c2cf5173841a0ddc34d8258a2e3138c2975133841a44ca8b7c20505d6091223cc46308f1091e102824684bf01bc106838504bd45b633e8482a2d700b40cf807ea2d3038c0145115840a44528b3c4630cbe11e28b2c0a50bd1458e32f867b0d4544ce34d9132a2c31ae42f4515f8dea41da8aed0b300fd455e0dc9156a20301c4880455d8aba17a28adc46b00e2165424b48698d6a1b8a422c8691089215e27185e8909b215c42651478586198c27b9146a2ab1a2402f820505ca45528acc1bb22af010404a51558d6a0914429c6e30fae1fb442947e790f21f9c1f445198c021462893c20504da449a8a9c66d226d12062328480a2a30d74894514f837645360208090a243017c8909128a05308348144571835e02522b6c56d0bba15c288bc05f222d448689087d6a297106416a51398cde1a3435447ff8ffe21a402f9138a2231a2402f9110a29300ec083847902c21ff43d0c8670f41447e2f18596868b0d1419e83fea22f447c88b8807840a201a8a3c6b50d8d451637f83fea2031a3c23584cb2201450e326864f0051445e88b880ca283163c2f4513f8d021b8a89ec68109050e0e029848286fb0df41c183fea277083412e513990123e5a403c687100d44de35b86daa26b0b94371513386ee0972896c463225944c63d887bca16742cc3ff512f8062444a896c03108f144ae102868706c2091a894c2050d12091a83ac69120e9449e1718244a24b0d6c891c5730e5144863f6880f1f2d447e23286850aea121288ec44b03f9446e2a8859ea23340ac4045111a2221f5a88bc82d0fa944561728244a227118c3338478a2231fb44078482a21f16f483850fb86c243ea886c07f0f2720b43c9510b836a018c04a438f8d32019c24b438d871a0fcc1c75109807e4372883c66f0d59424e1019092a1f7081487d486d8eaa21b436b5105887e3fea881c18900220242880c58b092d43fe008800d030543f60068184a1f719fc02d8246a1f30a7426b809686b3089c0a2835586b20fb41aa50f78912165a814c073205143d609b86050ad543ce2a486dca077112481d50f1888a1da20c5c18b1c06067c737418b833a068c7044187831600640c34e4fa1e243cc727827d1ce143ce14082891c9143c669f8d3504fe34c2762cec51cae0cc47094397875e0e5c1d48a12a1df138c29846df8212051a36ec5f90b8a18ba320c6df0c821b72876c5350a5e02a407650eb8c0a0792874c0a101991bde37b8716a1cf038401450e588820e1a871c65900512a76084818483d307440f4477b81722a72162c77b1079086e1018035058a086a0f4c60503d143860a18352a1bf028407650dd814203427f0c1d31fc217a286dc12f21a1097e34d825ea1b310ec82150d78bbe14ba86ac5f90c5d434e1f783f508b51fae1f487fb0fd51f9643087e4a1a318147d550cf85ae0b7c15880ce83ff111c0ff50cd83a207a2865c0a1019d43260eb81d1019d431e10782b1005143167db83cf028d201e1af82468ef71dec4038482a187154c38150c18036196a7cbc689090711942414f339e661ce439b8f269e673ccc39e8f96a17f)) (q (ReplayFast.packedGroup 6 0x181405485e8a64717c493c5321a02a0114977531f82ee05f4014531d8aa216ec2b4531b856a0bfa98cc70b0e22196a98bc44302fe07f298ac44302d607e2989c16d03f94c462f89300a61f17c498090270c394c362f89301204e187a985c0c703d54c262f1859aa60f07d4982d04b0c394c0e2de92f4a2eb45d429b5301882202d40f052ff9e8636142508f5ea5fb10a43ae52c58c164b12977c60b25dd04d63058134a5f7124c29b43018dea0bf618083f505f94be609b90eaa4ff01b424b482d8bda49fc41652f784960e3296cc72725b12f3e1d683a1179d4bd609b8568a5e711243b54fd18bfe3f4209ac13525dd4bc62fe876f0c654bbe2148faa84b31a6c12c52ed815a078a975c5ef104d4ba621f8454a5cf010404952e58a8a18ba971c5c70c614b8620e875ea5bf106c0f352dd80d6095a96dd15b10f20e2296cc17307154b5e21f877108b14b5627580aaa5a719d411b528582264a12968c43b1ff54b3e37f923ea59b217c7e652cb8ee618ca92ec5f924b94b2620d90d08a0b14142ae52c786320e6c19a52c588521d7a961c5f310594b062718510a57f093401452bd892a14d295dc25321c9475e21c91d6a5730f0c22a52b786320e6c94b52b584420c741a7529d8bfa109c3b784450ebe1da43b586cb25394ace34886a6a563088414f52af86360d4a955c5ff25554ab63b78630a5571edc7d58045017e049c01452a9847a0d9294bc40f252d07de21a861102ba1c6c0fb8367254f1f943df52a584b240e43778534a5471a5c12c52a18bfe3eaa94fc06b05fd4a76349845e90cb1fe4432529b9f7e1d3a94cc67504714a5e19b87dd10e21d3a94ac4190ee2116a949c4150bee1b0c3a8529184424a34947c75505ad4a361108350a517106493652898aa21662943c4910cb54a163828352a50708fc1b2528180d600a293fc8750fda186293ec5a50c4149ee056821305a949e608c81dea4ef3efc413527586ae0fe416b5273887e1dcc22d527182863eaa937c6c5155949b621d845aa4d717fc8cf526982a60d9a92dd25b09f5499e2e392658bf218c2931c3cf013149863b9925f887e40da92ec5b90c61496e40a87b4a4b3209c5b652578cee08d292ac8710f0e1d1227fc873102a13fa929c7b10f4d494615986d6a49f10e41de8fb4a49b092c17c524b8ce208d2719c5ff219934ae7198d2b00be01746944d2b9c66356402d8d2a9c67013c02880531c6549263358034a48f010c11b524584ee00d2921d195099e05cc04a5195899e46527e2c0691f8949063448244a47f042c193505380d6414a91ec6710d55457601881a322ba444a8edc06b23b548de0169236a477011c11b434780920d1a8f0c66b23c148e624c86a6a46f12dc23c46fb8df60c9a91ac06f06ea44ea1a6c0490cee0d3411c52338cc200d2918c4391ff548be35f82baa45b00c403f522b8cc219ec90080348b0f161c2f451f3a3e60872914c51f0bd1489e33584770d6213bc15e90dca3db0a3c8f652238a5217a288ac68322290d1e14c8671068e08e2373c32d24451b9633786a68c731b9431c86e6a44b19ac23b52238cd20872910c32b1655139627286c0a43f0c6c1c5521d8d0609128c5d18b00fd486e26886aea4331a3c26586aca317462c3c843438d3a096a119c3430465485e25286a2a42b06d4169501788ee405c3514035806a0afc358521380760cac10e510b89ae010c14d910aa423016c1ae8246a41f19dc11c520d863611041c5520b8c7e08da904c671099e1a3c3564167827a3f02088c1670221481e03181b30129481614d804300ca47b2901c671046d48063e2883f0d4547fe01e866b08f20cac8fec8050f0608728fdc03d0cd6462a8fcc05f0d1244528fbd1ab0d450b3613d84b523dd08ce1668232a3eb155408851f38f921e7c09051f180860b628f7c66b0d62407c23c51ed8d2219c48f5d13b04b608e417a8236a3d3106422a83f505b5479e8c58808a3cb010c119518d80ce133c0495151a31a45428f1c03d0cc21a8c41f902b0f8a11dc35884ef057a44228f0c03d08f146b633f91aca3bf1ddc228876ca3bb1a2402f82e520e511d601d8474a0a70bdc34b9052a3b70bdc82b5191805205d40765127a322449a8ecc443071515762b1855ca3af0f1422a51d58c3a1df441851d386360d3a8e8c6b30dc5473e34d825aa1870c8c86151cd856e196a8e5c5e30a65472620b8350a38f19bc354513d8bce14c288cd1192279471632486d6a38716cc2d28a2ea38310f47e151bf8d1646ea8dec609233d425e2789096a37719b435451b9888a0ffa8dbc2f507ad46d63d88fa886970d2c2b351b38fd21eba8d8c5f90ad146be3b18534a35b197c351883d0f9e461a8d5c83d234f28547cb4dcba34e372a8d4c1310221469e07c8e4aa24f00dc89351a585c609128d1c3eb0721468618d8350a33f106c7d5519d8076444a769c35d22411e8e05280ce8f3b1e743d14ecb852a01940494ec99d963b4c1378ec8a337446424251998ad2465e2f18512a32b019c43744e789ce02aa8c9ccc10bd1464680b9150a31f454432f803b231b20fc8c5d02b08f1288e2d285b3144546262758532a30f015c171867f0489454632f86a2a2931a5424b512789e6425a881c059216141ce8398f96a16f178c29850b19f2e1a241719072a10717ec3195073901e1f5c1224ecb850a) (ReplayFast.packedGroup 6 0x31d4143867b22c633f441e8c77142a0e0a423c84719cd438e63c8c4ca17713cc61450b185ee32f263cc10101f631e282dc65f22a133f62918ce781ea03ec6344ce58bce14ba66bc05f10b1334e13d9232993b1adc85d434b8ad207540e885e10bca0d2c0a34c7d845a0b5263dc1d503ae195c8714c738eaa159a0d1c05304fa068a62fc2710347068c03f4b8f83aa075c8a14b5b8a861aaa531c5a10ad127de33684d10d4d22c633686a68437086c6594235808215a210dc3f107fa0b6c458821b10a208d465385e10bce145c1618c7c926332ac24f8cb0846b00ac2f383f10bc20fec62380430082145c63a8c5f18de24c463d868b046a298c6778b0d09ae441c043829d13ee31cc1a783b316cd2c362f085e50ad1298e34584d50dc924c6331827b106e1f2c3e28803107e425c63c852118ee127c33e86a290a303ec63648478202149463c47c7894e3372363cceb096e336a11ac5e10bca15ba10dc8b1002600541f883fd05b6179c1fb85e10bca3e9410d82fb0f8e09843638279050e0a0c42383fb0bca31bc63d8c730ce21a448998234908f03ec36348439092200c23b42358cb608d438146c78d8e311c10d8cb50d6a0b8462a91471086212c89f8cd28d8f22c40218c5f0bc2179c28b83f107fa0b6c1fb821b05f61f1c65a81d10bca1b1c5ad8c7504f609dc6708cd722f641d487c8ce7193a337c2cd857914c602dc5c746c787fa0fdc10d88b10086317c2f085e700821ad43e382fb05c200ac2f286c718de451c421884b01fe1b8c725868120b6464a363c2610bc2179413d82770d8e13dc6778c7b18e61354348910721f215aa363c6630d6a24c436347c7843622c40158851161a2d6c16086650d621f0c3e3884b108e33945ad866505820b841fe83f70d6a1b8c363868119de416c66d4cd387fa0fdc6238c5701fe416c62c4b0d87fa0b841fb82ff161a334c35a8cd5188e03fc8a38c591086416c425913f18ad33560218c9e99a731840218cc6961b198c01582c10d621f0c3e387cb1096211c4018cd3161a31fa669c6630d6a1b8c8a386c70d024cd46774b5b98aa010c65f485187fa0fdc10d82ff05c2040407d8c7918fe2d6c82d86b518ee1a0402986e3090620344284b5b98ea12845ad4c6b8a4633da5adcc7518ee12cc2918c7890a7183c983421b98da17842f3851707e20ff416d8853196a317c0eb81d318d62d6c10d87c7108e451c07880ed19112d6e0eb81d3197e13dc5ad82e701da3212635cc6b18fa32fa635c26104f6098c5c984f719c2240c6654b0d89ee11ea429c8531969240e348825a90a717842f385171162010c1f883fd05b61ad44818b0d188e214c638825b0cf21a4463d828718d5214e1368852961b0b0c5868c7d89ee2e4a586c2c318aa2c34665825b0d2233841438b18961b0b941368b0c9207010c015890318fa03ec62a4c7d89ee198c8a3893190922486401847a9207098435a8043188e214c638828f18f619ec635485385ca1a0c0288853048922c61f883fd05b607541fb81d711623354105821319f600a449089310586240c63f8c7105f60b9449f49318bc2179c28b83fd03a20fdc63e8cfd26760bec66982e5126202f4459492187e20ff416d892099ab0fc41fe82db18be2482662c46b0a6d24860ea81d71241317e62f933718f9317e15f82c31989243e48782e705c63352487c5e70bc2179464382e520c524060eb81d301d922c61f883fd05b6179c0ea83f70bc2075c4588c5f26720be4901933d041633ec014851708d624046388c6918ea31dc02b90b1093e128463d829b188d2406161890f12014cf61fb83f107fa0b6c458933905f2317c2f385e1267a0b0c4808517121f243c27b8ccb05c6322299ecc7118d231bc17182c11201480e45881d503ae480c161892192424cf267dc1d503ae33ea901c26124054ce662f83f107fa0b6c2f385e10a4a145499c520398e2098c1378c6f240631ea99cc52526720b0c99f53398a4a4ce463782c1267f33bc487533d923a00a299cc52503aa075c105802919de268a67dc237041619140144cf58862113a487c1d503ae243c488802899df33bc27a84f118e933be63c84f719b9338e671826304f23142671ccbd04da313a649cc9304f609bc65e4c939986098c6684c5f87e20ff416d88b103aa075c62f802919c60fc41fe82db19a6082c662826318fa0afc2f385e12492145c3e1890f0f9e13cc67a8c930a4233ba649c68900be324a62fc3f107fa0b6c4588cd318fa179c2f0846b0a2e338c67780370d12017c62f8cc5057e19ac13189110d6213cc3e18cf50f9e324e8d285251925317e3228237267233ec14d8c5ea6730984669846b19de017c3448ce3093e4ce44068482a673017c34481d703a61f548c3824519260b8407648b18bce07542f081d7041a00a43228517267231f44588cc5046e4cee1468c5f81f6317a458c1d1057e244405b88b0a6734ce44815201a40220da99cc2c11241240e322846b12060b0c490490398ea31dc6378663046e0984146828f188e31ec01884b90cfa4542480c1d503ae240c4808028a66f0b046374c6b98ea010c0248c4718d612e48c753358a4631da999c14f03e142363018423211908d61a48234a66302f40f0532f84960f1c152532d8ce6159a995c5ef1fce1d42994c7e50fe51af635e85e8a64f083c10682f8a64b))) (q (q (ReplayFast.packedGroup 6 0x34c02382d698ef128424147ff8ffe4892638c03f012525c60ea81d7041a01cc014485183aa075c42840fd81fa31b2498c5f7082a1d42490cfbd089d0d0e0398342921b32c41378ca091e709b41438cd08df30a0c664400b801604821c1c21b18da03c407d8c8300c2313210dc383124223cc10d849909aa132437c828d18da329c6588cab194203c432f8cd71906149465a46f987062484479821b09aa12641308c6d18e203c42928c828437086c1c188f307e20ff448682d504462e3c112820b18f61be4366865b08d60a6c8a88992921b086c1c188f303aa0fdc0eb8931041619d4021829b047600a42358fb722a225c4189890c9263329c1c1892111e6098437c8c6d18ee0ff41fb80f1126131de2778c9f194e31be01e866b21764922498cc831202149429182fb052a24c237cc92104360fc41fe83830df2010c16a8c6f226e23cc13083f718da31dc17f82fb0a460a548a88c7098ef24048c74c71996231b464f922b196931be10d867307e20ff41c186f900860b5449085e10c82152c3b7875c962731bc589849f096a33aa637ccdb19c212a466f4b1399f233b237cc1d503ae1be4497c6450c8e00a237cc21b070623cc1fe81d507e2075c58980290ca624bc14d86f8925f075c0ea8b130052194c10d86db18da075c0ea8b13005211ac1c1892111e6179c1fe83f107ee0b541468c6f125e438c2928c7698df31bc29280f1192131be23585e718d30ff41fb90e2925f11ac1fe83f718de0bec480890f18d224ba637c46b0a4a264c634c49f01e2322a589c21b07fa0fc410586550df123ce88b892107fa0fc41fb8b130416083416a8c9311e231bc15f88f31202149417d48f3841a31c41fb932718d20b8c4794c6f83a222b410580b518dd2c4e8bd83f107fa0e0c8a9804305aa00ac8a19117124233546368ca7057e334c3e5880322fa32bc2698b131262148c8c7c0f1190545ee1c191530086450c13d8c9ea2a7450c1c181d503ae00a447e828504f609bc0478645171e327c6508ca304720f0489d51519262329a67cc49d19f1450e658911792420e0c10d85e707fa0fdc33684d50d561a2c348868f21c70bec4808536a177407c23b4cfb894a12c466d4c7988d614ba631c04319f5317633d918e989f327c13b8ca2988f126c6704921995a03fc63648518416010c014484787fa0fdc0eb81d301da14b417d46f985aa1b6a34ec47d19c90e0e423838318f231621c1c84718f20e0c62384f318a90e0e10d8383108e1a74428866d0bce17844908c4718ae1be4627851318aa00dc24d8ce50d6e1b5c2988c670eaa318c33384770ffa28547cb8c51051e476a37cc69d108e179c29783f107fa084c16a821b0706211c37c885098b719b48524c538cda2c5634886a88df31be48a9485198f2317234ec38319622144423821b07fa0fc4336869d0d6e46fc14782d50df21b6a34ec8510d3a0a4c8998b148d3b086c33688510d3a48e44238c792176132c2f388470bc2144c10d866d10a21a741fe83f118a6316c633873b0d52318c147875505aa190285dc5e7108e17842898921188e316485d8c5499fb1c9c1c54b1587ee1db2428c84719fa1a3c23585e703aa17842f281d7162a438c10580290a26012442884cb0ad1438e10d8cfd162a1adc423866d0bce0ff41f885e105aa144c36d4b159242314442383fd07ee0bec63082e518b2311c2f385e10a2631542798bc29243211c63c4851843619b41fe81d507e2075c35b86db0d560b54111820b0051211e1c18cb1108e086c1fe83f107ee19b449082d510a2311c87186a9051e2c52871cb8f0446012490d8b0ca08b2e3c3534c658d223192673cca7094232aa63ad0450db12486428892098cb0a4c3544c4b8bce14da5adc66d0db619243534921908e311c1fe83f712422c5617d890118e92486423821b0cda311c58a86410db219240eb81d50caa194c01489210a861aac0eb81d5043619b436c86550ca600a4328828f0096051438b492198aa312c277892105262d6a490c921051e3192490cc5318c6199c01b8c4f248a24843e54c4b98aa318c3338c6107fa0fdc2f085e518a20bec4808c4900ae438c6288c4f19c600d47e39114962b3154630866d07fa0fdc58a8c4b05f619b46258c5105ca319c3aa820b0bc2179467390e3809215ba673c1d503ae24fc0144c6587e20fec9258cfb00920d4a625c69121c52c56630866d189e450c88b915119ce313c8a182bf162a45ec6334b158bca0a4c899923524363194625859b18b615e458a517b98a61d5463189f70e76316a8a8cc4f057e31841fe81d107ee314417d82e5016e295a8a1cc4f0cf21a443478c5119c6315c172805f249244fe7e38244a22f445c6739248a22f19ac01b87cb100648e423b48478436211c88b8cfc8d8f1b1c25584a119bd445e33691370d16150c3534cfd870632c2673c2610d51211e423852519cd211e1c1821b07e20ff416a8675108e3174290868b0cea33f462890e3851e1aa267ecc570d1619d43548cfd18b6098414c8c53222e31943b18c6699fb1a2c4fb48478932148442390a518b9211e24c88470942429467648478932429467043838706211c63fcc7f18b212c462a4c7f897212fc66e4c7781e23222423c383108e311c62a849f18ae148c63ac0f11891211e25c80fb18e90e0e62690e301f60e0c4238c7e8707) (ReplayFast.packedGroup 6 0x23ce8578244908f150c87744838cbe12d442c404d809a120c626469d879e0a7a2f3cca7195e1274655448399d60a0465981d503a2075c24184990d3a086c66a90c9019a317427782bd108e0834014846b0bce23ca423cceb03ae074434e821b019a0af465990c909de317424184990502074c48790df108e0b8462b878f18a9243e34e821b19d632cc62e8483093243240eb81d1019a0af42778cd5050223ce586878f13ed1a76241849919d632cc033806500c20e0c34e8c5d121e372a241c38319d6120c6598cd518ba23cc5c7806700ca01846e5890f16261a2c625490f83ae074406682bd219213bc140878f18b523ce6598ceb03ae074406690c90da631744798cd50906243c4978c7b01260244629846b12e20a841e68717196e32c439b8cae98a7432465981d703a2033415e84ef18ba120c1408b1318b2330c670878f8cd61e3a497cceb1966335466f490f99d6432465981d703a2033436986a690a319ac01e8c528907120c235890f19d6019c2668971125e2e3c42886a718d131ae0a68c9a98d3024404981bf0541120e0268c4d090633ac6348c6b18fe086c1408cb318ba316263fccfb19d2127c66e4c6b99f231a6675869d1965120e2418cb08bcf179c635852e98bb07440eb82d10199316e66d8ccb2206322262cc1d103ae033c27780cd057a179c2f085e503a6316432f878f2326392c33e9217107a27dc86f91a7216214ba62cc5e703a6336c65f867d0cc21a8c41e8b0d234e437c66582f70a5d315666d8c551995315e2f385e10bca464c65e8c5580be32523c7c03d0f1d314e889833123f9120e026848309ae3132241ccb30cda4acc6598c5b070632cc241800d19aa3392586ccdd01f232224fbce4b01f23212487c04d18991ffe01e866b0d61120e140804d1966086c3ff803f18d2120a3ffccb30cda4112241cc5718b2318462a8c5109364772026c483009a339a34eccd50705132e0368846809b120c24c8cb318ba0132241ccb3009a19b426584830d1e31fa265c4cb0907120c65544cb899611ac4b8869d108e2c3234ec04d19661a3c336848d0d4d120e24184cb19660e0c66a869d070611f4659804d0cda1adc48786d70db213bc28682d113ee43bc6358101199e1ffc6294c6b83ae074c17b806b01d92c360808c6a93ef0404725490f89960e0c65988f383a2075c06786d5019922c600e90c08f8f150c36b478f88ee407c35846c79902067488687ca89970744006821b099622c4659804d0f1e1b1c2f3852f0a1a034c15e804700560a0464f91ef194d1b1e34886c713ee1f1a458ccb3009a1e3c348800d1162086a3c7c78f001a086c659804d1932003458680f5190d1e3e265800d009a0a04659823d00a2322c3638c8d161a243c479878f0f9e4454122868919e123ce006821b008a00ac03f80f511e6067c6474c8d801a326410d4c8b847a132c006821b196601341408c8d1916326634588b0992b1a248394c8b847a003458680f51916477464a4c69801a179c6344c8d801a179c3e38c6993ee1a2c63447c78f8e12842598ce88f8f1f1c66d4b0d87fa0fdc17d89009163004c00a866d07e2178435b865b161a1b5c06486d8899732cc02684cb116132063359212916317942f0800d043601142b444cb8d1e132c4584c7f898e1a9a62ec68f1161013603a804d196212b425c8c7f18ba336a162c20b008e00a2026ccb1009a04041628cdd18bb03d42918c88858b0404026838319660b14006806d19aa31aa162c101009a323462e865f0202013442380f5190e0b14028885898bb0404026846b070625c402280f518ba32642918c8098bb323414080f518ba0b12646c52d0a4231ae07a8c8c91e703d464042c58bce17842f28c6b20c501361c182c5009a120e0188ca6809b0a0465981d103ae013408080cf19aa033447982bd05a220142418e4a91e713bc4798c52809b32cc0068cc7198213bc026902b11e604046294cc7808e003414082bd009a1f1441b8c9e809b0134404916d195501360eb81d300a601440268ccd19160bdc0764cc183a2034a648d02b22cd120e3c18836858b0e0c1408cb303a2040464880530cfa0b1467b850d19aa034c0158047057a331c41b909d09050b1633e8281196607441628c532192034c0158047057a32fc3309200858b19f40298281058a458a648c281196607446788ce90a1a3354069802b008e336c15e8cc122c6408c41b4c538a1a3372586cb0d0ec6117a586c3f707f6179438187550ed123ce32f8476909f1a2442746f98e4e167a140ccb304c21be46768281189e086c479806b19da1be414380f519211be613085e721661a3c34586f9243614ba37cd0b30d22314c130866d189e086c0068239161a313437c8349068e17942f0856a8df309b437c50b384c246ea627c047189d314e5868ce304c2314a84dc3fd07ee45cc94f913299e701c42cb4ced961a3132140cc9f050232c2623cc4719e5318e0d7808e989f19d41688236961b33b46508065161a098410d8c63189d33b6586826b1945335628690c8961b33540df81b91619318e1688c62988f311c6764cd599aa33ae006803f043524be0ea81d7125d335666a8cdf19d533e6030913c99d709840474cdf8bce426a66ac2610bc2179404b84d306953346859916a999319a419891f2996b0a6490c4c9387fa0fc40e881d7019e)) (q (ReplayFast.packedGroup 6 0xe8c69a538780c2024c9c2c00f01d94e0e87f8063011d0a26144827d04e2391a144cd3304ca34c2139c28904e609c469f42899cc20a2469953818d1a1ca432186a8a6e71f843d75239856648e211fc23f26e54af60fe92bd1f854dfe3c48c4aa6fb018c0c45337882a4cda9bdc6f520194de601f82d4a6ef01a4848537580ca44ea9b9c3a51cb141f6304907ca6e3111c7eb536f818a0b529b6c17f07154dae0a68366a6d301ec2da81aca5b30efc20f822106364b628b6c60522d94cfe2f984f50ea145d60379174a16f42dc2cc517b99c249c48a9917b188a2aa41578fe30d86102499f5367885a0e7c22752179faa3f340899216a503112c9405365863a04241a7536388121d3a9b0c7270ed94d7e3018760a6bb14946ed42dd883e0b741a752bd82c6439a379c6f3005245a495e5213972e1844909535b856e48e29acc0d508963f0c9abc5251d3d4d5624484daa5230f0418d8c9a95732ae4590513fa27e4a429a9cfdf08bd4d468af92010d360bea948d29123154d3e22486f105f61a6c8bb53458c06108c9a25291a4e240ec157841f0eee454c8bd8ccb25221b2c368831f13654d3638c915ea6971c4c8c353498e263fba9a3c40716194d163898760a6871c648bb513f879a454a092c05b227d047e244853480070494001811ea68317742f18516a66b04f418e9334a46b084491a533f8bee02b43a8933da00a312a920c6f524814cde7df87b1083e17dc65b8c4b0ea20fe4056933690db0acc1ff416982d221b299dc06101254ce68738fc2a44b032c91253378d860b6a99ac16323e9439e07390e695732ae49818b50a66707240e28063012543d62de855121e94cc62fb8750a53f4a7c611532b886e07d28b4c0e922d14c9e0ea831d1fad4c962fb841525fa077a06fc0e501bd4c0e06d843722194a9696e92a4a5fb40147e64c03950a2c3460152f5845a432a96cc143069d04fe3028fde825b04b409f8028a5af05241b452b387f20bea956c4310772248462e50e188424382955c3b7077227b294fcc8b24e14a3609e8354a50b18047ef528190aa01ac7e15279888a1db2938c30d179149360a981a8a4272de45cb9213158947361fc83ef07fa4732925c3f907de0d4206fc0df005133162368cc4a49307f47f081888e070c7c381524586a20d4c0248236936726cc4db865aa48311240759042a47313a43605235863a00a2919c41f1fae3fd418f865aa15f18048578566a457104c2fb9079200a1d42912c60903d5485e3828356a2871c948a145118c021442900c2fb24020bfa909c15d03e51bf683b85e90d321bf42c78728a3fb3eac8fe90cca39b3fd48e683fea407011c874520180d644ea8fec04501a12ede59f830b176d47ce2249042a3df0c7c1ff51d98c8618fc39451bb85ba0d5a63cc46d18f145f620f917ca35b212c37051a5803e06228cdc315061a2c827edcfdb1845464e03081faa31f019412b4fdba31e462c361840907260c348a98bc9077e11246078fdb085a02b422787f10f623efc62587510be6464a7edc2af083e01347ed82d4a32730e40658aa8a31f45ec8c542bb814e0aea8c5c3131735461e2e4856ca2fb0b5c19d83fea2f7107c186915317920884831517788961db28b6c14303d5459e378865aa2a70c545aa51438e42196a65fc605197d44f62a98566a26f0acc27251338a861462897c42d1fcd449e3fc844ea22f044c382856ca227172497a510d8c2207d2872c5432115438e21280cb05b51bae37584e4a183110c1ff50bb82920712670c42119c142ce0ae90b18c2207ca857c5e30a2141f620f8143019607aa83cc5f726010b761fc82dca0e70c6c8ec42a784420a9a831c2af05ad333e6668cce86d7127c1b5504583a24c9280fc4092655317e0288c5e834712ac0d142cd807a0b3280ec67d242d3cce258912698ff12c48d6421d8cd20872623cc7f188d31de0298c769e4b111496c4dcb8aa24c0a67dc611266533e6206927899ef107c9464cf184f648aa676c03d23dd288e2d78a22839f015c8d2409f839e027a663c411198d312e20a8c4a8a2b17ec28a49f780ce27da675c03d244933a602f924099cf107496b4ce5896e44ba670c60524e1337e2fe92ac8467011c119482b84de461a399cf330e561ccc3988f2486830744415423b8cea08ea085c3410215336e30592fc90f301cc43c4cd5887e41fc8bb8768999f035462b8fc90d261ca2666c43d2625332e22486f1049e4032663c5f52661330e2f8840d0b66187481393229983433499080d0997f3eac86680a1209132f60a081ea996f10542fb87b11f7e077c9428fcc9937108c09e871306a5326612590e4992b138c2a28532961b17d45864c8f888e03ac0fc4c8d884a4aaa645c7772075322630685f10c39321e2fd85450c59321683e81f298f70fd41f582d6806710840f3400b813a00cc0054c5d8c22053c0f94c5b89c61b5480e4c598882493262bc44b0ed131561fc83ed04420b5a629c2fb05fe02849404c4b8bee078228ac4e30a8a145237dc6fb0a652e3e36a907896271e2c0fa4b0d816e078237dd0df00da14ba1f1c5ed0c3d08ee02382d104750dae018865f231619f4018865f0b5a466c23c436986d60f8c1b4410b82161bea4fbc4c918e125c633a82cf046d24be30084e320d1243e0318109035e0622162c1d503ae0b1210ec3310439) (q (ReplayFast.packedGroup 6 0x306208dc11b27992d76393915e962f053c0d4411b82361dc481d917c958b09541814a65888a4d8248dc4390786115a48bc705281d1dee1d08bd28237046c62242ef8496316417e83f905dd046e08d8aa8845732ec497411b94ca046c562822b16f20cf45b5843520021c1c3de92fd242602b4919877a8457046c5328ac5067a2dac20a822b08624f0a115ca65162e2e045ae8b810872245c48d833d16d610543838feb25fa21d4056877b0f120e0c7ea93fd022608aa64cc1f102924bdc64c8763256508ae300824b22be1bd427185e90e4a1c8417d82fd0aaa47348b4822b010e012a5aeca6516ba2c5c1e1843902362b1419e8b6b0e0e400497e87bd0ef633f498183fb2725309621a87e11f760d8c0f7823d01ae0be25cecc2517394ede9db87b2a78740043f88b89875a113a537c415280527e61908c988237046c9e642f18aaa154c19340a785e2029a08dcc4502362aa44fc8a65a0f21ee443b8feb281527e619e8a6516d617dc41388750f123f249fe411b962e27e4537811a93f307fc19e89f9060e2e924fcc7072785046e19e8b6b16f20c6453285f70e0e0e6c4fc8ccd172e1c6c96692970b4216a408986231711045e08b811b0f014fbe1d9839b142d29bea0581ff07260f3c1e189f914de4fe44fc4c758ce631d24fcc33d14ca2de45b589f9081a4ff408c83190e0e4fba9dec3190e0e046419b4b17a77a2c5a55cc33d165e3fac4358fbb1572504e0b98727221d504612982f8a81f084c19a540d8f7221dc413540b867a2fcaa04c67105b1501e3dc88771fd550160b9910ea7db4fb47f554038f623efc7ea832f1f994ff62fb93fca77b2d5c19e8b2f0e0e4ef2a00c7f127ff10b42275003882a17dc3d88fbf20054ff667c907913f14fee0208146a6f70abc9bd50b3886a42ca9fcc7071fb54dee900937aa007312c8018750a7ef113c382936c981324bc60453f58f661f7419952a782ba18441b392a703e54fce21d8456a7e319bc38b53efa0320cda9f6c8750f1233e29f5c0110032023a9f4c5f7252d1d4e2fb84150ea6312a9f3c2db05ae483e023920ea7cb13242cc4b3f967e39c29e0c46f0acd49163899244a757011c022834e867b0cf49e6833d27824eaa9f1c77120754f8629b84890a954f7e35c8536a7bb018426e5245884649143b053db802e003406853d98c02145c2f1856e984b0c4c61253d7846e010c1a753d580f634f29e0c3c927814eae9d58fb588923ed29e9c5d10b014f460758c8f09c61bd48af8533272a150c8ad53cf856a0304273400b882a3f540058c4aa79b462c61153cb8ca2192439453c98d361ca2177c76305dd4b5615a92d4a78f083c10682faa78b45a49e2523b884245b40a1923a846f0d3c9da8236a57f45a417c92d5257d0bbe1778388a2cf1bb48b3417b82f605d401453c585fa4c6c1298028a78731147ed8aa8a5fb2e7453292fd18954ef69de8b56a7832d54917c3111735439630090689723138c872477b8ef6299405b8b90814f029c917519b8c160744962919b0d6e03523bdc0b50ef54efe3d89300a77b3f6c52952698e3649a29ddc5590bd14ce67ef9338a7731efc9dbc7a9035133f621b80db260607bc5cb814919f94a1e03890ee933f14cc29a84e9250d266e4cd899f005148ee9da923b069d4ed61a7867706a5430618d90c0a767044c977524586a219d492253b18d8a3af2537c30714dd4eae19e917da2fa2f229cfc06903054e4e4978b96a713437c00690e8a6db3f4c7e6535f86364db21ddc3bb03554aae20b92e8a4a70c6c7925233870624ba8bec30717353f6e97e90789ddf10f47fd47538f721d4a139c2731dde34d219ecce1067917863459392867b3f6c95586cb0da21b0c9af8fef0bc2494c026860322fa11246658fd724660cf4237856ea2fb107c157822105aa33dc1ac83f3063e432c067917d2085494e93893b28b27164c8bb4fe59fca113a8dbc54b1d3d32163088c84a27f1ba49d54bb7a4a606b250ed0df001a432a2f0cbb7227e28749cf85e10d8601348db5153a2a6308a2f0cbb7055e44fc50e939f1fb6178422083d6a6bf1c4c7ed52ab9fb6107c389935e98fb12242cc4b3f84d2396250ed39f176e4ec489f8c7d143a0bd46518c4d05064aac59f4a1d976e4ec489f8c7d273e454c59f8a1d27122fea63ec2af18fa018403282f8a27f4e7c89f93b3a73e308a9d8c449176d4aee0b792ba976f4e7c5db519b98ae03543499352976f466c5db517d85f2008c64e45e1883e45f416b85e106921d829cfcfdb0ee242347ed433b883e0cec9cf53af883e08b49bc4459887a11629d6c76b0ed21ba48a153ab8dde4c629d3c0b703b94e8e20a8b0c9ddf0a1c1368eee9fb73f6c21f929ea5e710547ea4fdb9fb61bd47ed93a30eee4bca9d1cfdb27460ef41e493a7055e480263ec41f273631f2900c6f522be1a6c90053a9893e35ca9d3d37b1fb54e96296859c98fb31f404753a3a3063f6a9c7c31b070d45ee03d85b503553f6e9c7917b1fb631128c9c0632325485e20a9216a743123c944537f815a4dfa3a9c8770ea54e7e16483fea73b07f40348fc2a71f2f248bd83c9271d4e6e01f808ea733439c0fc53978bbe14da9cac4e30a6d4e4e346876ca123424486f82daa7230c5c1f4538f86162d529c5c4890a5d45ee8bd938aa71b00fc048538b883e1154611538980f2) (ReplayFast.packedGroup 6 0xe4c2275417888a1c84a0b503d8c1e40f267fc0f501e233faa14cc930435509e03380430125412e82581f2a84b183c98281f2a84702e405a8a42a843450c3b651b9863646e2a0ecb71261e2a02782c5b30b5e27aa55ecabd1e09502ea058dad01f634eaa05c0ff020233faa01c3f907de0d5a9fec129027245a22c7c58f24454fd60b685c30b314e3e034806b271d2abe1898aaea7df02dc52e53e98bde17b458153e18bde4d8a9e9c55120d2146c2cc53c38bde17b460e53bd8a8230aa731c2e705c6398a9cfc60f0c3d4e1630787e89e0b2afc1838acc95670b9c1718f0495632acc186831515612ace566830b15652af6189830d15794dee307843116254dbe5598311157d4dae49081f4a6cb10dc42953398a7e2d0a941c43325054c1e3078431260d4cc62f18536a6531fb431053158b661d0a2bec60d0af9469600b91a4a5fb08849b252bf82da4af432b864d0e510ba621b81cd05d14aa621b8c5ca54f4f4c413529780de166292fc603210a1d72807c4150f623efc6259331015a403a868c5ad029e4ee462e4ad3822643421b1c70727d10ba67dd87e10fce07bc17483628237046c81d925f15a529ee21a8a7aa02319b48085295874e06aa93dc43f0ed1372e3028dca8d8f00c4363506fa0de0df2529c3c307920c9a458ca531162196a926c061270a0242917d019273d4896111936ea33718142b45153889607442148ff5233504ce062813303c52e3e1e98e76821b0dfc086411b823609848a98a17171d45f69f5937ca153010c0475019803e006407650079fbe42a2458c8b1004603b27ffc52120fd04360868fe18dfe0c9a65ec435254d2e3e917811a824f4bbc0938b8f26293096301856683cb182409981e493f305944fc4c1f884a489260cc14d18490d9621283649813181421280c519792fee21e81fc842b2d5410a8b9a975f052441441e5818e07925c7d32101bd2de620487508cd319a43584af1a02a4c8466090dd26352b9e302906895571a648544a8f8e321d0253dc7bf0fca260618c839926d525f6269914e8fc74f84299474d87320cda1b2c13724490d060e88ff50c120d042718fe12671046e3a6811b22a507de2138b8e82372aac3a6811b175e302419e8fd50ef61ddc0fb86f50892403411e915f067a2fcc38c833d14f6306460741f7884e0cf43bd8a8f15e22fec37a8435067a2f74206831912fa260422491f3201a035c11e81f7183e41dc38c871f06ca2b9c5bc87e29fab1bd4a0a4cfda7fe4ca41b44c19863210b49ff932906c9302608d92411555300e111941c975f40ec5554a7b8806101c53d4b578b92188a59cc42707fd2c8620693c295a749c46114aaba4e22aaa55cc2d50d6e19d436b4aab8e9a308a529c021003603b2523c445283e1ba43b649ed8d961b448a1474d93da4f8c3a64a17887e30623a6c11b13da10fc50b874d26f6046c4f68a170e9a294c5ab85f7067a2cbc21f8ffe8e9b10fc20c833d15722b4c53d8aab150a291c3838319073610d4590874c95cf4024a01474d881e1f64435833525fa1d32569c33d17e62ae421f8419055e10345738ad3182230ec584831907362c3421a87af16431f848af86f50e324aa48064ad3881a1c1c7f588750f12300c62580ad07060e6c5694ae795ce2c841cd8c109643402466582af067a3fac43a8789189602b41c18ff305aa3fd41ff86cd04464ff495f865a95cf311415787071fd621d43c48c4b015a0e0c5694ab9887e3f5250bc11b248227b621f811b252a27b2502c39906cd27b650289ed15ce2d5c590833d165e294c50b811a93db2b9c5028b57067a2cbc5298feb0bee0cf459788750f1233e455c89ec95cf28145908ae7167210cc19e8b2f16720c645298b570bee10fc0fe81490e0e0e6c7f5929710d604643f089ed06ce333438d8b5095cf28145298b570bee0cf45978fc922f9281608d9421140a2aa2569c40f200e0b6c3ee86c310e21d32502cc45281610543a38a050396106450b8ad3175e1c1c7f58319086a0e6c435887110ea1f9c3ee8789055249ea50bc4150e8e072c21f8419280e312c05683830e0e3fac43588711f761f745738a1718052b9e219831907361f9c1549006942f2b9c9818c08940b311419e8bf30bee10647fe8a0508323ff40e9843f19fa285a807c6c305b133f620c8ffd015a33f43d987dd284528d62d6924c940b28149de901919f1285e9f7900f055217dc3a3840d0396501c50b8cf908660c643f588771469403e2fb840d05aa0ffc109831727ea1c1c51a900f200d4fd6206811927ea33e29ded3ef081a28149de8baea8474fbc2068c0f277a28caa10c43f1faa046aa0fc65b22861bbc3b6541d81920b5251acfeb1469506e80187f08e031c042ac8326a4f7312c93d8334a8330e549ff477ba8321dec5ee5419875a0e6c5fd541786460e22a0ac24b08824032a07c4c901214afe19292bea8070abc12782f70cb61b342724325864a0ffa9fec657004e0c9a9e6c01f0022033a9c9c01f019d4d860a48c8ea5fb1b0c1099062a573180c3af4cfd881a312c0ed81191469285e2068c1119fa285a959c6030aa216f49118598a4670eac7f28cf8a427082c10682a0a39b14940fc4fff9ffe0f148bed3ed13d93ffe7ff811aa00300fc0674ffd887a3ff27eac419257133f608c8fd49833106422d4b818bee4fb25bcc7b1161a))))) (q (q (q (ReplayFast.packedGroup 6 0x183c306846b08de26b408a93f511d504562d988a4815f18544c985f7295215844c985f7106220cc3d88fbf0f524bcc6258fcd126200ec23b87050d860dc43fe85a10b9216ec41388971332252c9798115189602b4089887b08c241e405789110ef2130c07d8151077623e23e3c0b724b5158630a8e7b0ac21854a528e19132617dc62587b50f622054418861f0bae13ec2a194a88ac302b43e380b7016a15823e3c9930e92194c32287c68ac3264c2a18615294a386453189930bee2444a54883106e2134c2e485bb0ac6225c4cc860d295a158466188f90986252aa56c0791a6d52a6235846f0c42187c93e85b30c1e266444b93f511c1298e531811325e61ec43dc883110ee18847e685a10e0a4f02531c46f295221d43f68a630c4152a623794a91f99529673d8e850c52329c7ef4e199c3217dc3a486450cae254419e88270e2e21d42b6878902264bca70cc61513261d243228657294a254419e87070e2e17240ec8027002a227c08c81471c315296a528e7a8c2b18544c9533f8c4e3f7a30ac615267e17144d9533f8c2a16842fb94af267e20c4a5654af8c2a17dca588831295d52c63d88fbf0a72312c49880ad0d8614644d154af8b4252b62dd94b10c39185630a853908d6136426d81d90e9219343228027002a195c354808d28ee0cf438b81470ad926ce329864d0c8a195c4d94951867a254230ac615295a52ba30ad4b10c2a14e4237846b0b2e11b49c587631d5552c630689aca95f52bc2fb861d0a72144c2d2853f133152be2fb94af0c394cfe20a87b11f7e4cfc62554af8a72144c29c853f0ca61934322846b08da195c23785b32716225c29893f50dea22c2a56c83106e31ec47df8370a00b4014498547788de17e4a3b856929571c140899324a8ef11bca3b54a98e0a15baa53c62b197618947ef54a58c563a12a51c6c3267b02b488bd33d1261144e236846f0c02159c28885130e0a1b0c056875286e33f3488b92f286db0dc41b654a18c7e192436d515780ca455aa4fc04f005e065c13e807ea93b34f407a8dd2a93719cc3aa86f698df13cc63744778cc611daa4ad4951d423a4c2528e88a9331a8455d4e25a93238942bc8e8ea93315dc2ba8e2ea91f1994a4754978e723a32a4ad4951d2a12a474354958976128c74554938a7214d2a48cb550d4230c2a47c2c104ee1ac27f3c4151fce24c2631c1bf0129243e0318c6288ef00dc23b419d86b615cc487402d80a600b40ce807e8faf1a2c35542498fae09225fbd02b0cbe12e48964bd7979e2fdc1cd8bd6955711ac555447789ee11da916c4b924592186266858b036a2182a46c68904c6073c7e387fea9170b0435848f380ae09bc17188f2a9130194021828d0125521e3128586a32f18048cb856e91e719fc479548590f2146c8344b138c1e17bc589542188825082a41c3a127fd483e0a6908707324ee2833c4e320cd087e335821e823b064c083803b02390d261a4920e8ae3018c0208570a903018404850bf8d1242faa3fc29b189d210e27b80371086451aa3eca15090d38561988e149cb3392472c82671a6951ee1ce839f13dd51e63008516842b08545f954778bf2159aa3ac5e30bbe159a614c5410a7e30a2a28d45118e1087e10f847aa8e72d1c03d89eea8e316cc31051bb829a10d4a124fc18bf216e47e044c3883e08848dd407d80fa130a8b0d32d22c21b5aa37c41d0eea116aa36c5470c5d51ae42f9362a8d3111c7f481fd02c6037aa33c1d3125d51963b881f6a8c71bbc29744e58d921392a30c6cf0e1e1d82a2fc40317114e9e30685a50c394d6e20681dea69717d49d35323827a4d2a889c60522250dae029836a834700bc0d14c7f84de31fa4fcc3c713f11bae15b86ea843b00e410e4c658cde319296ac40d2645038e07192d48ddb1bb49ad52db87fa013436183f105b5489e0178e4aa32300f49134c53a78e314a7f2c0692321219e23188669be701c496d4ddf880e3f92192c1d5064936462c594529ad735ac2588d9095672acc6ef82e51be55176209874ea8b717bc2f888cea8b310440f04fe59fca0782088c12902214d9606d9364a8af401496154558862317254ec06f15393ee665b8c4b07f23ee284fc431213d4cae06d932aa8a701c424b5451802e0034066504ba096187aa19c60f0f5e1ec47dd883103ea03e430f4cff99fe342407d8da88d8350cc68481011ba10ae615c86c0a89f050c93a4b1188461d82526cb11261e29329b7c20b26dd4bd620f82d725ea0b6a11bc60b0ec104c6008831d026208da8b6c42122d946a62aa91a8a89b01ec0d5544b9cf61284676544989723d02860c1d3218104b60968faaa88f101c0f0536f841e0b5a557d36f062a2abaa22c5af11794ce62a093389983182c80a80a11981510e337867106a151066808d8709ee35a2a1fc42326321d82a1ec3f503f950ee0a49424a54b112c95281fc96af0f3409e8b56822315540885439855e0b5293cc20b24f14afe05b8a3a8f17183c3c581f0a54b112c8bb93131f924a9495f5437957e331c51f51a9863a46a2923c675248d044618e8110a60b183c98281f0a86b1c8c8af543381ea03e469d54318bde17c42f68aa0a39f01ac8e740ed801e0034076455b8ac2156aa17d1770896456c0fe52a58cb2193c3945279841a0a7a8e7d2a5239e49e293ac41f24e950b60208356a857) (ReplayFast.packedGroup 6 0x4fc4654da9a77e20c259fcec904ee2cfa440cc4725be2202623c771188d359e2d2930e98f3008c00a92a4988f008c83f49b1837e06cc2ce49a38ee241fa4cac5b30c39264e20d91d69087198c421498d894a12fc6b3432f865e529c4adc02318f1250e22181fc927f06ec7d5478f8772377a2a4c9b125a90cfe160878e80470cfc2a4802291371dc48194549936e226c9d4433f8a92232c19f85c5004614e449f80230a7202bc9788994927f1934322846b0bf21a9c6238fde926b180c3bb492d8a8a4bc2494c77111012386236947891bf0f3c2b04023827e008a45ec605135922ae20c801508de074c7fe88a919f2256c1109067219d045620c92728047045446580af137e005401188ab215626b430380cf134602dc6d648ab8dea232c05789bf002a008c29288ab0a86033c4d180b71fd224fc6d448ab8c9a1914235854b13261a9c30391511fbd045608a833e8493092440741dd822602b40ee489f88220b0c0f044db88d6136a443c6052781158620d8454867f145c32686450ac2221c353833f24b63f7c45e8607015e2652443c5610a86221a19fccbb0ec60cfa443c5611136221c749489ba7ea26b492d86071103232c05789be8ac3158419793a9136d15862b088810a4a221e19789b70a2e11ac2d28e9f0ec6227c44d898d09b751dc26d48818ac20cbc4db851708d6005423780231fd2221c47088df0b4a16cc47288810b2e444c3b180cf1156230605b8db6910f1bd419789b7118215847f4888711af183c21b861f105e3eec06d81f4910f0cbc4db846b08de235c2d285b3126a221c37c8599125205244004561865e26dc37a846b195e3a4c7448fdf0a4a3fa46e986211d5620bc3b18fbb113e3aa4a4588d7126a15842bd89430ee224b2a45c0db11d551de326864508d6136404686a89f7b51547de8cf4925b183c7d381f3086e24b2a2bc8a9015e21f2460c5eb118207447ef53f58a7242aa9d4c53f134522ce45980af128542ae235801d08da008c855852ea6cf12b46b4533f902a20d22e9c5d3089d1be6235846f02e61be2477c8ef115549de93b8830a5cb3ba41318f0ca4b707443048fde91df02bc477519b823206a2460c5f10bda230244dc5b30b4a226a09fc1d1027d44ce7058776a15b1dc4846504b9fa633d2802c46f23353f1e21481ea9b63105c6d84ed388964c4a766c46f0e26180c2b74a8f8e0a2a3a756c4a11a7d39c618c839b197b1c6c65e4e599d9a09b46a94e1988de180c2b44e0b83a2182c7ef4e0598aa33da6d8c31b077a0d4a636c40926cd29be18d83bd08720e1a4d8d0270c410a261448e5892df262c23585b30b4a22a44d88dcb251205b40b988cf029223bc4b784071f4e3ef4a41432f865e19343228a6f0d4d30962fd92e494df151c86a49ad88da11bc4d64a638bfa1dbc316454983a21522197ccdf0a2e0cbc23589b38a8e13624d6c1d30bd124fe47580db127d0cbe1978994933738947144911887642b228bc911133612a428b84990c9a19143538e7e9337145c2358e788a2f244424e84b508d6145c74549998bfe18c2332c66529151d4e15f875292a30b043ff494b85825232488c9110a2e3a82488c911093e39f2177c44505dd24462358e88843f00f410f48f988de309244fc46b08de165a44bc5251b29200630784352095179e7698e748ac3181405788ca88ef111c7e1432f815e0cbc2ff88ca865f02bc3a4832f08ee15842f388010b8a15843174801865e22f42ff933f0c5d179e197847708da11bc31a85c5117a17fc2f445618a8e0cbc3a480af08ee22f42a4c5ff1fbd11de3298645002a008c0e88ca7117a1b742a480cf11821b5c63684f719650cbe2358476815f11ac057832f08ef11dc2b085e71956126c08a45618ac211b42378801112e189c2f4489788d6145ca4a480188da11bc30ac6290bd1158623b846b1d22158424e81151d5511dea52846b1d0a39e465384a3267e39f2197c0af093211ac30a851708ee39e473f84ad095234dc73e832f0c4220c47df8fcd100206fc39c8e689003007400a8090865f254423b846b1cf202bc28b8e7f095239f42568d3703b21d2419488011c0a0464197889f037e39a2400c027002a06ec0a3432f8652191432b832f0e2e3a0223bc0af0c2a145c24c801d112e128424e849f1d4234fc47c8e7108ee02b4625914f0f621ee4705883110ee18847e6832f12a111de0578897093e185428b8499093a3a842508d3f11f239c43a48027003a00540118db1006e24448a792150122382c715818f020e2004418862112a2266c1948476900329bc4008fbf1f9a199c23d49118ca6191427784f70dae3ab247cc01d002a23e244bc0af0a2e1264235801d002a3a2c25c84b51a723a2444b8e6b11f306fc0484897815e11ac28b8e8b096a3a248a8846d0ab602bc2358517292e3a2a43dcfc70dcd1856057861508d621ec73c84a51cfd21ee24d84b11d15185628b80ae8ac311ac742849b1d21145e24c864d0c8a1a9a289c4b9275111de3a486450cae1c5c236846f0c0215bc28b81130d8640149794461a8ae331a1b8c7c727450456a538cad267e3a7a057c993015e1714a3b40af936618544c98115015e0dc431085a10a86144a1b8c115015e264c41887b11f7e312c49880ad0d8644ca08ac561022a20c43d88fbf189613dc49841158c2a264c2fb86210c3e)) (q (ReplayFast.packedGroup 6 0x25a460581871196169c0a7861d284a4c147148833086e035c3d48bb1034e1bd407b90d90a0a389a4b4d133181e40844b485390a7e15046028c0109c6032c9c58b7b0dea0c1c5d84969943244cc607841b1f56044c4b49470a1fb10ec7db49698b6620cc3d48ce117aa0ecc4b481ad0b7643f24b4cce117aa20cc3d4841b12d216cc1d981ad035201d40a4949d11ca01b494451338ee644cc96f8a18a267106c8999273181d44ce8638ae90c1e44cca38882f1f764cac81d8bb0a26714e429f8c050c1240ec5d88307212a032c5bd51138b4e187287ec07b1801439e22f8768a09315143194e33883617fc71990491f55431e21e841b12d242ae7e1939d11c94216391871f0cb541fe2d38c88a0bb4df40089214a0932fec66891c0a08f183c9954cdb99b617cc7d88c0499b70eb4204882710ee1fe467a844f15d210bc9208bb08de710a430581412615122e27185432116419c2a985550cb600a4379848b0df6211c34593dc919717b460285ef182617ac2f88a87085251844b4877119b64b1438488ca868310f41a0413f855e0be47f9813f05a940d63b9927aa0671bd48f950239f763e9a802cfc3002a07f27f2c1ff17613f7e2188fc5a77207ca766c3b908123ef2764c5fd0ed2117c3b54e618e0e0eb4a354e198dde1ba432d4e0b85920b3c1ff40838112020c0144cd584da4452668c0a1008a005265fcfc307d6433264ec713206932362fe84291f5638cc9908fc303fa028400a445f8d261d7c35b845e98f3015c88a46958d6e1a5432d4c539d3a376407b8d468a2b17dc6ef85151fcd2f3e62589310a2b02b436185148d5719b43554a47a3721ca200ac0151f8927b600a9420937f0054a34412d802a04b24dbc015287d26b600a9234934f00549fe499f802a497a4c5c01513d905ee00a817a82d300540b44987802a507a4bbc015148d049e00a812692df00549e24961802a459a4a4c015227d24d600a899e925300549cc490b802a4af247ec015275923e600a916891df005487346f3802a1bca06fc01501bd23ae00a914291cb005465f48d9802a314a467c0151919232e00a8cd49187005498f48bd802a411a45cc015263122de00a90489167005494e48b1802a3f92454c015218d229600a90848a070054281445f802a117a32dc0150cb500a600a8028912301248f6488799a248da440d14f0add21f6811827e905301148c847e597ea2db43628be88df319b436c46c780ca0a548ac46458c8a087232bc29118c51916a3e87c28a2f010403181af0121136e21884070be250cc0f0446f87563ef2235c5510b72159a16dc01505b60b5c050905c815f02bc16b432f802a1104157831b05ea4c9c0eb92db275600a49c79410861f0fe41f7834e858b0c3c5c9413f802a19d464e40af802a0b1410d4027802243f2011c015282e459a00ec01d1a7e09b4730401d850e09bc6994015802a19144754015827e009c19789b7002a17c498380d7134d005619789b7002a1914013846b08de168400e85a511ca1be46e588d90b3223bc1d086031c323f7c0d88ca2803b168400a84db003a145c09b9004803b0cbc4db860f004e10c4011846b0be202bc00e81131f521ebc3d88fbb106207d430f80d7292500762d0832f136e007470c896e8a2f0cbc4db85a51185136e19789b70c1e168400a802708d611bc37c859902923e9c7dd87ef105e195c363851709b614e430f932328b5145e2d08517065e26dc0138961064e5112363cdcb0029195e19789b7004e11bc235859902923e9c3df87e50b2e1c6400a86f90d8e372c32b46c7865e26dc013846f08d616640a48fa71f7620bc3f780150df2183c21885170be2101c30f844f0a72136c5e74657804e22dc41488b88c9b15ec744464598f20052236c7f9064f101ca414027803a261a00ac881002a009c19385b310f90c9e01385a1110e009c2d0832702864012193c6450cae382c38b4027803a261c00a88cb1c16184c32693f50c4220ec3fc88a5077211b420489be802b076400a86c7064d00562d080150b66515a00ac027002a386447c8713028d1b1e00e80af0be220c43d893010d8e242c448898b25aa2524766934502261b549a589768d8f17c441887b110761fe40ec8613080e077c08988a908da1b1c76683b928ad11b667a88ea864f008c235846d064e1882455d1b5106122a600e802301aa24d44d6488b88060eac2274881865e26da326c0230c9a0352363c6c7003a0ee41d989488d8f007444883ad1115194e13e86c68c9b007489943278a7214ba00ec881117a220445880231152256c15790d90876074420c864d004e007432b90ab22be0ffc7ef8e0b20de0c9c3298c552275220619789b7004624a44d1843f03a645dc4d68ec911662204a2b85b30bd611ac236852f0a72188441887b11f7e194c94288fd1152106400a90cf044222ac4678827116d22ae45480af1155194e32986450a121b5a764c8a90832008c3268027003a005432b90d9055e256c1ff837d064e44ec7f18c550a1e432a494c8a9116224a49454cc5877a41aa2a4c5b30a91311e21f876c9163194c32686450cae22c44d3c0231989256e21d900c924f399475f82eb1bb123f618588fc91c30ef467348a9865e26dc09f895b0a72220462385f10ca6191436c80af124e22a447087b1106251c2470ccc728b2269c05688e0827f) (ReplayFast.packedGroup 6 0x457275cc011001a0622757d2d5204e41fa739c3ad041d396620387ef0fe23eec3d88fa7032a077a4b7c44112dd059e2de8166993b180c64e446f880611ba729c1d326e1394601d847a8a2712c428940258bf2009266ac05119a9243e020890e9c3f16e48bf4c8da4b63232662c43919891b1e26b86c69c1f0a448ab4db98c0e5182543c8cb150d338e366913696974e74924496fa78e25ba596c449240104b6210812c930f11144c34a35874e49a24ddc3a71469260621a898091fb111447e4953a0ee0adc84245b1a10a1da2009c9bb12a6004c2d88b2d1f6233845a08b5316322cc4202846e965b17c452a49bb937616c2245c41d19c5004e2f88a550b62084437981d1083a17aca30801303da24bc5968543212a4b0406086c909152cb6108841d0b6217aca308953031e173c7828b430c4220bc7dd9087208e2cb45914b438a822d1a596c18f1e0a184c2e6809700264f544918b348b63254c10885f10bda29445a59339168616c4310882f10763eec3fc9047163e4f8c59e8431111633845964b4b842217b42f88a510852254c00985cf0bd62d2c59e8ce3887e260a5a5c43119c22cb41d58403124211bc0a48b4b193f15442dd8c7c937717c44ab8a5493071dc487389a292af074449749538bda2d344f785f112a64b7c52a49538be224ec1b28a5492772d041898b189247457c37a82b711d5174e3bb9088842317bc5ac420f8ba61872066c76f1d91006e00d80cd08324dbc361804d041e084421f83fe923b17dca068c4a819b03344c1830d1275241e05b9116920b0e4c89340cd841a083c482401b80360332482c44923e523fe0ae8e3091f7016c88a8ebf21f63aba47ac5f51bbd004e46889830026496c18684491275004e468801291e311241ff48d1887e226a463c5e30a4e165a2dfc40d161900862df946c8027004c01088c7019a4a2c06748c7841e082c46380cd084e0b52463c20f0416107416a801a916b168c64448afa74a45da323c7050c8d11ae2fc846a915b171c86a48a1877e45a2442c5c7184921961a894ab069d1d4e2f7874388120eb482588268e2f40949d342bf857e0b3234ed36d089d19662d6871b0e81195630785b30c9f17bc30e464782263f02316c5ad1fbd116e05a81da8513182c7e3421b889e21943a140cda4be260a00dc43f003500962e2862c8037006c1078211083a086a00dc6470cb20a24066801b082e106c22980250e2e116c94e88a11c3e254c08c88c68587134c2b640258512033400d841b082e116c3238659037e1c5c2b6401b80361954107821107fe082c1608c9e80370334107801b004a084416183cb249e105c442890707fe074c468818318d50b0e0668289041e0844161821b84360ffa161c6470cb2106c22987171246116c16188f1079e23ea22dc013004a06e40a342c3841a082c97240cd923a1154066820b041a2cfc130864f0c8e1aa2066c6550c8e19641058401082e106c4dd80cd115a23d42fb8717246e3fac45a82c2819b196490993f10026082c010929d019a0b0e16182c11b710a2632a828908b6026420d84170d3a22bc323820d0cb2082c38b875311e20b0477448af841a082c4919237058235541368ece8d3b191c00980250cb2082c34e90c50e2e22bc49182c11cad22be1058ee9115e387a22dc28908b522be16088ae85131954107821105120ffc14484550416083467181d10c8e004c0128659193e0b044788fb70d3a4314491871711f722bc707428988a623ec105820d051123ee229927911f522d605688750f1207823a9d2851cb1195602686551fe91be625890168cab1954130864f0c8e083410586a90ec9195620d84170c8e19641058655115a23d447f88f10e2e1c1c3a946558836105c3238013004a196437c8453218a195438b88b48df3004c0109213019a1be232ac41b082e004c0128453218a39444ab89050caa445a3a9c7531ca5394632386590e2e082c76248b584163b1445a46558caa191c10586d923691a76106820b0d391be632a86f90cb2082c6d98e731ca246d49f88905065a3ae210dc013003600840e880cd04354a764a9870713754a2e36a842726dd4a1613c82631abd41262fd9048a4f717fca36525f86262472807d00f28012f3e3d88fbf179d3f7e308814f1fbd18b62a3862ca4671034919525b83a210a47fa4e639cc6376a491c9050e0e248a457c905110a0464457523791ea1c1c47f523581de35228f9c6f505f546d616182bf1ca1281618c8a0486471c8c3b3413f88820abc17f81d1084a0ffc1908323027e02fc062802882cf1c4c0b35169849641aa8b3c017001a033a423c489108d450e9db92f2a27f10f4a374fcf82ba0e6c38d84351f9d248649081f2a2670c6c1e08352a1c717d405b8dde89cb1b5487142b7856e13927f2c5a30a82188266dc14f0b4e5092465ccdb15d23f9446590c7861a2ff266dc8cb17fa0c3466d90c687c714fc1f150d98a8251c2863cb7b11960c4c5fe4cdb9762232c5fe8cdb181e3ec4602853f20bb17b49bd900581ae40ca7dec4472009336e7de8cdf182641744658bfd19b60c4c5bd4fbd91962ff47de840320bb33845ea4fbd91962ff42e385b90b8a28646058c01077201ec7de8ae919c20f4c69a905d2239232e96f8605119525a637a90d89197431c5748a192266303c307841b1f56044c810804503a2))) (q (q (ReplayFast.packedGroup 6 0x1fe8df8eba80bb011c732826d1d7e00c40168e75008e3994028804f1caa0d1c708902722d500c60238e6522fe0174717802d1cea011c73280511d0600c41a382991c220644136807f0f2240ac8ce8ec3069233aa02ec02d1cea011c732805d009e3954338829919aa428c75f405d9d524404747804722223992016c0471cca0144741803104e2017401687d50f26203462f807f1d52065c71791010419017602e8e82805b011c732805104e2042403a802d1d1e068c2908c52821300b474780471cca14b466a8ebe805b013c72a820b008e399413880511d0600c441c8ce9212638bc170835b04ee203c3ca802d00fe38440c780490212412c477922e84ef011c631420d9f2e3a3a0d1ce651d7e249c90e404fa2ba011e7418047052a351c027805d894212cc8938e8e809f013c7088047051e395414a8d47052639d410680fb1b6a068c3c887c500ba03e20d1c0f5293e455a02ece83008e0a3c72a82951a8e03ec6da8031052639d4130948f0ffe3aec15e850d1fea412a027ce83008e0a546a382931cea0a3c72a826104ee1f2c3c980f51bb200b4747852301f100b6250802c808f011c72a81a300ba351c741804f1c2203d413c8dd90a463a3c25080530ca6214473a8c651d85011e02e8d47197203ec07a8db51bb2011c03591ec84ef09f464041a380ba03e674e81011a8d017602e8db501f203c46ec40f980ba36d47418cb9240a39543358691009e38448ed8ebf01fe3a7426a86ab1d7613dc8a388491006394202ece831972481472a866b00ca240c348937508820d6c0278e11007e068c07c91db05da23648c68ecb011e3a3c24c84d702ca3aa4717805d04ed068e26a8c7081f3376401f8e9d034603e474784cf0d5d03e671780551d0632e49028e550cd61a449ba835b00ca013c708847d093609dc75484d70cae03e404a42779c4a219a07cccb9240a39540278e110d2239d40e280f909ae441c76141a3807e3a0c65c92051caa1a449ba8065009e384483a8e7524863a3c24d827723fd03e6741849b04ee2142027c04f0ae603e46a386c7232a3aa44878e2481f31ac402786911d0603e46a381a309a2131c7548e8f1c4a014c83a8e7505063b148e38ec28347068c90d8ea8834703e46a3804f0ae621e41068e2501ea376407d90dc81f3013c2b986c709aa465475485711c49013e07c83471caa068c0278d4709aa383a027ce83007a41d4717804f071620143ca921b1d5212dc0cc827900fd0e2e741921b18ca3aa46728ec283473a0c07c83471caa19ac01e90751c5e1ac46a38e0f0932133c747805d23ce120207cc1a31bb203e407a8d468347068c07c8d471cea1a447418cb900d6476c4488ebf050639540808e9d0a461aac7478ebb0942014c3408951213a12120d1c0f91a8e068c74784c70d61068e07c8d4700a6126473a8e8319720a0c0d1806b23b6224475f8e550d02121407d88091b6a40ac3e28828834703e462980f91a8e014c24c8e751d06134475484811012203c815879519ca068c761834d1ca903e6487806512061a449ba84411972481472a80411cea0834741838b064200a48d5849909aa3a7407c8dd9014236d413b8c6ea35701047655191853645fe0ce8e54a2d31cec761515d833a39928abce2f19a2376286eccd11b6942e639b8ea88dcb098414286e498d33aa4774845d10c1318e7cb8e6490c31cdc76146f99d8e0b2c76146e598c639d2283c5c70a95120e0838cc884c706bc708419d9d06120c6ec866b007a1b946a3819d1d1e098c65c8c691d3a03fc6da803f10c219943ff8ebb057a4374277850f0a0e455c75f868321721be42578eb31d52161c8ca5157890637640ce852d1d1d21862418dd9033a3a3c3e187cf10c244de2968ebe90c331a474e84831bb21b946a3819d1d1e098c34182e52172445412184af00b60d6c75488611c5d31a62418dd9033a148c7474483807a067474786e51a8e019c1318213047a0b8c02b80f11b6a00fc07c8e9d0992148475f8683222a1f443e987c5109a19943ff8ebb057a143489b8eb318d2120c75451378cda474436d51279d3a148c825c0f51bb11b960ce8e8f01ea376429186b182023a72330cebf0a423a722f3c5211d7d06760ce85e71a8e128474145e7833a1264330868900be098c741803d0cd6126c24e8e9d1d5243e473a85e70fa21f1401a86650ffe1b9c6da8ebb057a3b0c28694a10dc9179e88a81cf1d7e14946ec419d9d0619843588d4720963a7426a847d04c6179c0ce8e75053a06cc04b46b18d6233ae07d8db48d6300bc1318e830cd6469c3e187fd01ea19943588ceb1bb23aec15e84ef1fe9198675986611d66127c74146618cc21a2413191f6905720ac6ec50fba3564072825c263220637648258db5007e469c3e187fd23223a0a825c26318de3a0a0cec19d209542fe3e5880323c10676344805f23f61f444048247033a42fa2f3ce8f04c6179c14e90f91d522d162ce8e251689179e71782630bcd439e07c8dd8a173098c8ee8e8f0202351c033868301f203fc6ec8db5007e3a0c8f18eb3099e4634048829d1cea42e471792110fa240ac3e29190a17306bc825d1ff1c21409e85c8cd49feb4374320932101a53f1e39c8e7488e713c433d84b10cbe11cc35a91ad0ff93ba639e8e749d93154c833485f8bde1c1c42f8826846f10a411b4ec5896e) (ReplayFast.packedGroup 6 0x894831405d9bb648d46db404f89c624bc265852e808f29047ed8afc806f0a9402182a0805b0e041bd83fe800300dc0168eb31d06000425c8d47093e3a3c03384b51d5212641064037805a3acc74180010972351c2588e9d093e3a3c2908ebf0932042403384b51d52011c73a80371caa013c3e887d3108a213439c8ec71d86017475d86b5228e36d4638828d226a399202ec62b0a421d546238776809f00b47598e83000212e46a384b11d3a127c74780371caa148425a8ea90932013c2c58e2f11f65224732404f805a3acc741800109623a7424f8e8f093221e47328523105500de0238e7500021264741802d1d6612c474e849f1d1e042425a8ea90972351c2318cb9040600f402781b5037638bc708810704fe0cac3e187c90f9e1e7c908811d1cca076443c85230a3637642c3803700aa36d43bc803f0a16026c067404f80021264741802d1d66127c74784b91a8e019c9c68db5006f00b47598e83000212c474e849f006e3a3a023c02d1d663a0c00084b91a8e12c474e849f1d1e019c25a8ea9093206fc9c68db5006f03c408b40019d0600046a3802d1d6600dc41e8a1501ea376402385250a463afc747867b18ed011e00080f8806f00dc75481a3005a3acc74180011a8e011c32f86a30cfa3a3c26286b0806f068c0168eb31d06458c75f802d0002011c2d084e10a42137a000c047005a3acc01b8e65033a39540008e9d09a631a2000c0011d7600dc732819d1caa010c105802d1d6619fc0d18e831e66017463f8db51d1e3764050823b05a2019c88490e90a1e04b2000c02d1d6600dc732867f0346011c741865f0d4623cc41f883d1bb240ac8d38e8f09923a7484b800110b244da01bc1a3008e00b47598e831972019401b86790cfa3a3c26484cd1d3a3aa403f804f1d7613c419f8e55051a47ac33b8860809f00b47598047006e19f474784c9099a3aa433d8ebf005a3acc39b86f8806f3a0c0d1802d1d66416c0168eb31d0600dc01d803d1b6a384472a828d069a313c7618ebb009e3f1a0d1c2330346351a119c02d050e3aca0d1c02d1d66098c0d18ebb04663994130802d1d6632e462786750086491c6da823912e20b241428e7506760db4078918f05e63762119c02d04de3aca0d1c261005a3acc741828704de09ec1428d471cca395473a804f1b6a03c44218dd923b63afa027c45d1d8632e4119825d1d7e00b47598047009e3a7426990b8809f00b475984731d05011e0238d471d0600b47598bf7009d045e2918dd8821300b4759867b0bcd013e41f88090f223a0c0238d47005a3acc32f828722c603d475f8dd90a5a3a3c1b580530cfa40747548485245a3a742b9818f0b9a18ac76340479d0600b4759865f08c6013c732806502123a3c33e81a304ce011c47b91591c2200ec1388809107e40748b18e9d1d7e31c434b91db1d8e36d489d825b1bb218ac02c809d090a15cc2e692f9037e06d423c8a4f241a201408b8b2a84e33a0c133804f1cca019402391591c2200ec0168c911d65011e133804f1cca00b4759828d1caa0a4473a87391d86011c2b28e1084cf00b4759804f1cca3aa413382911dd1099e754807f034600b47598109168a481c77441a3805a3acc0d1826384f639520d1c04f1cca01940168eb300860a143728e7508ba383c2b64109809e3994032802d1d6604240d1820d84f61b940218e548347013c73281a3291239520d1c109009e3994032820d22b238441a1902910f2162c0d18db5007e195c73a920d244108360278e65051a39540d18db5041a3a741318ebf0a5a439a131c02d1d663a0c33d916323c620f46ec884b05ce18e2106c04f1cca0a3472a82911cea0424032802d1d663a0c2908ebf229e458c43e8e10834700b47598e8319e231bc33041099d5204240278e65052239d4016873d1d650426754807f009e399443c80652052501404a407f805a3acc741803f008636d415f8e54809f00b4759826f009e3a3c03f91031bb101fe0168eb31d06197c0278e8f19ae3afc02e85251d3901760168eb31d06197c87d404f80ba013c6ec405d9d0600b4759865f18fe015c74e88590bcd013e033819d1caa010c0168eb31d06197c2968ebf10b2458c02d883f1c5e40ac80982630121011e0168eb31d0642fc13f40318ca21b6a016c0471cca45fc018805d005a351c741867100864824747804f1d52135c0848e1100fe06fc22e80950d5a3b0c030868b233a376488c8ebe80ff00b46a3804f1d52442c71784d700620174023807f1cc904260168d47009e3aa48858e2f09ae00c402e80471cca0d1c03fce75071a0d741358b34809f01fc7088347009d01fe0168d4700ba01fc74e84d50d5d01fe0168d4700ba48247478031008e39947418f97101240ac23a84f109e63aeca3f8db4809f39d402e834d22d100c602e8e83093200c4754849d1d1e1a3c027923d1ca901760168d47008e46447324031808e39940188e75009e395424c826b008e00b46a38043267619c43eb89271cca39d48858e2f06ba0e3417e8b1a8063011c732917f005a351c14e8e830ce24864747849b24363a72016c0471cca3a0c0168e750062128425b8e8f1d52067472a8671196900c60238e6504da00b473a8e83008e399401881091c22068c72a829900ba0144443866300fd068e028866b04ce221a084c02d1cea011c732834722fd)) (q (ReplayFast.packedGroup 6 0x20c44848813084a4bb427d46c78c1a11a4232864f07be20bc41888191f7e15f439793e083c74b7c09b81a70cae02f44ce80bd12fe18140f181eb0d8a413448c41eb88c6119c3638b7883c702f405680b903d6109448c41a7934a04dc05e89b90bda183429f846308ce069c30d8831102613ec05c8925084a078a0d3c0bd137217b4306853f08c6119c05681a68caf02f42f785f313390f9607b83e50cae18343e0880d1043073423384690bde1d1c8ea480da5be262405e8c8b061a25023e0c36525be160c46e831311a51eb60b481fc8e2f10f41424657817a4b7c1b2897f062624621f2cfaf01ef03dc45143df88d2119c30e83e5105e0f841ef87e881ef03dc0a7880d11d1172e2f78717104d07c60f8906687cb11a4233820f07ca0f9c8ea41a78c3a4cfc27d40f78cae232407b81a708ca11a4306857f103a20cc30e85ef0b961e7e3eb88e88b9723b440b8988834f195c23284690c1a15fc40e88330c4220843d681a683e3155413d41a7877204040d540f788ca11a4306857f103a20cc41087ad0f8207343cf81f321660f9c2e585eb0bda17bc07b88bb117e006c46640f783e610dc0f880f71312257c4958975085236e423a40f7a33e044c0d380f70c41195e05e88c50c0a33844a7882911ce1e7c308865712fe2084810919f0f820114089812f241e4c0c4b389370dea25ba414c0bd08960db42128919102e0c4c4bf481f84b643aa40dc113028204bc0d48149050d110e221836c902f106c21e836c901b052488e47d7a23a405497784731fd102f605e87d71309201e3b7903a8faf1dcc2fc86331ffe118c2328e788f93146c2ae437188c6119c1b847c7a5e617dc8d9479d8bfa1dd431845cb88d211942e5411788c632a205ec117017a26823c8c5e10d4d1cf67f4852d285d1a5e3b7908c822f045c4648fb10626247a08bc5fb022e1cf44de85450c5e168489485c71356228c34b83b911d244740a488a3289a2f3c3d3473d88c61dbc7424117822e2642323cfbf0f624bcc3238fcc8d5b138c834855103ae1ab40b8849325111ab613185688bcf099c0fd458383ca13e62258284817b02f42f391850a72045c4c8846308ce337c4de85f30b06228c7e88955104e21cc40a84f909f61b1405687b7123d179e08b85e71321160e2da858286f710943db80bf1f5603141bd45e78d5a23222c1c4631cf905d6217843111a902f60ba92f10a7202f20bac73d119216e44d585a102e902f639e88c90bea118c233858312d608e448f80bd09f6205c3dc94468b071cf446485f50b72160c2f385c71145179e4d5871b085a054c2f3908d12a91ab629e86ac8b071cf42dc85a10ede26ac4648175937a101c2e388a30f3e0ee45c088e908c225540e9844b223a4e7448f841f0292450c089858312d646e418d82f502ea22a449e822d085e4fdc1ab458388d2119438d8c6d0f22160a39ec5c70b721684277811708c6119445189ab0f3e0ee4474844b19c207f49ce8fc3191a255439e89bd0c821c1c48f85f328d61b1438c917722923cea0b0c79d02c11e7e308865720f651523cac71b1e390fde1fb83f101991e4e22480cc8f23207c3fb473d8bfe10943db84731f551ce60bf865e8e6f118c23284891e6d1be61ee8a348de7315472946e586360f0479245b18b621c1485794750d864cf484545cb8b96206c2bf46c790e6205428046b78e0a1d4436190ae8d6310a406646ad88c6119c9a385f50f8d1aae0e6846908ce176c3e081f28d2f1844a2a85ad0f7e207432b46958a8e44a2345c1431f8119f62048cf48cef1544335c72721ed198627186c30a21197e39390708cb71d8c87b465788d211940a7857e835b01e41d781ac88431d8c181434fa2da050c210923b058e0d3a329c60504b615ba328d3bd1875125627184291b721bcc0e886030bd23b2415082b70aaa080c13e93cf272a125401445e799f24dcc50245cb88ce11a43be45b18c024c947e6811310ea4dfc8cc45758852182c578457187420e9c1cd8a0c8acb102489793628a1f01b4437426584ca201a1a0c41b0681140e2148cc0803710fc20e8607003513ce2a290ee89e315e42ba8e3689af00a40a380bf03d113361f98ff8898f15148b8424980be09247cb44c59c6e38ec2ba8e3889171adc9ef42e3807e018486582332719090617180570481006e00d8982890b006c2454483803616c223cc01b12a511d600d892288e7006c66840838036020a22fc01b0d29117600d8e188717006c84243818036117a1bdc01b1f79033600d80cc827f006c09f436d803642aa1b5c01b1c650cbe00d832e85b7006c16d40238036008a00ac01b00290d3600d89ec8693006c4df4347803626da19fc01b200d0cee00d89a68657006c4cf42f380362aaa176c01b131505ee00d817a82d3006c0b442e78036261a15fc01b12ed049e00d81268543006c4b0428f80362522146c01b12690a1e00d8928850b006c485427f803623f213ec01b11f109ee00d88ee81bf006c06f4279803623aa13bc01b26a509c600d88e484cf006c4614263803622f212ec01b1171096e00d88b68473006c45942338036233a112c01b1161083600d88a48417006c28142038036196a014c01b0051016e02d912a837700e424141a38e3600020cec3f70ed504b620f91b8823b17e496541178a8e1b72084c5cb28d903e62238b3880ff) (q (ReplayFast.packedGroup 6 0x119413f83df064e2e241dc81210f361e840af857f02da228a13fc1171309080608b89850cae183413f816d87e2112c0e989ab02da4acc100427f8cae183407b85f108c6117c44c89650e1e1c24389827f05ce25343aa86ed246610bc499446381ee101c38283f129060e843f987870e821c648bb86ef0dd2083222fc96b033b4c5c1f84117833a03cc08b88d111d9045e0ce81170cae333422f88d10d55117e22f8117223a339c3b881b71d55117e4de819d822e03dc32b85f1039611a42338747033a475430683f1199a26aa1f8c0f311d10dc6231846509123cfa0cec19d01e6045c66688e8833b06744d54117822e195c2d988a282c316ec2a185b0822f23444de80f311d2195c07b85f108d2119c3a381cb23aa18344d5811703a61a8a08bc0f70cae17c429f837081e703cc07b86570be2045c2ca87471379045e0b08747022d06762d2865682c303cc07b81cb08ce11a432b85f10c1e1e5c43a819d02c21c147e689bc833b03dc0e586570c1e17c423384690bb61ee407981130e064d6c4ac813d0b66229a0b0c5a10ad9045e4de80f381e603dc32b85f10ed103ce07985510c06168408b83eb265a05843ae870907021d9c191819c87030e0422f859687d7154430187590ebe1c3c0b0c3eb07e2120c35e876a822f1f1c07987210b42195c30780f70be2072c23484670b6605843de81170ef9058632b860f01ee17c40b0861f0a7203cc21885510c063e9c0fa814901ae41c43b1871f0e4e203440a8b88901b154430180f70cae17c44068327102b1fc43d881df022615ac387828c901b180c4a281671119058621880f30ae603dc32b85f10012001c002882f106220ec7dd87b10ff23e9c0ef8b892906058409047c78c0612144c247218cae03dc203840d0b661dc4301888f02ce251a079c0f70cae17c407987210ed3045c2ca47218cae16cc2d2889881e7195c30780f70be22344390897b080e10c43b4844f1bbe1fbc3fb8fbb0fda07d4079861e8ed30e841d6896525222532390c6570b4a03dc2f8859507ce0f849d388310f62078407888528afb15f44d7470381ee072c23484670f8d19ae218866a8d7310743b8875c8d5b101c0ae866b8c2224822abc4450e421db213bc5570e0506763b5819d07d609dc2f486b90ebd123e27486cb1f4907ae2de817d8c021ab207bc48f017a07ac46280f702fa26a42d6889d25be4a7a247c0bd03d6231407b817d135216b43b4417d817a07ac4628dcb03d602f42a880f70b4222742da898f0cd602f40f5817d11ce073407b889d0b6a263c46281d10c0a15442f485a112ce10d40a683a7101a106c242843f13721d1c40a81130286253c18c8707081e0cdc3ec87e10fce2814154871907fe4c242cb848f20a120560f580bd25922312406c1eb017a227407b85b5131e2314302931d017a07ac44e817d11ce259c1d3814d01ee16d44c788c508c611940a183d3101a096c2478e6a901b005c8278e3482fb07ac05e80f7113a16d44c788c503a218142a885e9223a05f400780a910191fa604389f9010200a23d6c5430a21140645781fa83d707ac46444fb8aa2211c271904108e6422a060c0c1018e00a20f5c1eb01ee13ec2808faf0d5716944d745019b9613ea0bec60502fa096c98e44fb8b66338430281d10b42229c44492ef202a16bc2d288931132154424288210bd2223c43f80a509f6100c307843104b624842478149251107ae07b81eb0c0a16cc28085af0b4a224c98e88988a0333842f787470b4211a423388890b5e16944138893113221ac410887f039a4e120f5c0f703d61c1435585ef08c6119c82681e725f21004056874f10e6205428086c5123d07ae35585ef0b4a413496f92f921ea02b44bd89150d8a07aa355d2df130a079c20081370bde1d1c2d0846908ce1eb40e6860f08621aac3f481490fde50ac0e247ad9b96079c1f592f9104a079406085a50f5a238a412c5a5132d20862a8812f028220348228267274200a2406c5510c0a07440fd8cbf22ca099a3e0d2770c391e7e275825a81ef03dc32b47699f5e2272363c7270d8e299238ec143193903de07b85ed13421c744ab88c889f70eb41dc888882eb1b547f940f781ee232427d817513791d161c983a1075a0ee44b6895924a6229a0f1c0bd08ca44743bb81e282eb232430584850e3a23240ba860b03a211a423387d711ba073430791d507ce50940a48faf111e46ec4af872714ca15442f486c78a4e167a0bac71d11921d140ba83df0c1e1e7a0bac39307420edc1dc87691106223439384450d8e228490f887f02ea50ea3b4c13511911d163a283df0c1e23a43eb88c88e8b0eb44aa471d81ee26aa31bc60b090913ee05e871d135218dc4bd84fb102e238a31bc0bd135218dc670894c8e3b195c27d871d11d11cde2dd87368e3b112c38e841b06d91c7638e8749017a1dda38ec46503c64472363c44b0e4e4d7a31ec63d0fee1fb4310853f0d4724bc4d0463d881211343a49483089e10ac31e872712d518f605e863b8eee1da231bc5ef0c7a18ec31b87071cc20eb441385650e3a21c443a88250f0e1fb442087450c420c542a086a28caf02f44da459588d2119c0e6860f23a913ee307882087cb1bd482141e398ae16342ca8f72834f17ac24240f7919203dc1f28faf034e04dc96f81e30c1a195c23184670d8e25d429f8619105a) (ReplayFast.packedGroup 6 0x4a0a412d2a304b2311a40ac4930b391f5645483fe8ef30b5416c866d24a109c607382708e8b10fc44d80fe82170c3c94783548063042c91f82370c8600c2351c0ff11a202f22bec0bd0ee203fa078cdc101e237c2233c7550ad902f62be80bd01fe119c21387928c7b1d143ea44db816e136a05ec0bd187d14ee0628028817b02f42be8c210ef2490435140bd81fe02f431e8c21092a14ea05ec467184203fc3eb857d017a2c1482e8c348f2f117437d4779954a17c441246bd80f20ebc0d546618da21b2c10145958e0a0a3c9a1874088ef032413f4155884e0efc18d8cf710da1c4438582e6825b1b7c70140ff988604b407f815508ce11dc234c3cf0ee60262233c8151731055607f81150afa03fc096815503fe3084582904d154a10c423386f50a2a50541d08c0a88cf2a9421882af186a02dc8719117075a1b0c81992f517dd055635e8c2081ff04b42ca80ff08d210ec0aa8b9706222d441e7856108ce2a8a0aac595025a03fc234843b08ee0f3c2b08aa50cc2055223bcb5306222e62234c469178d03fe61f88290b2a04b43bc81ff25a210643cb847701fe2a9448e8bee8ef320a42ca812d10562a945e38b050bde10dc3bc9433274630d2415c7a1178e0c2c5a94829825a4b7c2ca478f855e1e3a412caa509ca2c1237fd00d06fb0df437f93c887cf111c09983e69043058c0fe481586263082406d38122ed1fa6031818c8f8f1b0c9a047a188323ff23bfc77324cd0a163f4932e82b3112c1428133884a04ca0aac12d031e07fc0aa860f160905562f78b050c3e2a944188415261a1ec47df874f104e244c979870516d2044c6d88b77086a20040aa8159000a2c4a23bc5ef08ee400c418861f0c42183c2d78af90a861dfa23bc5ef148a40f423b4797883217bc31e8aa520062c14418939e8f1f1bd4596895a8f0317bc30f902525851dfe57c85c90b611df63d88fb88ef317bc5e38b05086e036c42985a10b5e30b496f85430b622a9232bd32b06f744c4988412d988628bc09686a303c504b61a781e30cae04b41bd46bd862a2d4a096d3d1025a1bd4671834d0da61af23b4c6af19611af62fd8545258104b67d882af030e04b45828c6b181504b6204812c86f7078c1bd86570d7a30d45528b050be602dc218878e8d7b112415781d1084a0ffc37a915f0dfe40cc806906f27910dee0ff8656825b0c5455286bd16a60ee40968221201e302a005c5ff06f50016002800a8ebb00143c04759800a1de23a2c0050efd195e29d81e3945e1d14610834f03c62a942fd85450cae417a0f1c34f01e62a945e3834f023a2c1406d843721021dcc374935d186a11845cc9035274602dc3d787b90d7a445c7dd887703de3f340a68705181636c40f18145219233ba08ed0812382149408e4745984249841a74739a396155413e47379d0a1c863158e7c8e0717dc67c46a386262e621b6c42506d9037e06f93ce869f0d3c0ff86a28ddb4c9c17a81888d472f1c351830d18411a8e1a786a31882205c5168aa30bee0cf49f68bec8d47310c1a78a2f102e1a8a35ecb8117dd1a8e55286bd0a7214fc3518c348d7b16cc31088311f7e24c43618fcd0e0a1ec49798113189602b49d193d91869198629c853f173230d4330922a854f0f2415346b78b660ecc42f46aba3de291a351c601212a195ea5192c08c7b14fc61a45db8d6e1d3a1a7c34f0b2b322c2becc210a770c345e344e589b603c407f937a869f0d3c61f4467867a4fe45f6434f88ce0d3c582446581ae25a21a7ca2f188617bc272860f08ca074460583e1069d139630784e5083214ec2f78aa52386400c850453b8c1e2a9c51885f108ca330c606924f17e11396621860f17322a949868fdb2456118498785390e0a1b0c61a85a1215d120e2d9930e88ef209c53c44679886119c5824469860e2e62233cbc70bde036c21b8466869f17bc20d91c3181618744188fbf104e2fbc1de91b906360d3a177c24b05de035c64c4467a386214a232d1c32375118e06d84370b66214a22fc5ef24ee19521f8c44b03a610744d18771199e029c8a28c5687cf11dc0fe816301bd0f8621c83c30ac10f7e21380cc86e329ec843427f8c0e138c36a93410bd1080620f8221063621920f1c41923720ef413c822f249506762fd8545259505b63b8915282bf0ee410741178fde20bc435844f01ef193c39d93e081e71dcc81d40bd855e1392002c3f11fd202f432b80050b4a045c4bd83f101d60c3449940bd87e2112c98983f103a624bc00285a10e72195c2d9811701ee223c4468895074210b48714007918e41a2002c65701e6183408b800712f600140f183f0800f195c079860d135603dc32b80bd000a045c1f8844b0c761c9c003862110761fe4193896a800f195c003853b017a001408b877706e22642003c0bd000a045c1f8844b0c761c9c32b815f03a6001c1d0863c82bf00144de40f3817a001408b83f1089618ec38c80f70cae17c40e5846908ca119c8ea861d0e8e0f9c1f0882f1312083c40c87450af9001613f800507e203cc4d093d11fde24f4182891e81e7195c13f80f30c1a26ac07b8407033a25ac39b948313221fdc29d932881e703dc32b85f10c3a002641887b1268d001e1f881d3125e258a002c0f70cae17c423482010c3a20c423381cb23aa0f843d881df10761fe4417881907ce03cc0048007000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46bc2cf422b810a016422883c303fa1634000858b00b2470406b939d03a616ec2a885a104c20af42b9892f09ae30a411186211d0e392c41a86850f3208ac7d190d704be02b4a25810284bf502c16c914f05be15ba115c52b20a6156c2ae8e5d1d36381c02f86448117375c07a8d44810b021402c861304ce10641e782cd0aa211441e483c30a8631f487b825f021a0b0c11581d309ae21b4111808b05461a941c542c387920f0c1e78419238243fc36f818319fe0a5c161949b219d060e87f916703050b362a8854b0c0224bc1fe8c030695099e2a8805908a20f0c1e782cd04ce08ac24491af21ed0b36042805908a220a42a8805907860f3c16688cd245e49342718599281614b437d42cd84c20af40e984d7125e088c614871d1c96215414e8e95059a39ea42acd3b1cf612dc67648298aa2021402c83cf1176423c36080c90122018c033859889af07f40bb827a84cf10648e081fd02ee4d5404582971052099c05082d4845748bc63e408580b20f3c1e183c908a221fc0e884190aa2181460490db10aa3eac86684d7010a08ac7f0886d07fe0e2c16386a50545215642a9039252d21fe7d880590832184c2a586051812436c7d584d7102e08ac3b1849310fe4a22137cea104de397a0c1d3930305234e2a186cd0a21233e89c856c90131b3440448cd8c26152c45d924d143a502a464c3250405231e58589311491062e0c58d191a6a068469e48c58c7e4712461c25f21ed1f360ea87cc917f08849258fe291771b04451d08f113b459c9c642598bde17b45154257a0724b74951825704b245d2443cd9901ea37e2432ce5f1d12440c6e94815a1be01a440a480b93c6235c4e748019646235c55d474da0da1b32380c70107fd13a629f8bc28433103c2068a9283030c6408c874c82fb130425a8d6880bb29ac8238a3e80b301740be908d043201740be908d0aa201640c0943110a2202c57984e90c1e16ec30f888718fa20bc0a48fbb1002411c81d8baa90170164428805d26b112064058eb484932ee48238af280bb12040be86130eee059c309877702fa092402e41678c06059a404c41f1fb9164e3c5827c890305f4309915f0e3e1c8c3bb86612689017638993450d961b441c582770cc2120402e428f8c260a369a48776849305f430987771fde1c44124870b0daa164c271828f057e338c1a38491223648bc29b42498ec6228a115c5510b2e01c4838405982fa01649a482198c261ddc115405982fa016410c8713268a1b2c368838b20ee09dc1504219917201660be86131176016438993450c061b2c3688167071609dc330805d8aa2227422e84910b2e167c2dd922f0a960a3202cc613030222ec2a8817d06520af42b987772862219427484990b76122463e90f7110e3a440a4805d04be016473388090d121f14124826104422d5c72b904f043200e470948bd861a0c5459148bb8902184c3bb80d51fd221949ab48b98c26322a45bc5431d3d164e7f480e10b260324133911c8b273fa488e84e303a622dc3038fef0bd20a3c2c948b788961ddc31d80d50e461c7c29286cd0a3122ce347859c91630ca415e911d0b1a099c744822d234e39343e18218915f0c3453848a78a7e2a7a452ca49208e29c21a3c607068d228e671838a914316bc54c4899854211e244ac727071913962f884e490b317bc2f88a929017127c74846b38ce21a9a07cc2af01f1194629f865088ff0f4c2b88e7682fb15cc2a8847f10b216f40be8499091243dc63e81731d220164404880b2056213444a8e9120761c7c12f8e670d120e2c22e86b3226a3b0244ac4990cba3a1489690131a9206bc709417d90b216f40be84e8910f1224748849906b643dc63e8379070a39dc733826b224113a6309889488ff154430987770c0611fc44385bd221e165c0be8171092213a487b8c290a9632b483444e98c0613a4275820d04c615aa443c6130eee11fc44e889907a615c42d08ca3125e221a44ec4270c06299437486ef11370834247c7612186198223fc4270c06154438f87230ec61984247847e9133180c2a885970ace12443878709041a11742474481884e180c2a881d31fd217a4274852b22ee1c7c391866108ff08343b0405989023e5c23f80591cce1a046ed90531d811c76309871c912b30a48db48939126225424f8eac912b3a2c25c8d38912739e473f84ad1a6d224606a844b2399223e13d84e68f1707549dd424984ae399c55888010f16036c124405da2ce01a4031805c89cf139c0618028911b0abc47848898862517a439c7d70eed1c762a58c291d2511ce2128faa8303372c439860b084a07442a88c090e3a17a47d890db25de405426b8493030215c41e988870b42166423980631b9a03d469a418183021b1a443c6130ae20f4c73785bb0a9630a47364883861a281a439cdcb0c2633843bb8859a11221cc2b8c57110b121fe917853490fb0c3456a48658a7e219a2b8c57110c905e60c08179005121ce8448b8e90cf0c345e1486587720eb45054861a3b60e4242cc57114260ecc5e648518a7e306a424d36103510e4618d83908d9b1b4c366820289cf139c0144845845a0d5a421d2ff0a264d9c79a4841861a2f12273c8a909cd20f6157883c907f031411182d8907b109491248398806506229dc0bf0a7520b61908b389057019ca07482987ea4e7445443a5874a) (ReplayFast.packedGroup 6 0x22ac46188e291e32b1c474c6c51615238e0278ac706262bca461c8ab009e230a466c0d311d1230e29f88e3158e188405c883109fe1ec45858637118522ae02784e70bda183c29f861f16ba22aa41ac7551d3506862208f1e8337101c0d0883519ea1ebc0cd902283433ea42038835034233d2455c82f10623eec3d89087119917ae1de8fb48b771c1c95b44e791562f0c2dd85ef0bd622ac47884e68b7722ac51488ab09ce16ec2d988f691f323c43058c3c91ef4d9440b8b008b7716cc455804f01a62e4c47b88310c42229c61480b50b7523de3d89301153d23ce67c8b6691e3121461e48ef95ba330c52148ed974633e453648ab8a7e22ac47688ef01722f2c27fc5ed09fd23be476804f16bd23b627388ab060e013c5cf88ed102e17b446b8ac691db23b42d989fa91db188441887b111d74e8c53348e99b6e239e05c92be91cb2c2c9618ac691c716cc4ef48dd95c2152452448d5974e4b5453848b18bda07b44588a0691a728248dd8bb2919f27ec9618a369177034c45d8db6919b2a1c6638b7a91930ecc8cd45bb8b7636ba461cac7198e292245dc0b70172295a458cad523762ec2133c26125ba099a455c8d109cd21fe2f78c3c90cb064c455485589c6234a27dc5bb09f51ab621a86ac85c70b8c88448358be239622b4c5e30ad1135e26884d689a70c342694663884a198a0c0c40d03011b1e2f186c69053107c95a41e38e92078a10cc4030431203e02786a290170abc62c46678cce394234ec4070d391f5621889208ad3177c2b44659874e196201cc03919910cbe20f832e8f1717c430d477d880e057a3b2c42f085a2eb23adc42f08622b3a391c42f08622b52380c32713811ace2f786b28df710242038aa08d6710240afc5b302bd1a162f88407041d14261cf85088cf71d744074677860a2b1a32dd0a72111175e3058429202a47f405290688b8708841eb44ff8f024b0c36285d709fd165e18289fa8a1731b45434509880e4ffa276c4230e221d6a273c04f09ae013c26844d79772134e1838b82857313b415c44d1861a0c4c5af4489885247f2228c1d115cd0f5638085e8811f013404792da85973efc16543758d1e165a192c04306490d0e3998f8a864b010418793ae84af095c1a1917306ea167a165d2930ef90b0e7f087d4824b334c33d82e50249016672f82691c99013e02c804f142d0a2e344848683fb0cb470a41b1855e4024601824f119209f20b8c2af18060abc804824d05420c94273413f9222094c09f40ed8bde46ea034c06920a1030e0268383011f1b0c649404f80b2013c21d82af08322d744b4915f0dea1e3c074871f0e46256c8c1828b20c650e436186cd009a0ffc52980110cc6432a027c0590832013c8eb8ccd01da40640478525018610fc6238ffb1fc2327c0b8937712020ffa076c0c3009e170c02c841905960b0c21f8455036203262a88568809f023c02780c90a4a03b453292dc81db023c064852514ca016420c92e9009e0f5402c8451011e032429280c301da134464f8c47245e135c1168765028a233a076c08f0192149402c8c470186122424c804f0a12135c0fe80e1005616344f785b31162397a064c0c3009e016420c843f08aa032412b8375193d032602c8419087e115402780c3011e14e406491c109a219dc268854301da0b0a268c4d309a20072076c3d5270633fc670818281934704244849901da03242a885bb193e230c4324509811e14940618a65245e327a248c60320d10b2e24485dd0cb64e5a136c66d281103b64148fb10bda004c55b40c98b66202a047c04f0192030c02c826d011e018420c8ccd011242d486f909105aa441494c408f819209b4030804f00b21064309939b011e42a4076804105b20b5421e850907f20acc22a83570eaa19cc1c582cb23bd09b606185bb26a9099e69d826d1cb9032613380c380b2013c06486fb0c261244285854b0186316a285c0c909221494291853900b2013c37d861314ca1abc2a58257003a0844a3388930d65142621e8ccd262e0f5422a449180b2013c06486fb0ee2013c06484910d5e142400e8b428a13013c064849100b21abc69d8e95003a08442848685168d142666694728923476c8e7437796b229549d18b4c8193016420c804f01920ddc04b86130a96138c24885370ec626c497444918a96138c4fb8491284e14841c182d919c61b4c284833f188d0dde04b908f007e024c00b806300ce43bc7ec90b7127e4002064c04f0d8233fc061c0590832184c357854b09c60324061850b0f1600a42498893168e007412b806f0872446c1bb8454905317c40098a388df74e1c66680968d672c7446b8ab48d0b526446b8b228cc7436c29d4267891216ec133404f80b2106402792e88c8b088c9bc434b8aa208d416f809081570ac405542df80c6019c94442cd95ae4bac56442c38912167463e87632661042e110810a84cf14d42988763223d097e15286b3053d08ae152829f0ce24292042c0f51b9d013e04285bb0aa2016422882610832184c027854b09de3ec4300906709c61e2c0eb83fd009a329c60186c30cc6431401482d7192e124c1458299007645446558ca119621a2480b404f845602142dd855100b20f0c1e7826104be48bc926940b21be01ac036859f0ec6013c6148e871cba34ec74c91dd094239ea12fd08f0d8200fc90a809100ce)) (q (ReplayFast.packedGroup 6 0xab41ee840714fa295451a8155150d0f869a38a48870b113405e42b385ae245c3b04231885a1be4a41414b80ba02940a58c430c1a1134309877720762f2c2f6842f0efa2ab20a5c05d0bda085c30685a70c3a20bc418883b1f761fe4a2a8231083e31b422686130eee40ec0a58ad514e22ec40bd831b056108c62f6860d0b4e1874418882f1f7651543d888652482052c46a4217814a03fa0a5c42f0d6502ce20f90c0816310bc445405d80ba02c4059810583fe135a059c05d102e234402e81ff016202cc30685ed0b4e14fc30d88311f7e1ec4273830714ce4e8c5cf40b3814a1d12058c14b00ba1f5c02e9241042e4a0429f880f0b4e17b4306861b10661ea47f4911d26b20acc0a48499077602c43b18525207e000472e871b224102c6052821700ba4474225939d031204147f480e11d72033c40785a70a7e052c15984990292490494085ed0c1a186c417881922ee1c642c286031696147c72e8dad040a3e5c02f80b1016619ea10bc05d029617b440785a70a7e183430d88330f5220bc40c9241101e169c213860d03a63fa488e935901c2052411282b304620eec10b4231884e1bbc3b185250a563a4c2ad8603091d085e88e814906b60af422581d322ee155c38c837f070a161443682e70462085a159c0a50c26173438e42178932448472d8ced1c8d052e0a5853f00ba184c3bb935882a301d4152414b91a20174920805d102e17b440785a70a7e183430d88330f5220c43d8805d0296054410b9281150e054c32d83a703560ddc03a83c92561085e20c90c101360acc38a870d05cd05462f6880f0b4e14fc306861b122620c20a5c5ed101e169c29f860d0c3620c43d8882f0fc20174586934b27460f6c1ee81130296028c51a8c1281471064051414b8bda203c2d3853f0c1a186c41887b127462182051c17b077a474a04dc41902f60ef48d0405d8a7e17b437f860d0b4e186c41888330f621f6c40987a907c201743c083e5286e2afc46d81d125de405499084290172044c068809b014626ec571844523720ffc56c83170766102c199833703524da410b870502a2052c3ae8237100a1b0c8f084fc87cb1e0402e83e10bda1bfc2d3853f0c1a186c41887b1105e20647dd8cdb029e33ec1ed80d7161a092437a915f0e32161423e93970a6e13ac2448a9080bb0f8457985ed0a7e1bfc1f087810b4e183430d88330f5220c43d8882f1f76336c67d842b07b6035c58683e500ba4bbc089858919c2233a3c0c3e10dfe184c64585ed0b4e14fc306861b0baf20bc7dd824887c317b437f85a70a7e183430d882f1f760f842eb87710f0218dc46647818ee24c0c31b903b11751bfe05286a28baf17b405280ff0b4e14fc306861b10623efc1f088e50bda169c29f860d0c3620c47df87b1105e20647dd930319b6053c67d83db01ae2c3427386f522be1c642c2847d0a6e4e5c27585d7083647f22ebc6410a7e034c2eb878114cd0f8646883e0877701e41dd44658dea1bfc8af43e188ca338423281d1083202941f082af111a1bd48af837d12b50f862f6880f0b4e14fc306861b10661ea44178fbb10022c2c40785a72606053c5d488d30d7a0f8459248018bda203c2d3853f0c1a186c4188fbf10024bac57048018bda203c2d3853f0c1a186c41987a9105e3eec981814f11620f8440086bd174d1196407843f08ca3edc45285eb0f1d22962f685a70a7e183430d88310f6220bc7dd88a516164c0c66d8a7307b62c32452c5ed0b4e14fc306861b10621ec44178fbb27462292232c5ed101e169c29f860d0c3620c43d8882f1f7623749818cfb08ca2352177c43f05de4fca48ac24b0601244e7df87b110c24bac53e490b9f6a23e61e4878e90c32fd496a8aac84a30c6c22283bf04a10ac67df87b1242d07ee1a28af282f7088420f90c10562111418d81d310da08bc116827902f645dc43081fa84a333dc12e872504a241aa467c3b315b20d145d048bfa1860afa432ca4919f22b820d0c2b503410d4e3f08a34855b10bc0af40d987f20fbc1a9409f855a036404f4443884a110a32dc1531215175e4678a6884ab09544ad45898b4e2c5a273cb5f25862f2a0eec221117e07741aa43d58e0a19621a2c43719b5029605287e314510296027891510ca074427385d7077216cc489860b08524bbc80a91fd056a029422483d50bd20d14737858922bd175e027886503a2175c47c865a922b23e43f18c1a921f4f0c8dd8bf890cb21943f1890f009e0c4c530490f8fc62194273819b03fe013c1898ac290cb23e402787e309ce2dfc54585f126021ec441881ff121e2bb20cdc4070be2183c218819b0c3a083c43294249227139c30988f9191524462f891ba921f183c4ca48f98fc623e4514490b80f20e8c0d548f989ce07fc3f18b010fc6139c48588f90b6617bc8dd8b5d1809242e307804f0fc6242654f84831725240e65b8c3c9203290c67c8adc91fb36a431048f391e6298247dc603265a0faa471c39f19f9233e05c926f1b651f8e27381ff0fc522ae18989d08fc71f8c45589de8fc722ac29f804f09ce183c2f686130c3e233c47d88e32642405428180d1014a1bd43f148cf9156139c9f185ed0a7e183c30f88311f7e013c46748fb8bda183c30f88311f7e233a47bc9fb198e272a471c8310f62238c6638313138d238e4e184e513e5230e29f87809157) (ReplayFast.packedGroup 6 0x20cc41d87a90f0e1fe4284930f0cb62dfc59e822110520d5c1c9859482a3027c225807700ba4e7488e80a5017a169c30681d301da04fc5fc8a83261e2dd4376830d1759048e2e8878c813f01dc09f805d014a027c2d38351024605442768a4282a3169c2f8907f237620ec2368aec82472fe4541819b15c9027e30d8a9a80ef03b4856805380ba30f402e813f01da184c052834f02a205b446585a70bde052c41987a90cb620ec3fc8c6d12e61e1c41788190fc2054c0ec860d06521c6c1d389bb0b02161498a8369035617642a780530cfe01dc8b68123015a1e6c3e78759013e09120b6c05d02a2184c052834f01da04fca18814b105e20c4419883b1f761ec47df87a90ff205b47f4911d234a3ae400a80cf03ba069c2d3860d18da2a2c32d930f12623f3459e8b7f0d861c1426141dda862301c5fc8a8316f24f8418a8c4b0d861c1459b84c3081505460768ce10c2602941a785a701da04fc02e9431029620c441987b10f521e1c12e81511542196c1f28b4f079207720a8c613014a0d3c02e813f01da09740a99431029620cc3c387a9105e1f842d382c50cb61c6c1d3931514a20da40d5869f079208f40a842c580ba04fc0768613014a0d3c12e9431029620c47df8fcd0e0a24c436187b125e6044c62580ad0c1a0b142618908858b169ca18814b10661ea441887b10cb60dda12ed431029620c47df87b10b4e18346038a83261e312c97989311f9a2dd405681130d861c1480d84c3175a0c2c59b41a79542142460e416d8b4e069c1a885751f4e31b457240ed81da02941f086a303b204fc02e816d150e2fa418c8353183505b6351816d0ee2061c27340ed80ba0b141f08817014a1a8c09f805d0b4e03b412e8e7109110f8609f805d014a119427e88d107c103ee0a983a7189603ec0d544fd8ae2142c30685a709fa2f4453b8bd9085a1a1227ec60d09fa0c642ab8353885a20e41a987ee8aaf330c545450b8aae2a6a276c48f0ba246ea232c13f014a017423244e786a238c2232c4650c1a169c47784ed09ce483c27eccc3150513b65e8891114ed139e08c8e711505119627e8a9a87ab1c6c42f435182a6053c57240ed97a22b740768bea834f243c576413f834e33840d3813f0fae0d4402e82c5814a184c05e83d5058a20ec3fc8c8b08ca2fac0588bc488cb18342e586b3085e2e8a1eacbd90b9630721a8c13f102e069a09fc1a719c204fa162c87f029504fe052805d027e30d42738c1a85631c2438782e6827f04fc31b81a6827f069c02e80a5027e0b1415880a500ba069c162813f0a16052a09fc2c510fe052c41987a910623efc4178fbb0b4e183420d825d029e336c1a28cfb07b6035c09f8bc507762d3c177c3c305dd04fe3a885cb0fca04fc5d142c5986e2bfc22f8be6856317bc9f493c308de2faa12ec46515b9069e02e80a50562069c1ea8a9f088a17c461a860d04ba101c0af842f0846430418d81d31786394c1a882c5077e2d3212ecc1b084643043b889a3077a315c35f872504f20974276867524950f5615881a700ba02944688a9f0be2155c0a588310f620f522abc5f1182e2f9c1dc923325aa04642d9842f0f662f043d48848834f0ac402e81a711c22a7c02e80a50c3641fc285c82f1f7616220d3c2b100ba02942858a9b148629dc2378a8b034e29dc2378a8b0ee20d1481d8a6c8a17017405285f10aae186c0a5882f10623eec3d88cf90a15186e60b819b15fd155e2f882b100ba02943b884fd029620c43d88901068a40ec47644fd95fe183c6618be68563017454f9431014a017461a814b0aae13f461e88311f7e1ec449882b1113e2e4a158c31b02f6107c15844fda862029402e84fd186a052c41887b119f22fac7df8bd916f21bec2ab860d02be10bc44f88ed248223ca2abd431014a017427e8c35029620bc7dd8575082a184c64585568b132c04a2a8c1a8aeb2c0ca2a8c1c8aaf052c4178fbb0c1a155c576875b02bd155ea2a83451769142e5ec9455120113f6a18805d014a03fc0a5883107c20c6c1de8a9f082e240a1f0d431014a017407f814b10621ec4a1883e107ab33e45f441dd87aa0772273cb0108de2fa21a8d3450e261aec1a88e0b20b112663019244891f10d438d8c848913172c60344658b962c0a205c0b516e90f969808b9487c32a842e58a76870b0eac8cd4231a0762e9a10bc119276d052e306911280bb052c10b87d700ba113430982310eee0b3681d84d68463017422682170bda02940a580bd0b4e183430e883b0ff220bc3f081d9248208c418684430a162eca10bc14b00ba17b40528217059a0e1430685a70c3a20bc41d8fbb0fc21fe4a2a82311196111433b8ad50dea15d21c2c5ed0b660ee4582860f0862083c2028b98859b10a40e885ed070a18342d3861d105e3eeca2a887d055b0abc22484651119085e0a5805d042e17b42d3860d0c3a20bc7dd945510623efc22686130eee40ec156842f0d662c2a156cce10599052e156814b00ba17b40528a67154a18342d3861d105e3eeca2a8305149207fc53842ad80ba052c05283850c1a41fc41887b1198e0ab41f081ff16bd0f861c2907f10621ec4663819b158d0ab620385ed0559052e02e80a502960e142f685a70c1a18744178fbb28aa20c43d883e103a6112c92083e5268e29c21f2c5a70c1a187441d87f9105e1f8421783091116))) (q (q (ReplayFast.packedGroup 6 0x2b442d28135147a322441d87f9014e4a4456540ed9796059c01640a7864e04d451e402d974e007401680a701da085c20b8ad5140e16cc5e585ef0caa46ec4188bb106360ef465b8a70842f03b45038ad50c2616cc0a18957069e05545d88db10e0a085c2f78bca842f183c30e8cdb10620f6c7df874f179505560a785b309d903b630387130d71029e0298a06805b184c00e84d7101e107c02782bd014e1ddc23c8cbb042e014c2778e85043e395c1108ab1029e38c40c3831b116e14e4076802d07fe399c215837319b639dc135821081db0b241638518814f33849a480a700a628044e984db1389007600e815501da0aec5d344d18f6220c49d342bb9dde2ee2112c419123503b6076801d140e01dc00d94670682184c1a78bcb0bde089453840ed803a05545dc40a793fe01745da401d814e03b400e815517be1e841858b30814f00740534267a3b245da112c14b10621ec47df84d081db00745088225003a05540768053057651945fa880f00a6519413388311f7e1ec453e84d1a5e6312c4988fcd022602b4361870527b10e9627187ac84cf052c83f85ef14fd03b62688fb101d9089600e8a11074a014c00e815503a6184c273801b125e0d3c30685a7044a099a273c05303a62d8c53a85b3261e183427190e517b50e960aa801d074a134640b8a0c874b00740768341057700740aa8bde844b17bc0a588310f623efc112870514fa4bcc625854f1261099e53f930f16dd00de152803724290896a2e8fcd14b1029e1838b6c81472cfc8f2827281373fa422582bb014e3eb48bb401d803a112c7fd809b02aa007409e80a3083e079c76980bd0c1a184c2d282250e263fbc428826715221e2c41788310fc21ec460d8bfd16822c3438d83a484cf423409e810b883e042a112c13d0146107c99a844b0c761ddc8ec80d51fd2117413d831f0e1a2112085c3cd0215028e20f83c109a1026e00e844b1ff6135a00ec4e70aca3fa4070911d003a028c0a28224803b026c2258fb7223a013c8be859509fa4a047f489ef04ce1494406801c83e3074c0f8409b809e074c02984e30136014c22586011695026e051809b0abe419a2b2c4e711a233842c48565060e27f22cbc30714d11626273924f0b12014c2cacfe9223a074c75c81f08b13519c02945658c261624052834f0c1a16942b2458983a6184c2f7892f20ce0d3c9d3883113961ec47df8585989624c405687c68aeb23dc514456593964c3c4fd44e782aa135c02784e700a6287a273c1d30c26139c3bb80d508f21bbc76488548aaf3efc3d8841518964bcc3a8854f815a044c36193d88a1710cc9c844fb8a8613ec64f4309861227ba0afc053014a142c0af860d145d142e05291c282bf101c2f8842f02be1a14274c3a1143113460bd91d2861f0c14533427f860a2e7a0aac30d174e0c3418784d1101e074c2748135089629c42d285f1191220c441d87b10ff24d1ca238315064e02b413f8bad02aa2c7a274c4e700a6220a187c30d19c229c4268880f0b4a107c0e9844b089a184c3bb80d50dde18ec02786ab0be23224418883b0f621fe47d49447062a0c9c08980ad09d20c3c1e08bb0861f0fe420f8cb7061e088459244e9a6b211e45c884e88a13169405e44fd8a7e28a2273c4e30c0e108c0e99345092236e476486c908960b9c5a54489925e02f223fcfbf0bb511e63098a230b9a3aaa236c92f014911961658830881717c483e89cc87eb1c1c3a0885b10ba20647df92a687e33b2436643dd82fa0f721f5c3ed23450fa6008800d031905f61f4817d05890fa625784bb097a35b21f2ce091c02066468c43dd9ad6360a1d2c3dd07490e1e3958000828f00340a342378da21c3c11b432187ea0fe41e3838682570c8409591f4824704640d48123013d0f861de831b28861aa458a868d19890e2e1f88fe88247048c3d24347a68a1c4c6dc8279117d09de1a386c90d9e22641c5870b04ed0d1e3038b110dd60d1c38886f108f108261d6820884f31b24367827886570ee431642ed8bea48ca159c79f0ab90ac63ed83e90552109c1594139888a109c09c876b0dde1ba4195413982721bbc3748763084e180c44d4139888a109c3b682ed0c061d8491c82b0825304a409c80288753154447d43a7884e0fac365832a873b0e843564209876e2cba103c20704121f9a116c22d00510dde2cb8a1e819b108c066436990e6046a1abc357073a27921abc9e70752282a1a9c5f90ad50d46a0d867c848b09e4878416d946605b4105816d048a287c4fd8807060a281a162cf431efe12dc6c2407f884e1b4403f425d855e1104416424582da1dbc11c869708fd085e44189fe82db28cc514816d022a190451b8773276227ea0b6c16d146d001e5328727000d07760c388fe82db05b45194005820e00120b6ca1f02da28a20d3c7050d1506260e88425111905b618989fb02da2864222818913be220c0e9800b05ea272c5089407268d062618989fb0be61d0c508831b01863f5c441416d82da277c441842d062627ec00589cb016e438c88b947b072a1b0c3798a1082db10b42f984090742520c2b287ef0e0a1c1c7dd8a11216628bc7e090e30286272a0a8c53b0f6d04fe1cc809f842e33e2029c0ed19c2017454f815101da04fc052809f00ee017488e8eb9234a112c9ce89ad03123fa400a80bd0b4e1834029842320fe) (ReplayFast.packedGroup 6 0xd540df856c808f3384076813d036a1684009861301c6011c30788b9082e0f2c098856d0e0a169407f811103d6020c45086512619044607685ef118651747ed88750fda187c2a081eb01062a52023c0e301da04f40da85a102be004c0ff8111082e0f2c098856d0e0a16942d780ff0106011a088c0ed0a1228fc57a846103d62bb2071c0ed027a06d40af8013047e038c20b83cb022204c49eb83fb0b4a03fc49780830b5e09445c38b8d14be2dcc9d18435286509462f785f114d1038e07685a50b5e03fc0718b7c847f06d40af801303fe03b455f8417079616942d7813101fe020c560411181da08fc00940e38222020e044808301c609f442380d2836b33840da424f83d603fa0dac1ff002603b40af92d101da04f442c8aaf0c1e06d430e88311f7e093c20988c3261e51743a88a8b0e0a1b0c8c3945127b1093e307861d10623efc3d88a5d27463f345bf87050aad08fe1e58417063604a49eb41b595264c3c5c241679f9a517451d415f889a22e209ac8e728462b0a009c0ed0026059c11f401381da057c1e581ff017a08fc2d280ed026a0f2c05e860d07820e4c1278013062a06d4a0e40138c1a004c526424f87962aba11fc0ed02be0f2c45c41b5886a057410b85d12849004e306801308625094107815d036907060ae87d4836b1014587412986364aec0d0812882bf03b47e581ff01da06d40af8167027a4d1438981c106aa0fa4969415f836a16840ff80ed027a16f42e481c101fe1abc0af860d042218744178fbb157642cc59d41b581da4a44076831b257611042d081ff036a105c1f081a10dca04a40e09133276a17243868df30542224c5a3827320aa41da0dac6130eee352473b8aaf0506004c5a080f5260d06860eb81a082bf393c139806f031a44ec008920a81f706d488e40ed8652006c07d824f01da023c17a40ed844e03ec40780ed047e093c670815f274e20bc41d8fbb0ff2094412c90b31431096638089d6849f0ca400d903b01f60a3c07d832900363ed42f588f8844f03ec194801b00a6184c11382f50bd60a3465d42278652006c3098227191608fe07d83291216006a113c27f01f507ee49786a282ab183405e40fd950203f45b840fb81f6338437f85a500a6057c37f860d0c3a20c43d8857481f703ec194903b003503ee194801b0c2603ec0aa827703f61dda0aac5a50af903ee30982590eee108c6dc8329003611d430982590eee4d14361804d0d92108c6dc8713047e0ca400d84490c0203b40c391a904de138c37a915f10ae1bf419f93310a5e093c13e850d01f605141138155009509be194801b08920f5c24c83f9165a03ea12cd0ad0652006c87e823f0c02493c12c8caf09c61bd48af8ec91d4a1bf49e591d927021ca474486d90d363a8c13791551cbd096692790ad047e0ca400d86130b9a138c8af85430a224f2c8ec86d8847f0ca400d861304ee1ddc194801b03f743f47da8449125e1bd48af83fd21360bea0efc92f01fd0586271859282bf17c42f689c882ab010ca1640fd882217c40ef40fb87f20c7c15082fa81db0ca40ff801a814f42cc0ae8fbb105e49f49d385d10c2e123a00dc01d00ba029c07690ad01ee006c07d882f1f76411c4ef40fb84b24e9a00dc0a701da017407b801d003633844ef90471f7620bc07d93a70bde102a07dd0471f7620bc9d385ef047d03b602e80a701ee00742d3841701f610dc0a783450ba2321438c80fd08720c6c1de80ed276a058495740fd81f60d142f885ef215a33840aa8a8881f742b407e85ef029603ec18d841710620ef465b80531f7e057c83e8a4882c31c3415f415f94920c6c2f790e10e0a517456340fb82be014c83e85ef029620cc3d488310f62169c57480fb1491057e6708ac70bde052c4188fbf0f62292444f88c681fb42b458540a780ba18342b980f7003a03f40af8161143e10bc67089cb146e470c053416183f605841638345033617bc55642c7885e0aec0a58a49058e2c2a0fdc16110b207ea128c9d92166284a0afc0f701fa0b246708a1f13964d14365934902be094418442c981fa09fe9a4805282c33ec402940fd80ba03dc00e80fd06ee33840b082578bde09fc42c4161868a045a07ecce100ba03dc07e816108460ddc1a3805282c30ddc1a285f1061e055454040fd803a045c07b40ed822610dc3068573068a053c2e88fc5190a0e4c38c921f153a41aa02ec0ed01fa058488284ef00ba28ba0b0c0ed01fa30d400d80fe81fb03b407e84ef220a1f8a07ec0ed220a058407680f7003a029467082570bde24bc27d9365014a180402785a10696036c46b8c4d19064e2407e4257814a006c6708551009e24bc27d92ab0792095c11f86af26ca2434782423f8be2165a0b0c0ed01ee00740b081eb079610fc3728fb715ca2adc412823e82c303b400e804f059242b456380a513be2c2c52493110f62058441890d915f50b264ab80a4858f107c20488311076241416540a78d0a0e4c05342bb8bde17c4525426ba1763e9a08bc67715e503de0168ba6814f107c232864e805b00b4882801d005a029c56a860f0bde063c0198939177229c42188409022e3eec7d381f5000a1ec43dc87f1106221dc07b867c800b015400281de81db203c26b40a7805a441400e802d01da029c5e5802d026a2ee45e38a71073a4a445d8421782ba123a053cacd15ae)) (q (ReplayFast.packedGroup 6 0x1de0c7807682cf075412e40f983a603e20b2c0f7174905760c7822680370ca400d405d86520172029c18f00a504461c0875e81770bdc0b8404b87f20df201bc0370176012c96f815d00262b1c307811107c620c43d888eb14d216fc5b7411181762e4c0b3824f02ce04440b480bb002605942e485430b622e7a0b2cb650b962e32088c1eb01762e640b485f10c02012c05d8013116a20c47df848524b22e7a05dc1650c1e02ec08881b502ba4c44986930f0a7e1ebc7dd85a501fe327c0a4817303e610d460241b5822217c405d816709f62e4407f80ad09a251620b3c60102cd04460b2860f00964b7c08881b502d304443a4804b25be004c0b48a7c836b230c54f411180964b7c0ae8aac817705943078111261a4c3c05d8c2882d3172c127411180964b7c54b81690bde012c0b2860f25be004c0888a7c82d3012c0b492df155a0f3c67341118a8204420b4c15d00964b7c0098a7d14aa2ab454b85ef07621a8438388270b5e49520b2c04b25be00dc0b2815d14922c2c91584610d860e945804167890a012a0b2c04b25be00dc0ae82bb14922bec585854111fa11842d1824f1601057e497854a82bb23440254111a4ee187a070c1132379012e070804b1705038607081110b4a372c05e4111822214fc05c84ff01c2012c095cfaf184d044608880e1002600dc0258faf27862bb45ec8c1d0c1e1f02090c60d0c1e2bba08bc6c5184d012e025811681f7100c051c5ed0145012e07d804b0c1e17b429f81210c3d045e0258111172503ee0ae804b8096372c070404b817a03ec02580e10026045c2f684050862183409b812b17ea04ee306813a825710c4961812b10ea16843f6864e822f03ec0258111006e184c3208777022d012e07d8111006e057c0b2804b0ea621020b2c305159d057e07d88b88147169421880a282771694739412ba5861b14435901f1f760e4c135411791d23af2088c0e103a224bc095811701c2004c05e81111fca04dc60a918718ea0e92088c12b017a038401b813724fa14e4088412b905e3eec08b80370c2604ac6458248825720bc7dd811701c200dc24a8248822f0c4c095861302761ddc18681170ea640ec5b0413b81c20c4c0958121006e1d24186813a824310c441d87f90241057601b8ac6827704dc0e8892f017a169430986210a7204446458bca8223074476484e308520a2424a8db90f2d03ee7d780e181f6038401b811101f6038401b8b8315e6183c0f58d671841038609584e501c104ae01b812786262b1a090d45f022f004c5b640fd82ca04aa070c0e101ae004c08b860f086207d47dd87ef062603f208bc037062628ea07ed45f14b1038601b80e101f603f4088cb8315e6183c428930c81fb03845c180fb01c203f4307930f261a150460a88470a1103f6070803715e503ee54880e181be00dc18984e5158d037e1898a6681bb10d4859839b03e6305c0a485bd0aa215ac547859a817716942d781eb1859028e3078e7281370e540e0404b860a03da01bc0130c2600dc08292df0e2e3fa406980dd0146012c61480ba809704ec044804b0136138205dc037020a4b7c38b8ccd0176184c00980d31fd2037405185a51d250376082803725be034c30980fb0b92152ca0540a381ce0384131854b0a46022426f804b0137072414c856d24ae012a01bc44b03a6004c30080df07163f249e888571d921c5c04d82f10276333c1ff8453006e15b40e48c75007e4d0201bc0df03a63b249e88ccf0896004c7e4860110ae0bc404d83ff08a61c5c09d9281003a3fa42718ccd0176183488e838b0b06168407d85c90e7a028c8bb852f23b2037429c900b103a00dc139883304221862051c60d0c02004c292909908ba08ac96092030cda028c3618b431c96210c0fe8b490e96293a06fd3d109ad037638c8601029205ac2c091d90a9a1bdc2b7403181ba111c0e992ef0c16049c21491fd056a00c41ff40dd83ca323c0b180df02d102ee05e838b01fd01561e392f6806716941cd83d4805b07542aa8856802700cc06e83290026007402a802d060a2bcc194801300ba007405d805505764e9c4188fbf01da04f40888db10e0a059c07e8a4a82230ca4009801d00aa292406e841103960ca407683cb082e004c02e801d0176015415d93a7106200b41558b0b0e8e32dc2858ae881fb0ca4009805d0242037602a83290026007456340bb86520154009801d005a42b408b40558652004c02e85a500a900ce01980ec80ab03b401980bb01ba0154194801304ae00b206ec329002601742d2832901da4b7c02a801300ba15cc05d85ef0be248c408840bb8652004c9b2802c80ab0ca4009805d0176169402a40bb865203b401990ad2522004c016805d0ae617c40718305014e296a02ac32901da00cc8569291002600b421b805d0c1a15cc0c788530c3a509406e882f106205747dd87b102be0c1454080fd28b202ec02a415f81da00cc9488a5b0652004c02e802d086e17c4a12815d16f504c61bd9302824318346b341119512029c55340058f620012071ca81014e2a3202ac1f503e6015408381210f361d644ae815d12f100167dd8747039a07d410380048027004c07692d11171020e0ae83a10fa9004e38980ed027a004c1e6835919364a3406c83f3063e0c7411482a104fa0bfa023c8e51601004e0768013008e04f49a28713248e) (q (ReplayFast.packedGroup 6 0x8a047c42903a20ab2027c00900963ec42148db903a2006c01b89f313b20c1c4ff81fb0036029c23a8a128013006c047804f014a02f42d28403001229240518a9e8013139464480091601013e04783ad00360ca404d804f006e031c18689c501bb2d7409d40c7806e1394455409b8036012c0478403017a18342d280c7089203740718427055e1b547f78db914921bac38482a102fa026c10680d7158a2a1a071c0370626270a06ec5f109ca0c4c64488310f62078405680dd084e05d206ec03713a1031e457872303a9023e00d808f014a02f42d281210096180c071885124fa20bc41888331f761ec43c381310272031c00d85f126b616fc0898aed01ba2fe2098c9c70b7e286a052c0a5009e00da047c01b011e013c057c037143d023e00d80bd0b4a0484047804b09c6457c37a82b701c63fbc057820d10c61a643f694630a721882071c03713e64c3c4e340af8dea0adc8af87191fde04e4382820d0e82332c1cd83b11665023e00d808f009e00dc4f989d9138e27fc3078656811f006c05e804b015e04e404785f1018f038c51f40af806e27cc4ec89c7026227fa047d3a7105e3eec00d82488097023c2f7804b0b664bac43a87ed0c3a02bc0e88053003624bc0aa408f8362023c225804b076602bc00d8613017a18ec38c80530c12074442b854d089600b40d1927d0a72425406380c103e24a1c143408f8096006c04780bd08de09fa0d8c0af0096255c02941a38c1a16cc029818f0c2620bc41988190f521e1c2c0881b0e82052438282870ada031c5c885cc82b3006c45c40af809602bc029801b0c26172c5c0845f0d6e1c640ac81b5085618ea0acca8d28ce28fa057c01b015e02f4025808f0756063c02983290036184c2e9813b925e0f4c65140af84e6012a047c01b184d012e047804b0b96203a047c04b146e02bc92080af02b2023c0d1801b009e02f4047840303e62f2a057c08f0806006c02780bd015e04ec0fe8fb103624fa20fec403057606c6802817c8277006c02780bd080604ec2188b0a815f02bc2f681a306ca21020d1c5f1061a29ca057c403027607cc2188ad6811f006c04788b91775023e00d8077009e02f42d2832926ca2bd4225808f1f92089c0d18bfe811f006c2d2936515ea112c0e993a710621ec441788190c1a184c10c8a9303c216fc0568c1d0c0218ec42b87190a9a1ddc84a85810292224203bd3c306ca2162025c03704d6095c0e885cb08da1a8a019c43f01d21bc412a401b8066006c92080330036013c20c915f0dea02bc4ad808f00962232019c07700364f8c01981fd083605c40d885ef0026006c57085b30c1e19548dd882f10662f547dd87a905de2cc41dd814f16ba03fa0fec03302e2077e0098ae114fa07f45b641b180262fd20b8c037002628420a5cfed000100ce019807783fe006a019c1b102e200cc00d80af00ed00ce01981710036052c07f81df0c1e457c5ae871906e2232a0efc2831615052e03b860903a2006c2d381df0296188486c85ef0a7230cc5c886f510ae031c39c41df84fe053c2d3860d0836006c4178833047e3eec3d482ef0d7a0a0c5ac403382e208445c0803282e3006c9f181df101e05c4137801b087e237c4c9878e83bf077c01b80a504a203fa0efc1711f6205c40e881df04a300dc137417180364f8c0b841b18ee21074936801a82e3006c0d89431051202940b880ff0c1a187c41887b104b2106412890030b7e28aa144c01b006e1064a18880f274e20c414487b1200616fc61e42898b962ab20d8c01b015e096400d80af006d008ea0a824b004503a6157841920364b6c3a640af855e106421f896922be1bd4074895b19c606c4596834d20de1b4c057427f8b962c2a13bc013006e0c1c4f8401b91a2006a019c45f1491006e01980770036074c0ef801b003a172c01980770036074c0ef803300ee006c1a0801d04e73abc556401b84e603dc019818f00362fd42f7846315c109ce139803304ee013c07f8eaf00ee2ab45e58b0b086e307c1d9811321a109ce019827304fe0a0e0e880770b9607ea13fcb9f060e2f2a139c03304222e04533830714e108465cf8aad161607f630784828067084402780ff006607f400e826f8b9628da019c1fd003a3f2466680ff006607f4108801d0f42333407f85cb06162d620fec21104de013c13981fd01ed09ce137801b04e617bc508840f13be235c82393650a7205c43de85a108fd09ce51b826fa5be0844137827301ee09de02785cb01fd09ce137821104ee013c07f8273149109de1378211009e03fc13985ef0b964e9c570883107964cda139c5ef04b909be5e58211009e03fc5568b0b0be209762d293648423084440b821104ba0072108c03704d608441378a068423074401b801313aa27842e581fb042109be01b801304ae284497587bb208d09ae01b80131422097601b825984ae27ec9fc89ca84af00dc51b42518b962732127c04b099908fe41788311f761ec48598a8726222dea115c691071908a69f78b7e844f074c212939d026620841614211814a2772103d2cf25dd03ee07d8a2883fb280c2e58a0883eb006c00e89d483e710bc09d41d5881a17c409d417d8c1e10c40be4005800a1fc20e0cbdf064e2f52019cbcb00662ec20dad45f1fa64baa0bec3ad26d504a61e0812882e313f40b641698b4205f2016c6010059) (ReplayFast.packedGroup 6 0x1054227842f174e0c4c18a8b6d1faa2cc2054c0c724ba031c3b98bdf02362b8498b8bd5085a047c1e9855103a617e42f485b914220ee4225911d1fd24e740bb80a9005208d40c5825b08d629f4382869c823f047c063411b8256046c063812124ba2fba090c61102562f7c0908a7d018e06d43de87b1268e2fa4841812114fa1ef43d8934717d2151406341b5a65608c20d8c115018d0026004820882db00240b641a3801252420d0c0090429066e004877a82fb00248164175801240c20b8c009205d05be0048c4482d300242db416780122a120aec009187d05660048b0682ab0024519414b80122e6a09dc00916a904e60048bc8826f002461c41338012303a098c009186104ae0048bf30ee604ac08a8b6c825740ec1838ba6823f17e408f92e28253104422d412180122fcc9308bdf025210a43c98120825300245f9926117be2fd420481291422046c1dc92ad19ea2fbc3f990890f523fdc5ea814d22f604aa094c12900062fba094c00917e617fc094412b8a8e2f8a094c5c10c62047e0048bf30252047c570844d0235047e0048bf3023e04a63b98bde823f07fc090411b80122f7c2188bf30ede2fd4204811b07724ab433e8bef0fde1fc43f985b90bf2191c7dd87a914fa07440038bd5029a07bc8bd80d701b62f8c5d385470dea047a08dc00917be2fcc3b78bf51422023c53e831316da0c54598811b1faa04861868ba6823700245ef8bf317aa07041ce87f10c8e2fba03bc14b00ed042e2e2856c81fb35240c88e128143028480040fb855e2ae47f940f78766048a076c067092d0396294858681c7002461140dd80122aa2063c00917e50306712864d000102be88e871b175d001621885f7080e427c3ea80050fdd029e004918a814b112437a827d2635028e05183430e663cac39a8f9881471c1439687331f1a1cec79640779d4e01dc758408f8006372c35140778e620002027c3dd02d2013c16284b31e9d013e25f944880631094454853b05a9008e004927080073384001401d80124a7a001c031110a413400e80231f5e04dc37a87e50c820b840ec818f1d6e3834001879b109618e2011d2df0046413403b808f00ee008c0278af2811f013c093407783fe0072027ce711195008e0188fc9003a008c03b85c7209a26640278313158e2e4c2f9874280ef00c400e81370b8e03f482681e725f226645c183ed07de01dc1888b40809f079c1f792f901fa11040f2804f0ec62362011c12b00623ebc00e857300460c4c5cf40558882092c02a8321084101de220824b078e071c1c48623039203043b182e30605008e0e88425046604cc4468019004500c696f80090062046c00e81d117ba1ddc3eb844915be0c4c5b582af167204e418b8bd30ef632f2018d2df00621d24645801c8063002400e807707ce00c45ce407780ee00247d78b9c80ef002403b808f182239c4584408f803a0624103915e80ef007409c8c8a80bb002419e405380120da2027d2f903ce04dc07e80c102de070c03283ea803b4b7c00e404b8012046a00ed04d09ad006e22886a28027109c95c40098036002400980ed003a1124993802d055e40ec37a90430676042c01bc6f508924d42016c41f07820684094831b23a64aec116402384fa00b2004c0090037056400e4009803a00240258053003600dc50893d103bd006e029804b0c0e007401180090036203c53e85a509ca3224570883b0ff2013c0e04053803a1254025c023003a002400d8053014a02f43068be9142217b429f80370c3e20c43d89347011e29f2016d15f0dea093a011c01b00122f7a00ec00901ee0c34004801b003a05745ef401d801203dc00e801b0c26017402585f1004601dc3bb8171005a32ec9d388310f623efc2c2906680ef008c004801d003601dc0fa8ad9269200da03bc05d009617c4004825d01ed0176004801b00ba203c01b8a0c8097008c00d8a9100123ec40b8402d944201dc12e8af48047002400e80f704ee203c00d88510bae49f2004c00903a6012c00d80230146014c0538489005a3abc06f40a78012006c01180a300a6074c244801b1d5e2a42016c02d00a5028e004804b014e02bc01680a2815f029c051801b014a02f405380230096180c00480af0a7e229c09c92410eca0752057c01b014a02f4194927d061a20c441d87b10ff220e4057804f180a4d1c54340af94e24d1c5e1404f855e4d3c213844b03a63fa40b3906d01ca013a053c0090096006c05380af005b3fbc38484271b72112c0e9802d20ce11dc0f8845d111e0a1c0389330814f006c05280bd0046214493e88310f622a442df8c1a809f19843b082db27cd008e00487d7009500260258009009e008c053801b031e0ecc029832914923abc05e880f01ba2af2053c053003611bc444819b017a1fdc3f690d909f62a5a011c01b0045013e00480530036013c0538a3f1d5e152405e854109f62baa053c60f1986006c548404f8096006c004802380a63ec424a84d68013002402780231f62028e01b809b862627ea011c04f0036029405e8023006e03ec45540238036029405e85a50c1a013c1d684030096002411b809b13be2c042f6820f062a21f42168abb11960f1c011409b814e04e4465404f803602bc0258009009e026c00d8af28137006c05280bd10a249f441780a71f760484995808f003604e45d5407f80fe))))) (q (q (q (ReplayFast.packedGroup 6 0x57406e802300ba031c08c804900ea01e407c814f223a056207cc0231c4101e602e812c80eb0ecc063404980f201d406e805d018e008c1d9807b00ba031c08c8e03009201147348e491b5602d4676407980ba031c1d980dd00ba031c08c818f02ba008c7018d3500821b7c710814f1286056203ac0dd00ba031c08c818f004609841d7807902c9008e01180e3078a0554029c04b0ee201d2011c44d01f2055402e80c700a6056423780bd14ca1bd4011405380a6447207cc3c701630c5409d4053889a0e4c0a4805302aa05cc1e0816b017a031c0ac84030cd5014e1b7814907260174063840300a605fc5328159086233d43f78fbb03de1bd40d04053809611343bb805d018e100c0a480bd08de16b40ac805301ba04641c287a70f521ec43f981db016202d409c80f90295014e226805280eb05bc0c4924f00e9062621c816f1702037420d845503462e0406e881702b211341e1813b032a06220d1c439206e2e0406e40e181c21dda0cac19500ba031c08c93b301b9065602e80c7023203743028113233e1dda0c4c05d018e0ebc03c818f04c206240d681a50b4216b40a4814d03c6197c099418980ba031c383840f0f4a1e9c7dd87db1f7e0cdc0ca8827062e173c0c4932b0271068606d8138833f0a74357419d8aba49920cac07503420ce20c0c68322dd05ee2dc859882eb02e411480b5151505c69c691f082cf17e483441418b72387c086928881d703ac0e98167092213ac0b881750282179a0bac0eb25de059a0b8c0eb02ce10a4138416781d6205c00e40eba62e0374769946702da04fc0b380eb0e061ecc3ee87070301059e769946702da03ac09f8b8102cd04fe02e80c6817302dc05c8a6681d705bc7f4812b01d6008c07141378bba18ba091c357072e283207bc4f11e31033606688430a26263206cce2d1a82064470640d587ca03540c8819f1c51035669e81951a4d033642180cd0966126c6bb40cd9ada129c79c409f8bbe18ba002c0cd018e01fc60d813701aa2fec0a49261153e082c61e85f702ea00140b6809f180a04fc2d09264813f01fc60d813701aa2fec0a49261153e40d438c800502da066c61a83b30b5a027a06ac13700fe306c9308a9f206a1c641058c3d000a05b458080cd018e1c0c3d787e1130230140cd8c350c22053c07b40cd80fe306c09b80cd01e62f0a066c07f1836105c21f81750616115c1e48b4c80ff219c09b806b153e11243588c3d081201fc61a800502da4ab40ff8b0080ff01ac54f800502da04dc0668b01061a2f0c22486b1077230f433e87ef0fc22d748af8c050e3205344c0807f034e031a066c1d10aa217fc2f485b90896461428f8fc280d70334035813702e24972066c06b000a05b409b83b90c8e1fc433e8c6d16024c5c602406b81aa30d4002816d019a2c0422581370b5a0ee420381710ede2e042fb80c706262e4c035876d0e324b3438280d9180a4f2c8ec842d2906054c36b8ddf0fe6450c05687a90226130c1dd8b4c81b3074c17a886680d700140b68c3502e20c4c5c98b81018e0334580844b03a61d8c06c814902a607e460282f520e60e441df806b20ad0366002816d077230d40b8831317262e0406380cd1602074c2d691430226000438d8c0502f60bd43828bc3085e1a7206acc35000a05b40668b010896074c2d683b9089a035462b86930e32048c04f80c7211a30f48a192cd0626044c3828b9302f6107c35594030b860362091c0cd160200140b68c570e32035409b85f90896074c2d683b90292054c0fc8c050a5617a42aa8123047230f45c092cd018e1c140bd8145050d048e1898b92819b00140b68407255900160d181b1186a04dc0ce80c71fa2306c0da8123026e06740638fd1153e063c7e48445160203343088005187906d61d083b7180a2d34189830d17263f545e141b1826e06740638fd10dca048a0cec3290339068e3bf8136833b04dc0ce85f902ea4b8a0cec0c7026e06747e48b010862023c54f8b21061a30f44038bc2833b11340478123980a2a7c09b92671836048c58081ff10cd048e60d840707424ffc3f88137073a02f4323817080fb056403e85c713bd01f62d085f70e92101c0ac81231fce48cc6ef869d089e031c38287f10fea1ec440885c525e62bec0898515015a1b0c58080a709ee13d42618abb293201f2091c159085a1c8c5748b81018e16e42e28afb02462c042308ac71faa0bd4a4c87688247056481d862b09c6457c37a852f0e4a49fc64a409f8246173c04f417b82f6500c05940f78b5a03da0cdc773211101fe204867d0faa01fc3f84177882e49ca0b4cbbd061a3052084c5f9021105967018d3527d64fea095c771009504862fd92c0814f23c4580407f8b9e4a6a004c05d01c604ac1c98009003a0c34090807f014d04ae02e819a82430eb40b2411f8d5e068c75a411b8a3617a2082c4b50ff6208c0b440c7818e046c570807517ea02a489f8bde8153031c08d8ae100ea2fd422583df06262db203ac07514fa046c57080c708960db41b5810480eb01d45ef80a917d211840d88b6c815306740634075882a047c50880a917de16b422683b902422f541e981c1085a054c38d87f311c6086c3d4823d0d3e06ac03a8275054a2cc2090c11f1422046c570911d029204843f887f30f621ea41dc80c7268e45ec5f490f317c5048608f8a110772) (ReplayFast.packedGroup 6 0x16a400e416b895a00720b4c4ab0039059e254801c82cb129c00e4161894a00720aec4a300390566250801c82ab127c00e414b893a00720a3c49b00390506260801c827f12fc00e413b8976007209cc6a10039029600780a481d3180c074413580ae06043e9884d05d61a0c43440bb889202ea099c3b507560e7c593412386ae048c4f440198032051a013c0270dbd04c6257801c825b3ec40b6412b818e38145c141298afa02f497080fe818303044cd411f855e106421d83fe823b22bc548407b80f60072053c641026a029c6d9409b8136287a08cc2d10db503e634780e581ca125a075c31506162ee2025c1c3009503a6384913c809f013c270801c81c70a6c35740e18bfa0022055c5e30ab202ac01440cd80ce146c0b38496819300742408e84816b155432940af99f204645db406b89ba00b6066801d805a3054004811d0012082c03580e3016a032400480af152e03ac206870319f204641d985d50bea076c61580ad02522e3420c80f9177e10ec157901b07060b541098e0b062e0ccc3ec87df003a1eac60080e101d241840a040f980d603240578a9701d61c0c67c85f518560ecc08c80b5001210dc8688c2f0ee616e464340eb81c602bc54b80c917ca312c9d18be1015a02ce82f800880d702cc00480e3015e2a5c064820b144e41e44fa8419206a1c6421f877302da01ac22b8393259a168464340e3a49e00243b9820b180202d4059925d03ba03fa05ac0090166276c06480af152e02d457e870302ee2b6a05ac0090eea02d48468ada816b00243ba80b313b603240578a97081a33e408c85f503b62bdc0fb80b51581032646880090ee6038c57d80dd01921ebc7dd903b01fe4aa45de40e3823a0022064c0090ee60322070c0b3015e2a5c5138c2f0b5a23240a4814f17f62bf206ed25d00110326004807901671dfc0589263023d02c63b98008815f02a40168c14815349840044089906a3a5a016c02d089a05a202ec5c702d900b601682bd1fe100de9788008805b2e2c0ff800908920f7c0168a97011e2bec6198a2500ba00142f98743006e02a202ec44d011e28940e88c1f02260cac244402d83fe2bec004844907be11342188089017a00b46198b2117c500b620f9327005a1ef48018c32805b10c462e910d2166035c600805d005a202c4f54089801211241ef80af01121fc43d88647268e02c2044c40719ea0c9c1c98088816350d422483df055e30ac2fd86f522be325438f880902c102be0048431089a457c5ae871918022f5c19390e30fde1fc43f0864717ca30ac4c081eb144d02261978c0080ff0efc1004079a09205b2035ca0f0e0e289a02ec3b700ba30042209327005a289460082f503a22a5c035909f0fde3eec14086c318ba4d143f88c0105ea074454b8c2d0c8e30ca035cc0105ea074454b840705021b0c2209327005a0abc059841f13b60ed422787f1268a400c57e4053816e01aa025c0d502d901261d18bcc806f0024218844d07723b3487180bd152e17fc0a185b9019100ce308814f0b5a0ecc1fa4023855e00da00ec435039a1f9c1548c188013008c099800902aa01240ac814d086a073400e813f07320c64025843f0ee205bc3a3840f00661f9c17482a9183204e2019c13f001205540258023026600743b8816f081e1c1c01980dd07320c643ec886b066e209c070807880670024025801d027e00cc0aa4049809600240aa813f003a205c06e80338232008c099839906321dc41b1816e803b00cc09c813f01c6008c099842d0012055444587ef0fc200740ac934d13010076071800902aa04fc0118133085a222c3f787e1063228d400e4033861a038a00ec0eb02b9002609f804902ba000c06e802302660024071839d02b200cc3f787e1015d0026004812b02dd0026024815d004604cc38d800301ba103418c800907261d243838feb003a21ac43883cf0fc21f743c3813b1f9e0cd439f815904d24b5c88e404980a64b7c03f816f0012014c1e580c701ba3fac43a87892746012203fc12b00a700241c980230266038c216808f01ba438c024c1eb00090026024801d00ba023c0718009018e03740e58023026610b4871807f0c0e008c09988390fe2100c18c8749085a3294189814b02fa0ac2024c43f0ac203740e58ce702de17dc20a8747004604cc0258ffb018e0c647f5870710e221d443b87dd0f124b1c02482130afa33340ac84352602312c3f5814b015a0aa48a54049887e158406e8ce702de3fec0638feb10d61f8401181330092014c219813880a7008c099871b06321c1c1cd8363259a0d9c08985a12175012601181330e3610fc2b080dd19ce05bc7da80c706321c1c1cd8fcf06c64b340ac81130b4216a40e4813101120d22019c0230266038c02e8839018d008e01980e300ba008c025804902b210c4063840300a6057418686110272002444487d50fde05247dd80b100ab443406b805480a7504c011c04902b200cc071843100ba031c011815508de0eac05e8ca300a6037400e932101f2182c83440f989d605e4363405385da24bc03f403380a60554019899301b900ce019805302aa012c024815900ba031c3b8816f1fd621ac7dd941326060572019c04b00ba031c09c877102de3fac38388751fb61e240a585bf18960014056803280f317cc00240499f920554029801d1f92055498b87d7031e)) (q (ReplayFast.packedGroup 6 0x476438d81be828b04a400186710412392c14e866f04c244040bb8d691e92385c0a28e3c82ef04a423e80030b4219c41048e4b0cda19bc352863f04c208040bb8f8903c6051470e4177841219c414e81e51c9619741308176840304a4001867104120a74725866d0cde361c6c58d2105820cc4018821e825319c4104829d03ca392c149866d0d4a197413082010252361c0bbc6650f96200c23d803180620022094c201025200747808f810cca1f0c3e78cd51f0614b46f881cf0d0e3e143b18176840304a47a28d691dea19943e187cf19aa3d1c29680f51bcd04a60948f411ad205a479a4129825200740ac8f5c825335cc0a58d828007002409486710412392c130829d03ca1a9433681f90cca1f0c3e78293000633746b48ef51e6a335442781911bce14ac2ae40038ce208247258261053a0794352866d03f219943e588030cba000c23d41f9842a3d120ddcef502b23bea0c8c1f91e8d04a62b18129041232b2094c29d0d4a04a20bcc5270ab905160c881ba816b343c6ae8d4f291a35d2018c5f90d4a000c0188293016a132c0bc40b58d4a0a7400181450d4a000c01884ef052619bc18084d7016a09b20bcc52d0a1e488c2c780cb0b2241dc28084d7102a09b20a2c1d10bfe18bc094c0cb0d8100c614e82090cde1a941e7803104da498427780b5a2ce11ac437403189de05b4336926101a601eca2040038ce2082472586a502f213bc149829d0cda19bc130821509ee083c018866527b6034c3e185ff0f9e11ac094800302da01ec0b98d731ab6360c674820124d6134a018c5f904c21a94104829d052619c472582bd0ffe1f0c3e7866d09de085427b820f192619bc0189167084a0b5c930944f011e05b410c83d308d6110c1ad812902e6084c6b98f5d042214ac9bb855d1c7e064470d40318d4a082414e86710cda085427b820f0cde051441f8031017e02d20a2c2610d4a082414e82930ce2392c15e87ff0f861f3c33684ef042a13dc107866f028a4b2c1134145a79a49d47d981451151089e1138d731ab6052c8498d8306b6171c1e9422789de00740ac8f5d0b8e01ec0b64219843235cc6ad91f91b1108660ac81f919aa3bea10acf6102b2361a109c1592126356a108cdeb04823bea107cd0102b236fa106cd3b02b23a1a0f3c1e71af2052c6c9420b9db605646a942098d4a08240c4c1890009059669b81651cf10826004866d0a720482103c4870d12356c0ac8ef4840b03e431581ac8403074415941ff9a6e05f469f41fd9a6a39b40bf8e6883f705fc73f41f982b205fc7b141f7995e329c00e81c2836b06d47b28d8b02b23d220facd491d0a07ce0ac8e9083e3367c7bb81591ead079e00e81591ed507967259227007a35a20dac1b51e7a05946b741b582fe06d208bcb83022e00120d8c1b11a75078e7c08f611b22390a0bbc1771ea63e1c0bf8d9882ef078c7a681771ae1078e098801d1b1d070e69f81c31a7907867428e9f028e3a420efce851d6a05f474f41dd94de456c66240f981f2077473f81471d1507760be81611cf107560b981ab80f606aa07cce871cf6055474a40cb80da03e204dc16d0012032c496809a83931dbc2a285fb21e209e496040cb80121dcc03c409b82da026c4ef93d103a9026e51b81dd139607440b6809b03aa0724065842519960fc47f941dd943e10c45908313018e27ec20f81d503920d4403f84e883b7371c6e281591a0d07564418a1e839b25f49f241cb80f635220e4c9ef062a287a080ce6d020234d2024c12300922ccc1cc8b2880930e5c02441c79b3606546b841c3832a34da0e0cd39029634da001c0030d4506fe7a58f6702b236320d8ce95034239ea0adc15b036106d66be81471b1506c669b8d3f02aa34e20d3c5c70011058e87787a30a610456004811503fe135c0758ed3223a058c7e492811fd209ec0438223054622b422585e10a8e149413386a681d722f40754115801207fc08a8469034e2d7c1888b22834f0c1c1858b18822b045400441a392760c541888b8282b7056c73f81591d15056e0b581a11cf103de26280f71e2e15ec79340f78aee03da0abcd351cde0664710410b8b5a0eea082c4df0359029e09c8b52813b01640048773037e016e932800880b3068c04e805b00b200240d981bf034a32c475080a702de2c12053c5f927a644a204ec009037e027426490d4813f034c053409d801206fc4d9805b801206cc0df81b90d5e133c26a81370b3202f40609139021501660828109011e00240df805b035a0164033914913ee309404f80a10a65016e08486ae80b3041408481b3037e06b41c78001017a069c0da852300b215e40ca8e2280b3019c049802b071e000443c8e291ba6397c02c8daf02ae056c04e82050c7a016a0d6c1ad1d163a840a58e7e820b042435781bf036204240df86af03823a8473f8131020a3a520e0c109037e1abc08281b5836a05f40ca8e92836b39f409d8e7a820b063c0dc81bf0ae6041400481b30c524f4a082cc97194e32c40828cae83633aac74281951d6906b60d68167032a39e20d6ce8902aa39f20d3cea10af238aa084c1090011069609c8aba81d703ac5a041a38366447202cc879284e016200ec4b70039068625c801c832b12d400e41898a7a00720c0c5b5003905fe259801c82fb12c400e417988e200720bbc4bd003905ce2d5801c82df) (ReplayFast.packedGroup 6 0x3be46f481351eb100c631f86432126449401840ef9ef205646d240cb8d0631e49088dc8810b1a9401a802f000619c43368f131e5e336476a826112a21f0c4258085052a35940ac801d1e363ca428d8879290e0022042cef101b23cc4290852502a500d60048ff7005f19c41048009005e18ac35280030cda19bc1308e97006a11f404280cb02d206d43e1884b01de06443b1872f037d03be35a86810dc1032e01a847d001200bc313862b0cde1a9406587630a6a14bc03085e31101032e14a8085006a11f43368009005e18ac0908773000619bc352915f09ae3814136803f242a0e342b8808f0142058a042c03508fa18fc352866d0412000c004802f0c5619c47258e970c860984787815f052a254477587c30d12017c3e78a15090e091c2b9835b0e521e5201ac20900060024017862b1cda19b4004802f0c56048433882090c4e1dcc35280030cde32b474391010196389c6e8808502da065c69d8295006902162e0808f232a21bc69d916701de36b201ad101232a019c2e08895229e0d542b8402f80121dcc337866d0d4a000c338808b0c5215140178295006a02140ed81bb0e763a320ddc14b0e763a02042c00901161c84337866d0ce2000c0048773011600bc35280350c52151414a81db1d1209840e081bb1f223c0c76f8f9305ca02120edc5230a42146c8ca8067060250a426b914118f61db20ddc6a50cde19b433880030012022c0178035052a1dcc13081c11cbe076c0dd8ee083b7017c31f864312a21f0c3e78a15222a424c132803106b6448c7ca41c18ec6149437a84d7057a07040ed948d1e0e1cbc78441db9bee1cbc6fa41c19dc21cbc7714035852a098401a8f211da23c4477689510f86212c06c8f230a42149478b894b1bc500d60b7846b0af900be3528003005e00d20ded06528a500be352866f0012022c01781290a465272017c73b005d022e86a8008805f00bc291808a837719c439d8e4c836f083473d4191832236220bbc1bb1ab505a672581e5036a1b9c0afcf0f1e2a05646b141539e363bc476a894b1bc902160428ce8820f041c6d341459b4e00747ad4129825234f439b81591d1104a60e0801d02d239e201ace6f1a6a0074734402f806a00ba083cf5b02b23dea042c03d10f501460288169003a3cfa028cd81029635c201ac0351ade052c6be403982b23dca01ac169003a3cf2017cf511ede05646cb40038cda0a7401c800301ea3502001c03901ea000c0178039006a0a4c14e867104c234c469989510f861f3c63c85211a8500e6001802f0a460a7468486a5006a0074001802f0a460a74641949d034e00e43158dda806b000c0178523010a0142017c02f006a39e2017c02f006a014614e8d36805f1a940b4802f000600d401dc721001100be01a829d1ae23cfc33680351eae00d43388ed70d4a000c01a803b04c200bc33287c30f9e33544278de90a4a3d6201dc2931df20a4c779829d1aae05a40228ef6806b000c14986a5006a056401d8051001218ac77f405180761a9401a8159000619c4336826100a200243158f7919aa1f443e280b59dba25447bb405180061a9401a815900a2149407a8dee80a300ec00180458c56002201dc6a5006a056400e800305260a74338866d04c2079c77e8ed912a21f0c3e78cd51eda3dcc2928ded039e1a1c3b18f70806b000c149829d0ce219b413080351a9a35646bc812912a100e600186a500a100d601c800305260a74352814b006a00ec6ae8c51037a014414e8293000618ac6b040358072000c14e86710f8600d46a780b5001100d6001829d0cda197413087ff12a200d415e8cb31b260114681405182be1732022c0450a0900ee13086a5053a000c0a580390f9e1a240e7805f222a00ec0288d1118c2147c2ae40518a4a1474624855c8077225c687403980060a4c14e86710cda19bc352826100a200ec01c820b1afa357c6ce8665129642f43e18d130f9e44542928da080a3347c68e8d1b1a46017c01e866512961f0c68287cf222a1494692403980060a4c14e86710d4a09840a2814b00a2063c1e3817702a635746a581b70072041c694417780060a7433886a504c21f0c3fe821d0cce353c277850682a71a2402f87cf142a424c88a81cf006215cc8ec81530a4a36546d181b706c234ba0a9cd0f1a2a06dc1b081da828b000c149829d0ce219b41308d4d1ab235e410e81298f861f3c42580d91af6149468681cf0d0e35fc3b18d8081b31ad417286830dc5014601d800305260a74338865d04c2014423d87fd100a1f3c3c1821d1a96017c34481cf222a342c2928d5080a31a940a5800305260a7413084ef02da152c094821d00a21f0c3e78a1501b23574696909302a600c206cc293053a34ac001866d0d4a098431580d905823584a469093222a00c40a98d2f0a4a076a094c003053a19c46a780b58c563552028c4ef00061a942a5814b05260a74338866d04c208743e187cf142a01440f38d5d0582017c88a8897016901460018293053a098431580511ac2424c1ad91d918ae061a028c5731ac200c602f828a80070a4c14e82090ce219b435282611c9607940a281f90cca1f0c3e78a1500a2080413086a504120a7414986711c9604a400181450cde06d40f2866d03f219943e187cf142a01443e5880302b2386c018866680a335a477a8f3500a2424c1ad82070ae6))) (q (q (ReplayFast.packedGroup 6 0x3a840d08c7903861f4441587c50056010c41b8e4c8033013c0398019009a1d5403b8566809b013c00c808100e61b0c026851f00ee17a2040c105009e01cc24586d70ce64cb42b681b90145006602785210a46020432088c50031020604080e9009d0206027809d011a020424b815f1189013e027812902ae019c24b817b1189002609a88c50eaa1a3c03980450012159a074c0ab0eaa0114039856701d21b2c368820301d6002408240eb8d1e0114075801d803a070a075c0450262070a055c04502b901de02281ad0013155404e8045007a2d6c09a88c526621d543ab856d0012018403b8041115101de14d81dd05a90066361804d00324cc4025c073008a051200cc019026a027402580ed10f20a8a025c0730d8601340de804527a50066361804d013a01cc16782d1044608840f480eb0a3606f4100801925f602aa00cc135008a03b443c84970096097c00c855f078e154c394807681d719d4022848b0dae03a4101409d81620114357809d02420414291903301d504863208121034505760af86408297148c8328184813b01cc022814b0a2e02742f2815d037a119c462415d8d5e01140d6409d8296145c0228097013a4ccc03982348297025c04e86af008a0714973806703590516639916081474cc42af8763014504c60a081a100750076750801d1cfd025620f8325012a4bf4014412b825e0d2a094c131025103366e78dd3032a3752046c1570256052c0468081028a15440fc81af04c641c40eb86990199052e0a2855103f206bc944413b8d1e04d2095c145025e055c2a882df046a07e40958092826304c409d81668263052c0ae81311e71052e7a1814b1ebd059e0948167032a3cd2103c13501960dd2102c55103f1058609a80cb116504a60948f411e6e05847a7412982523d740aa8f7e8253051c0be8f68801304a400442018c2a00220fec205001107e68d8800883930724004407980f2002202ec05d00110336066800883e70d4c004419d833a00220cdc19b001104de09b80088043008400441f18d2a00220f3c8070011078e39b800881e703cc00441dd85c600220edc3f70011073e3ce8008839b191c00441c7898e00220e0c4f3001106ee7fb8008804b00940044197a06a00220bdca63001105a6a36800882c73254004415f99be00220abd1290011054e879800882a31b74004414da10200220a2c5c1001104be2fc8008825b1dbc00441218eea0022086c547001103ee2a2800881ef18d400440c58c62002205dc62f001101ce314800880df189c00440658c4a0022018c5ff0011008e6128008802b1714004400b8016002421285ff0cc64332005cfb10012413406280a9002a002c129803107a201940378073004610940e8816d017617140a240bb817a053407b4023801210942ff8fab0012002c011807300de15440bd4023801204bc0a84015801210942ff8fab001200540e88425111a11243c9800b049a092c15787cd259e14ec07d9076802b0744212888d0016092c05d8c1f259e41da005d04d025a0024826801501520f4c2b881210046109400581d1111a055c1788187021a33cc828414da59e22320a2c07b1a6904860048145209a3ec40b68023002a02a42b883d3024234d20a2c0090b8a413400a80a907a615c401181fc824718cc00440238012413401181230b8a025a091c0090046171441e904d055e520422482f880470024011883d209a40cc93d94808047005401140318062048a062c009084a4a8205fc5b90011005600484250bfe3eac7ea8009002a03143db4015a09a02a41ec8009084a17fc86680bf03a20abc22082fb05f20054295838d0ec6157431841358d5e000c3534133801e003401f881e825706bc0e641218a8e01ea08cc30d1795041e0a0801d1ea903d60e38d9881df032c11586a681b30f1c04e40cb8d5e000c80540b58efe0022042ce410af23df202fc79100061aba02bc14d03024a52024c1731fbd00f63578003214900d643c81dc806304cc024402f8cea0462001c02f0062000c04c4031810a1a9401a802f0ce219b4337826100623d5c7ce8ee5007a1b9c3e187cf00ae37ec291852503e23ddc7cd829523f23c2a02bc26100ae07c47bb82951e161a240e7405784c214847cd8c791e160a5407a8d9e806304ac01a802f010a19b433786a50ce2000c065803103e63522018c031025600d40178085001219b433786a50ce2000c0658261052a399c72b805712a2252c3e187cf048209941ad8f7d08d64762018c12b006a00bc04280090a8a1a94337866d0ce2000c0658261000a13dc05a87c30f9e212c018852500be0a541718dbd01b2370a02fc6a5005e00d4337866d0ce2000c04280cb00121514095800509ee098405a87c30f9e00c402f82c10a4a212c08380ef065a0484748405f9dba36ec0ac805e816b02d44a881591bba36ec02fc2e31aa900c601786710d4a09846f78ddd02b2254468b87c3052a28546f0805f04ca00c46ff412b810a00bc3378f5b006a002439d87368243000c336866f0d6a1a04095830d0dc5032e291852101960a5443c80730a3600242a29429290e221c39d81448197098417e8e630242032c7678f0d065a0b045af8e05018d032e09a81530d0631e4065824322b60d7c6ff41539f3e37f439782411f420d748ad8e44826b1f443e987c5109a254406c8ee68243) (ReplayFast.packedGroup 6 0x2605a81d9012e22740318009044620ac03b4009816a076444e841905b20b5400490d2801b004c01d80b502da060420c818903b207b404b889d00c603e4033800d012200243228225008642d4078406381c6016a021c1ed00c60002009c095025a00dc02180130d961b4403f807302bd01fe0ed812d01c2148428d82f30ecd01760b6807b0302011402ccdaf113a34f2015c02b012a00ac09680af00b20224351405988620274858402b8862016401580ff00fe0172015c059086200ac03fd03b00120abc0ec800521c60eb406392f5206500ae02c80af080e10c40ab802b029207bc06d8119015607340b687f12826520c5d8402b817e1544103802b0101016602c81f101fd0166057810d0862016488681a701ae017437a804b8a6a14cc8e5848d09d6012a02ec0af2166113408c85f70e86017445e807f018d02be7dd87af268e0012055c3b90862438c00240a782a601aa02ed0c71761014602e81c101ce0142046c1d101190296047813305a5024e0b681231b6e043444e81ca80d703ec011809300d5028e026803a814316840b481808037006c05f81430ad102760a48000812b043401b408d85ea002a044c4270aa202fc070812d011a022432581110645021680880848127024c01d406b80d601da032c445002a017c07d84e3039215742ad91970a2201dc43c806505460a941df823a80cb069c0324093834e0172003c12f000d023609683a6811302fc1d44063834e018a042c4d90251007e00f80a480f30cac2008ad280b331740b6404f871e01da025c26303f1010601280008073304c3628b7a801f069c0c38015000100360b880908007005410240018002000c02c800d1c62063c04b8039001e0a440c7809704c203242908067271a3ad47338e571d8204946db4039831e000c02c800d0072010441580c88073012c7184003801a38c40018001031e025c14e804a8003016400680010071000e006804f000605b407d8058800700340278097053a000c04c8e7701de1e1202cc00d000201e40068e3101ee07840ef806721f2453c025ce770326384a007c059052e025a006c00d0376069c01c800f1d6a04ec0fa400f801a06ec00c85a10d3e012c0078c670f91012e0d081e2803303f4718400d8032012c23e800c809738c4042813b1b0206640b08087017a032c0254087816a026a042c13b1ee5020609793d280ef06b407c8073808a0322037c00500de031a038c1810355018e2c5818680b710643bc405983660002027c1af0001010e096803e80030424021808d10f20e3c02781a70046062403391490002457c02c8e931c52397c291836115662ec202cc08d016a05bc05e404f81b20e32021c0430196069c05a859d018202f2021c1fd0085012e0428f728087069c02d403f819600f43b3403b807604ec0274029821a054200ec12f034e05a40d380230023069c0088029079a0164357801c805304bc0d380c50012004409e8fcb0052021c021803f05ba068a014c1a71f9604f40e28063025e031400481f90aa2154c2aa80290ada1c5422e82b905ce13e43f44011834e04f41e58fcb038a018c00881f90e2e15442aa924f031900461e58417027a004404380430096474c77787e880df17d4057406d817e04aa01dc03b036d01ae01e81c6809f06c402781fe80cb03b402e88c480c311cc06890ea80bb019c028d38d0165012e2a880bf025e08d416f8092805f005435781a7002a025c028807b189a34dc05f815b1a7e1cf40be81b1005e012c6934051834e026a027c1b1027e07ea026c0451a91012e053814f034900ee0b2814702fe34e201cc0fb02d900be0328071005e046c0c7803a805f03ec02e401d838600740d081411cf9006607a81071f1e06847a9400f801e3dd479f81a11b01003e007815502d635c2007cd9b02b23d52006c0511ea600e46cc4009801a006400480450312485400791010361003e0068019001248540c4804500d600f45ad81350d5e1a4415e8649118a09843aa81b5001e1f443e2804b005e502a007c1770322086466a8d68801b02c400c8009008a1b0c0c4800d1b2244048ad804d118900360048045003206240d3800d001e06dc04b80f90cda402c5ad81350d22067c4628e6d012a1d5c2b891810c89006600c8009008a013c5ad80f8809f00240228019009e14d401e80f8809f00640048045009e1abc03581a7012d013e00c8009008a45e40278675006e1b5a027c019001201140278757118a04d407c404f857a0984027800900de01848a784730142006402280f9287200f4876943d05a9013e0048045031200648bc806b0cda402c01e81350d221b5c0df852f0cf234ac0bb87550bc606d42cf804b0afa1f0c3e7871b048d012e0f286691c95006600c8189118a0024022868f0d321b0c0264019801201bc02280190c821d5c025404d81120e1c74a404b8c82012c0e88fab0a0647f40bc9188809706240698dad0172001200cc009034e062409a800900de011400c81d1084a3eac025804d01da1b02026c493229a06c200cc189026a00240378045195a0064025c06d01c900660c488a30361002600c81350012231409b80e118e500ee087814a8057329c6578195196100660d6801902da022c04e82610a46148405582bd019a00ac02581f903ee0104415402b825e17942a894850afa05cc01d8e5f1d4a)) (q (ReplayFast.packedGroup 5 0x360c4807b03b2063c69d889d0019004e001818f00522bcc008c0fb00a200ea004cd3b008a34f2001c0090006026c05a808f152222bc05a8011017a18440478a9103ce2ab4204801301062a1a009c08f016a2a440f38aad0812457c38c903b002202f43088431002605bc00b867d0faa086c3f7814902723eec02a8a54802f023c05a80171521004e37a808f016a2a440f38aad0026005e1db8a551faa037a009c10d016a004405e808f152210c40d3867d0fde3eec88680d700950046009808f016a2a440f38aad03d6055c002810d0be600443a180c68027023c05a811c8007002400180170026063c0f680f30162065c0cd81f114e2060400080db0b1a48bc6fc40178026063c0f686a3029e234407980b1032e05345568a711c621c64374818706f200cc183824506fe031c5338715045e4722009ca91002602f47668aad03ce0472009c18f03e2060403d812f000f02fc1a58d3c800702a400980030d46184476685ad029e001c00b87bf0f5220743c3810b1682006c3c288cb03aa06a432c8217002a044c382854d03e5006e351874903a2006c00280fb09c6419c032854d1f6215fc23e81c7010a144200dc5f32586209c5c192d9018d005e0038ecd216633ec9818bfd01ae2ee437a808d02c62e0c9618004800f3b340a7886b10e23eec3d490b319f64c0c0858bfd01ae2ee448a8b408007074449780bf000a17cc00181130286031c3a185bb000e2ff2001c1d1017e005c43887a90006001c03d80571195005e0e8892f000a17cc2b988270036031a009c0a90062004c08680210d46005c03c92ac802f00dc61340138062028403d80130062063c09980a501225204000801700ce04b40e08c2700c20ee4089804900da02f2009c0a31a790026004802900d60074009400d831200346db401d83b2034c05888c10009004e00e8431003a0b3409681d901a6135c0d1831300a6007c8af8005173e23d400980cb120e0e841428038803b07640ba80d31b6e04b432081d902ea034c08b8db280270624006c05d1b59002601480a7002600ac004800d03020072006c0a70012004c015800d003b05b40028c2727461ee443b8c271fd60074063400d8056004c004807b0312309c002805b274602dc3da87b30f321ea408180570186036c5fe82f517710026009800d001202d40b6807b030206240f68043015a00f469f800500b604e41538b5927461ed43d987990f52040c02b80db167617ac591405b80ea01ba01ec009008602d40b6807b03020764357813b007a04d4348895b143a14dc27580cf04460a7c1c983c900dd010e0218135118a47a402d82990d5d010e0ad852319fd) (q (ReplayFast.packedGroup 4 0x2c026802c8017001c000843d00bd000600780bf001600040048007031e061c0588018801f001c00092c90016063c007800901aa008c0c180c3002233fc9178069023d0046001800700024b240078023039e027a007c0072382074c097808b245200360978007087a002c0c785e30aa22d2a005c007249e04bc003800d078600bc05d810d0012001c1e1802f001500360008009000e062c04c8045018e0ecc080400b830201ec69e4001800202c40034001800e04bc00081d32382067428f812280030094005818f001a03740138000801b02a4003400b801a0094005803f000e105c01783c908b201dc01a800e801b009405f800b80f606046cc8009801204340a88009831e001c03680b1032e00fc02740078052063c005800700f60604008800d00110046225805f232601dc8a4838f22ed00360088188800f01ec0c0812f031e001a005c00315e6000c0068a4919c2000c0068a49024e000c005887c801300246a4400d8052003405680b701660012006c017025e02ec001801700260ee40c7800d002200dc03e8b0a801b003400bc07b0302004c1dc81d9031e03ec00280b7268e1ecc3d480710292005c0228040802f03ec02c4013802e004c00280b7005201ec0c081d9031e016200bc013000a02dc014818f025e076400680450125) (ReplayFast.packedGroup 2 0x408a80028003029c000816c8007001c0018af30002000c002808f13bd00160018a49014e000c00293470f621ee43f88877064e2ba4186831515aa2aec37a81e7282a011a003c0870003003c00a8007000247040e9800f001201ec097800d2446)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31473 : (runProg 6 (evenMask 217) (s31473,get4 s31473 0) p31473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h56 h60 h64 h80 h98 h103 h106 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z776 u111 111),Z4970,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1500,(R (R Z5668 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z7173 u16 16) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z175,Z4056,Z175,Z175⟩,⟨Z1005,Z5127,Z1005,Z1005⟩,⟨(R Z1787 u39 39),Z6102,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),(R (R (R Z7450 u16 16) u80 80) u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4314,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R Z1199 u88 88),(R (R Z5281 u56 56) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1949,Z6723,Z1949,Z1949⟩,⟨(R u113 Z2939 113),Z7605,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z558,Z4536,Z558,Z558⟩,⟨Z1403,Z5459,Z1403,Z1403⟩,⟨Z2212,(R Z6855 u64 64),Z2212,Z2212⟩,⟨Z3327,Z7798,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z920,Z5010,Z920,Z920⟩,⟨(R u93 Z1532 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7296 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4106 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1037 u88 88),Z5163,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1822,(R (R Z6298 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u60 Z2648 60),(R (R Z7468 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4356 u56 56) u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1292 93),Z5335,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2009 103),Z6756,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u127 Z3038 127),Z7713,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z581,(R (R Z4607 u56 56) u120 120),Z581,Z581⟩,⟨(R u60 Z1420 60),Z5510,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2242,Z6878,Z2242,Z2242⟩,⟨Z3422,(R Z7851 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3797,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z957,Z5063,Z957,Z957⟩,⟨(R u93 Z1590 93),Z5855,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),(R Z7369 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z282,Z4156,Z282,Z282⟩,⟨(R u24 Z1108 24),Z5212,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1838,Z6366,Z1838,Z1838⟩,⟨(R Z2731 u125 125),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u106 Z503 106),Z4415,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1343,(R (R Z5369 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u8 Z2048 8),(R (R Z6788 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7741 u98 98),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4904,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1442,Z5553,Z1442,Z1442⟩,⟨Z2275,Z7009,Z2275,Z2275⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z5093,Z989,Z989⟩,⟨Z1659,Z6014,Z1659,Z1659⟩,⟨(R u49 Z2526 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4220,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1148,(R (R Z5243 u56 56) u120 120),Z1148,Z1148⟩,⟨(R Z1870 u98 98),(R Z6546 u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),Z7549,(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z536,Z4476,Z536,Z536⟩,⟨Z1380,Z5429,Z1380,Z1380⟩,⟨(R u106 Z2174 106),(R Z6817 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3209 u125 125),Z7771,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z695 u16 16),Z4935,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1472 29),Z5608,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2317 109),(R Z7106 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4977,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1504 29),Z5693,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z182,Z4071,Z182,Z182⟩,⟨Z1009,Z5136,Z1009,Z1009⟩,⟨(R u103 Z1796 103),(R Z6130 u98 98),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2591 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4327,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1206 24),Z5305,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1964,(R (R Z6733 u16 16) u80 80),Z1964,Z1964⟩,⟨(R u106 Z2978 106),Z7616,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z562,Z4547,Z562,Z562⟩,⟨Z1408,Z5468,Z1408,Z1408⟩,⟨Z2218,Z6859,Z2218,Z2218⟩,⟨Z3337,Z7809,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,(R (R Z5025 u56 56) u120 120),Z924,Z924⟩,⟨(R u93 Z1536 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2475,(R (R Z7300 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z233 65),Z4116,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1042,(R (R Z5183 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1826,(R (R (R Z6311 u16 16) u80 80) u98 98),Z1826,Z1826⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7472 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z488,Z4376,Z488,Z488⟩,⟨Z1307,Z5341,Z1307,Z1307⟩,⟨(R u103 Z2016 103),Z6766,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z3049 u124 124),(R Z7717 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4675,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1424,Z5519,Z1424,Z1424⟩,⟨(R u60 Z2250 60),(R (R Z6886 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z962,(R (R Z5069 u56 56) u120 120),Z962,Z962⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5958,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2511 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,(R (R Z4175 u56 56) u120 120),Z292,Z292⟩,⟨Z1128,Z5222,Z1128,Z1128⟩,⟨Z1851,Z6406,Z1851,Z1851⟩,⟨Z2768,Z7490,Z2768,Z2768⟩⟩,⟨⟨Z512,Z4428,Z512,Z512⟩,⟨Z1348,Z5380,Z1348,Z1348⟩,⟨Z2067,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2067,Z2067⟩,⟨Z3158,(R Z7745 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R Z617 u80 80),Z4912,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1450,(R (R Z5577 u56 56) u120 120),Z1450,Z1450⟩,⟨(R u106 Z2283 106),(R Z7067 u64 64),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z993,Z5100,Z993,Z993⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6030,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R (R (R Z7434 u16 16) u80 80) u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4239 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1160,(R (R Z5254 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6570,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z7565 u64 64),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z543,(R (R Z4498 u56 56) u120 120),Z543,Z543⟩,⟨Z1384,Z5437,Z1384,Z1384⟩,⟨(R u106 (R Z2184 u98 98) 106),(R Z6840 u98 98),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7776,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z721 u80 80),Z4941,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7136 u64 64) u98 98),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4987 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),Z5700,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z189 u72 72),Z4080,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1023,(R (R Z5144 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u103 Z1808 103),Z6146,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2605 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5316,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R Z1971 u98 98),Z6744,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2990,(R Z7690 u98 98),Z2990,Z2990⟩⟩,⟨⟨Z567,(R (R Z4575 u56 56) u120 120),Z567,Z567⟩,⟨Z1412,Z5476,Z1412,Z1412⟩,⟨Z2230,Z6863,Z2230,Z2230⟩,⟨Z3352,Z7823,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,Z5045,Z928,Z928⟩,⟨(R u29 Z1556 29),(R (R Z5779 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u8 Z251 8),Z4132,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u93 Z1076 93),Z5194,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,(R (R Z6326 u16 16) u80 80),Z1830,Z1830⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7476 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z495 106),Z4388,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1327,(R (R Z5348 u56 56) u120 120),Z1327,Z1327⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z6779 u16 16) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u60 Z3060 60),(R Z7729 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z594,Z4688,Z594,Z594⟩,⟨(R u60 Z1428 60),(R (R Z5528 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2260,(R (R Z6940 u16 16) u80 80),Z2260,Z2260⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z971,Z5079,Z971,Z971⟩,⟨Z1639,Z5978,Z1639,Z1639⟩,⟨(R u113 Z2515 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4194,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1140,Z5229,Z1140,Z1140⟩,⟨Z1861,Z6426,Z1861,Z1861⟩,⟨Z2778,Z7515,Z2778,Z2778⟩⟩,⟨⟨Z521,Z4452,Z521,Z521⟩,⟨Z1355,Z5403,Z1355,Z1355⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6802,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z3182 u64 64),(R Z7751 u98 98),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4922,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1460,Z5589,Z1460,Z1460⟩,⟨(R u45 Z2298 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z997,(R (R Z5111 u56 56) u120 120),Z997,Z997⟩,⟨Z1725,Z6050,Z1725,Z1725⟩,⟨(R u113 Z2552 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4254,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1190,Z5263,Z1190,Z1190⟩,⟨Z1936,Z6586,Z1936,Z1936⟩,⟨(R u127 Z2831 127),(R Z7587 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z547,Z4516,Z547,Z547⟩,⟨Z1391,Z5443,Z1391,Z1391⟩,⟨(R u106 (R Z2188 u98 98) 106),(R (R Z6847 u64 64) u98 98),(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨(R u127 Z3294 127),Z7780,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z746 u16 16),Z4953,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1487 93),Z5641,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z7145,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z904,(R (R Z4998 u56 56) u120 120),Z904,Z904⟩,⟨(R u93 Z1528 93),Z5720,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2456 u64 64),(R Z7254 u98 98),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z193 u72 72),Z4099,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1030,Z5155,Z1030,Z1030⟩,⟨Z1818,Z6202,Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z471,Z4351,Z471,Z471⟩,⟨(R u29 Z1255 29),(R (R Z5323 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1976 u98 98),(R (R Z6749 u16 16) u80 80),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2999,Z7703,Z2999,Z2999⟩⟩,⟨⟨Z574,Z4600,Z574,Z574⟩,⟨Z1416,(R (R Z5495 u56 56) u120 120),Z1416,Z1416⟩,⟨(R Z2237 u111 111),(R Z6868 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3395,Z7840,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z933,Z5057,Z933,Z933⟩,⟨(R u93 Z1580 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),Z7346,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u8 Z263 8),Z4144,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1088 93),Z5203,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1834,(R (R Z6342 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2713 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z499,(R (R Z4405 u56 56) u120 120),Z499,Z499⟩,⟨Z1333,Z5358,Z1333,Z1333⟩,⟨Z2030,(R (R Z6784 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u60 Z3067 60),(R Z7735 u98 98),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z605,Z4703,Z605,Z605⟩,⟨(R u60 Z1432 60),(R (R Z5538 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 Z2269 106),Z6956,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3855,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z984,Z5089,Z984,Z984⟩,⟨(R Z1655 u80 80),Z5998,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2519 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z303 8),Z4208,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R Z1144 u88 88),Z5236,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1865 u98 98),(R Z6530 u64 64),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2782 u120 120),Z7532,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z529,Z4463,Z529,Z529⟩,⟨Z1359,(R (R Z5413 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z6809,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3205 u125 125),(R (R Z7765 u64 64) u98 98),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z671,Z4926,Z671,Z671⟩,⟨(R Z1465 u124 124),Z5599,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2306 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3563⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3881,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u24 Z1001 24),Z5121,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1736 u42 42),Z6070,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2575,(R (R (R Z7444 u16 16) u80 80) u98 98),Z2575,Z2575⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4280,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R Z1195 u88 88),Z5271,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1945,Z6630,Z1945,Z1945⟩,⟨(R u113 Z2927 113),(R (R Z7596 u64 64) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z554,Z4529,Z554,Z554⟩,⟨Z1396,Z5449,Z1396,Z1396⟩,⟨Z2199,Z6851,Z2199,Z2199⟩,⟨Z3317,(R Z7793 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z771 u80 80),Z4961,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1493 93),Z5654,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7157 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4973,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),Z5675,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z7191 u16 16) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z176,Z4059,Z176,Z176⟩,⟨(R u24 Z1006 24),Z5129,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1788 u39 39),(R (R Z6110 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),(R (R (R Z7451 u16 16) u80 80) u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4316,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1200,Z5283,Z1200,Z1200⟩,⟨Z1950,Z6726,Z1950,Z1950⟩,⟨(R Z2942 u125 125),Z7613,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z559,(R (R Z4538 u56 56) u120 120),Z559,Z559⟩,⟨Z1404,(R (R Z5460 u56 56) u120 120),Z1404,Z1404⟩,⟨Z2213,Z6856,Z2213,Z2213⟩,⟨Z3328,Z7799,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z921,Z5015,Z921,Z921⟩,⟨(R u93 Z1533 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z7297 u16 16) u80 80) u98 98),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4107 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1038 u88 88),Z5178,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1823,(R (R Z6306 u16 16) u80 80),Z1823,Z1823⟩,⟨(R Z2651 u56 56),(R (R Z7469 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z484 u42 42),Z4362,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u93 Z1293 93),(R (R Z5336 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2010 103),Z6759,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u127 Z3042 127),Z7714,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z585,(R (R Z4608 u56 56) u120 120),Z585,Z585⟩,⟨Z1421,Z5512,Z1421,Z1421⟩,⟨Z2247,Z6879,Z2247,Z2247⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,Z5064,Z958,Z958⟩,⟨(R u93 Z1591 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),Z7372,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z283,Z4168,Z283,Z283⟩,⟨(R u24 Z1111 24),Z5213,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1844,Z6378,Z1844,Z1844⟩,⟨Z2734,(R (R Z7486 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u106 Z504 106),Z4416,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1344,Z5373,Z1344,Z1344⟩,⟨(R u103 Z2057 103),(R (R Z6789 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7742 u98 98),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4906,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1444,(R (R Z5555 u56 56) u120 120),Z1444,Z1444⟩,⟨Z2277,(R Z7033 u64 64),Z2277,Z2277⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z990 24),Z5096,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6018,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4231,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1154 24),Z5247,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6550 u98 98),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7550,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z539,Z4479,Z539,Z539⟩,⟨Z1381,Z5432,Z1381,Z1381⟩,⟨(R u106 Z2175 106),Z6831,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u127 Z3242 127),Z7772,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4938,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5613 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z7121,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4979,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z183,Z4072,Z183,Z183⟩,⟨Z1017,Z5139,Z1017,Z1017⟩,⟨(R u103 Z1797 103),Z6134,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2602 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4328,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5308 u56 56) u120 120),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1965,Z6734,Z1965,Z1965⟩,⟨Z2979,(R Z7626 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z563,Z4548,Z563,Z563⟩,⟨Z1409,(R (R Z5469 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2224,Z6860,Z2224,Z2224⟩,⟨Z3339,Z7820,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨Z925,Z5027,Z925,Z925⟩,⟨Z1553,Z5759,Z1553,Z1553⟩,⟨Z2478,(R (R Z7301 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z244,Z4124,Z244,Z244⟩,⟨(R u29 Z1044 29),Z5185,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,(R (R Z6314 u16 16) u80 80),Z1827,Z1827⟩,⟨(R Z2677 u120 120),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u106 Z489 106),Z4379,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1321,Z5342,Z1321,Z1321⟩,⟨(R u103 Z2019 103),Z6770,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z3054 60),Z7720,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4679 u56 56) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1425,Z5521,Z1425,Z1425⟩,⟨Z2251,(R (R Z6935 u16 16) u80 80),Z2251,Z2251⟩,Z3437⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3818,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z967,Z5071,Z967,Z967⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5966,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2512 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z293,(R (R Z4176 u56 56) u120 120),Z293,Z293⟩,⟨Z1131,Z5223,Z1131,Z1131⟩,⟨Z1852,(R Z6410 u98 98),Z1852,Z1852⟩,⟨Z2769,Z7495,Z2769,Z2769⟩⟩,⟨⟨Z516,Z4436,Z516,Z516⟩,⟨Z1349,Z5384,Z1349,Z1349⟩,⟨(R (R Z2082 u72 72) u120 120),Z6793,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z3179 u64 64),(R Z7746 u98 98),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4917 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1451,(R (R Z5582 u56 56) u120 120),Z1451,Z1451⟩,⟨Z2286,(R (R Z7068 u16 16) u80 80),Z2286,Z2286⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z994 24),Z5104,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6034,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4240 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1167,Z5258,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6574,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u127 Z2828 127),Z7580,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z544,(R (R Z4499 u56 56) u120 120),Z544,Z544⟩,⟨Z1385,Z5438,Z1385,Z1385⟩,⟨(R u106 Z2185 106),(R Z6841 u98 98),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7777,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z722,Z4942,Z722,Z722⟩,⟨(R u93 Z1484 93),Z5623,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z7137,Z2329,Z2329⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z4991,Z883,Z883⟩,⟨(R u29 Z1509 29),(R (R Z5703 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z190 u72 72),Z4083,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1024,Z5146,Z1024,Z1024⟩,⟨(R u103 Z1809 103),Z6150,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2612 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z4345,Z459,Z459⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5317,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R Z1972 u98 98),Z6745,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u106 Z2991 106),(R (R Z7696 u64 64) u98 98),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z568,(R (R Z4576 u56 56) u120 120),Z568,Z568⟩,⟨Z1413,(R (R Z5477 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2231,Z6864,Z2231,Z2231⟩,⟨Z3357,Z7824,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z930,(R (R Z5047 u56 56) u120 120),Z930,Z930⟩,⟨(R u29 Z1564 29),(R (R Z5784 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2485 u80 80) u111 111),Z7323,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u8 Z260 8),Z4136,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u93 Z1077 93),Z5197,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,(R (R Z6330 u16 16) u80 80),Z1831,Z1831⟩,⟨Z2681,(R (R Z7477 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z496,Z4399,Z496,Z496⟩,⟨Z1328,Z5352,Z1328,Z1328⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z6780 u16 16) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u60 Z3061 60),Z7730,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z599,(R (R Z4694 u56 56) u120 120),Z599,Z599⟩,⟨(R u60 Z1429 60),Z5530,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2261 60),(R (R Z6941 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,Z5083,Z979,Z979⟩,⟨Z1645,Z5986,Z1645,Z1645⟩,⟨(R u113 Z2516 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4195,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1141,Z5230,Z1141,Z1141⟩,⟨Z1862,Z6430,Z1862,Z1862⟩,⟨Z2779,Z7516,Z2779,Z2779⟩⟩,⟨⟨Z522,(R (R Z4454 u56 56) u120 120),Z522,Z522⟩,⟨Z1356,(R (R Z5404 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6803,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3183,(R (R Z7753 u64 64) u98 98),Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4923,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1462 u124 124),Z5593,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2299 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z998,Z5113,Z998,Z998⟩,⟨(R Z1733 u42 42),Z6058,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2553 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4258,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1191,(R (R Z5264 u56 56) u120 120),Z1191,Z1191⟩,⟨Z1937,Z6606,Z1937,Z1937⟩,⟨(R u103 Z2832 103),(R Z7588 u98 98),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z548,Z4517,Z548,Z548⟩,⟨Z1392,Z5444,Z1392,Z1392⟩,⟨Z2189,Z6848,Z2189,Z2189⟩,⟨(R u127 Z3300 127),(R Z7781 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z747 u16 16),Z4955,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),Z7154,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z906,Z5003,Z906,Z906⟩,⟨(R u93 Z1529 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2457 u16 16),Z7257,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z194,Z4100,Z194,Z194⟩,⟨Z1031,Z5159,Z1031,Z1031⟩,⟨Z1819,(R (R Z6234 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z476,Z4352,Z476,Z476⟩,⟨(R u93 Z1281 93),Z5328,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2004 103),Z6750,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u60 Z3009 60),(R Z7704 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z575,Z4602,Z575,Z575⟩,⟨(R u60 Z1417 60),(R (R Z5499 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2238 u111 111),(R Z6873 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3412,(R Z7845 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,Z5058,Z934,Z934⟩,⟨(R u93 Z1581 93),Z5809,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),Z7351,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z264,Z4147,Z264,Z264⟩,⟨Z1091,(R (R Z5204 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1835,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1835,Z1835⟩,⟨(R u113 Z2714 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4406 u56 56) u120 120),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1335,(R (R Z5359 u56 56) u120 120),Z1335,Z1335⟩,⟨Z2041,(R (R Z6785 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u60 Z3068 60),(R Z7736 u98 98),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z606,(R (R Z4714 u56 56) u120 120),Z606,Z606⟩,⟨(R u60 Z1433 60),Z5540,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u106 Z2270 106),(R Z6958 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z985,Z5090,Z985,Z985⟩,⟨(R (R Z1656 u80 80) u88 88),Z6002,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R (R (R Z7413 u16 16) u80 80) u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4209,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1145 u88 88),Z5237,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1866 u98 98),(R Z6534 u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2783 u120 120),Z7536,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z530,Z4464,Z530,Z530⟩,⟨Z1360,Z5422,Z1360,Z1360⟩,⟨(R u106 Z2165 106),Z6810,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z3206 u125 125),(R (R Z7767 u64 64) u98 98),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R Z692 u16 16),Z4927,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1468 29),Z5602,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3938,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u24 Z1002 24),Z5122,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1737 u42 42),Z6078,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2576 49),(R (R (R Z7445 u16 16) u80 80) u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4298 u56 56) u120 120),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R Z1196 u88 88),(R (R Z5273 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1946,Z6654,Z1946,Z1946⟩,⟨(R u113 Z2928 113),Z7597,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z555,Z4531,Z555,Z555⟩,⟨Z1400,(R (R Z5450 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2209,Z6852,Z2209,Z2209⟩,⟨Z3318,(R Z7795 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4962 u56 56) u120 120),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1494 93),Z5658,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),(R Z7166 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4974,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z5676 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R (R Z7192 u16 16) u80 80) u98 98),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z177,Z4062,Z177,Z177⟩,⟨(R u24 Z1007 24),Z5133,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1789,Z6114,Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R (R (R (R Z7452 u16 16) u64 64) u80 80) u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z406,Z4318,Z406,Z406⟩,⟨(R u24 Z1203 24),(R (R Z5299 u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1954,Z6731,Z1954,Z1954⟩,⟨Z2946,Z7614,Z2946,Z2946⟩⟩,⟨⟨Z560,(R (R Z4539 u56 56) u120 120),Z560,Z560⟩,⟨Z1406,Z5462,Z1406,Z1406⟩,⟨Z2214,Z6857,Z2214,Z2214⟩,⟨Z3331,Z7801,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,(R (R Z5017 u56 56) u120 120),Z922,Z922⟩,⟨(R u93 Z1534 93),Z5745,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2472,(R (R Z7298 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4108 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1040 u88 88),(R (R Z5179 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1824,(R (R Z6307 u16 16) u80 80),Z1824,Z1824⟩,⟨Z2670,(R (R Z7470 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R Z485 u42 42),Z4363,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u93 Z1299 93),Z5338,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2013 103),Z6760,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u127 Z3043 127),Z7715,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z586 u16 16),Z4615,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1422 60),Z5516,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2248 60),(R Z6880 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z959,Z5067,Z959,Z959⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5864 u56 56) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2509 113),(R Z7394 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z4171,Z290,Z290⟩,⟨Z1114,Z5217,Z1114,Z1114⟩,⟨Z1849,Z6382,Z1849,Z1849⟩,⟨Z2754,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u106 Z505 106),Z4423,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1345,Z5376,Z1345,Z1345⟩,⟨(R u103 Z2058 103),(R (R Z6790 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7743 u98 98),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4907,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1445,Z5557,Z1445,Z1445⟩,⟨(R u106 Z2279 106),(R Z7058 u98 98),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,Z5097,Z991,Z991⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6022,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z343,Z4232,Z343,Z343⟩,⟨(R u24 Z1155 24),Z5249,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1905 109),(R Z6554 u98 98),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),(R Z7560 u64 64),(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z541,Z4491,Z541,Z541⟩,⟨Z1382,Z5433,Z1382,Z1382⟩,⟨(R u106 Z2178 106),(R Z6838 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u127 Z3246 127),Z7773,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4939,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1475 29),Z5615,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),(R Z7127 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4980,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),Z5696,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z187,Z4075,Z187,Z187⟩,⟨Z1018,Z5142,Z1018,Z1018⟩,⟨(R u103 Z1798 103),Z6138,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2603 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4332,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5313,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1966,Z6739,Z1966,Z1966⟩,⟨(R u106 Z2982 106),(R Z7631 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z564,Z4568,Z564,Z564⟩,⟨Z1410,Z5471,Z1410,Z1410⟩,⟨Z2225,Z6861,Z2225,Z2225⟩,⟨Z3341,Z7821,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z5042,Z926,Z926⟩,⟨(R u29 Z1554 29),(R (R Z5775 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2482 u111 111),(R (R Z7302 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z247,Z4126,Z247,Z247⟩,⟨(R u29 Z1056 29),(R (R Z5188 u56 56) u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1828,(R (R Z6318 u16 16) u80 80),Z1828,Z1828⟩,⟨(R Z2678 u124 124),(R (R Z7474 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z491,Z4380,Z491,Z491⟩,⟨Z1322,Z5343,Z1322,Z1322⟩,⟨(R u103 Z2022 103),Z6772,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z3055 60),Z7721,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4680 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1426 60),Z5523,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2252 60),(R (R Z6938 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z968,Z5077,Z968,Z968⟩,⟨Z1606,(R (R Z5970 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2513 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4183,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1138,Z5224,Z1138,Z1138⟩,⟨Z1853,Z6414,Z1853,Z1853⟩,⟨Z2770,Z7498,Z2770,Z2770⟩⟩,⟨⟨Z518,Z4447,Z518,Z518⟩,⟨Z1353,(R (R Z5386 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2083,Z6797,Z2083,Z2083⟩,⟨(R Z3180 u64 64),(R (R Z7747 u64 64) u98 98),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4919,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1453,Z5587,Z1453,Z1453⟩,⟨(R Z2293 u124 124),(R (R Z7071 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z995 24),Z5106,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6042 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4247,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1186,Z5259,Z1186,Z1186⟩,⟨(R u109 Z1917 109),Z6578,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2829 103),Z7581,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z545,Z4507,Z545,Z545⟩,⟨Z1388,(R (R Z5439 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z6842 u98 98),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7778,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z724,Z4947,Z724,Z724⟩,⟨(R u93 Z1485 93),Z5638,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z7138,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z4996,Z894,Z894⟩,⟨(R u29 Z1510 29),(R (R Z5713 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2440,Z7240,Z2440,Z2440⟩⟩,⟨⟨Z191,Z4087,Z191,Z191⟩,⟨Z1025,Z5148,Z1025,Z1025⟩,⟨(R u103 Z1810 103),Z6154,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2613 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z460,Z4347,Z460,Z460⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5321,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1974,Z6746,Z1974,Z1974⟩,⟨(R u106 Z2992 106),Z7697,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z569,Z4584,Z569,Z569⟩,⟨Z1414,Z5479,Z1414,Z1414⟩,⟨Z2235,Z6865,Z2235,Z2235⟩,⟨Z3359,Z7828,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z931,Z5049,Z931,Z931⟩,⟨(R u29 Z1565 29),(R (R Z5803 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z7343 u98 98),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u8 Z261 8),Z4138,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1082 93),Z5198,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,(R (R Z6334 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u49 Z2682 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z497,Z4400,Z497,Z497⟩,⟨Z1329,Z5353,Z1329,Z1329⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6782 u16 16) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u60 Z3062 60),(R Z7733 u98 98),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z600,(R (R Z4695 u56 56) u120 120),Z600,Z600⟩,⟨Z1430,Z5533,Z1430,Z1430⟩,⟨(R u60 Z2262 60),(R (R Z6944 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z980,(R (R Z5084 u56 56) u120 120),Z980,Z980⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5990 u98 98),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4199,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1142 u88 88),(R (R Z5231 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1863,Z6434,Z1863,Z1863⟩,⟨Z2780,(R Z7521 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z524,(R (R Z4455 u56 56) u120 120),Z524,Z524⟩,⟨Z1357,(R (R Z5408 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6805 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3195,(R (R Z7758 u64 64) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4924,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1463 u124 124),(R (R Z5594 u56 56) u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2300 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨Z999,Z5116,Z999,Z999⟩,⟨(R Z1734 u42 42),(R Z6062 u98 98),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2555 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4262,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1192,Z5266,Z1192,Z1192⟩,⟨Z1940,Z6610,Z1940,Z1940⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z7589 u98 98),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z550,Z4519,Z550,Z550⟩,⟨Z1394,Z5445,Z1394,Z1394⟩,⟨Z2197,Z6849,Z2197,Z2197⟩,⟨Z3306,(R Z7786 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R Z748 u16 16),Z4956,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),Z7155,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z5007,Z907,Z907⟩,⟨(R u93 Z1530 93),Z5723,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7267,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4103,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1035,Z5160,Z1035,Z1035⟩,⟨Z1820,(R Z6254 u98 98),Z1820,Z1820⟩,⟨(R u113 Z2617 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z480,(R (R Z4354 u56 56) u120 120),Z480,Z480⟩,⟨(R u93 Z1286 93),Z5330,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2006 103),Z6751,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z3025 u63 63),Z7710,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z579,Z4603,Z579,Z579⟩,⟨Z1418,Z5501,Z1418,Z1418⟩,⟨(R Z2240 u111 111),Z6875,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3413,(R Z7847 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,Z5059,Z936,Z936⟩,⟨(R u93 Z1582 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2502 49),(R Z7354 u98 98),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z267,Z4152,Z267,Z267⟩,⟨Z1095,Z5208,Z1095,Z1095⟩,⟨Z1836,Z6350,Z1836,Z1836⟩,⟨(R u113 Z2719 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4407 u56 56) u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1336,Z5364,Z1336,Z1336⟩,⟨(R u8 Z2043 8),(R (R Z6786 u16 16) u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u60 Z3072 60),(R Z7738 u98 98),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z607,(R (R Z4715 u56 56) u120 120),Z607,Z607⟩,⟨Z1440,(R (R Z5547 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u106 Z2272 106),(R Z6970 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3859,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z986,Z5091,Z986,Z986⟩,⟨(R (R Z1657 u80 80) u88 88),Z6006,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2522,(R (R Z7415 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z314,Z4211,Z314,Z314⟩,⟨Z1146,Z5238,Z1146,Z1146⟩,⟨(R Z1867 u98 98),(R Z6538 u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2784 u120 120),(R Z7538 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z531,Z4469,Z531,Z531⟩,⟨Z1368,Z5426,Z1368,Z1368⟩,⟨(R u106 Z2166 106),Z6811,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3207 u125 125),Z7769,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R Z693 u16 16),Z4931,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1469 29),Z5603,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),(R Z7094 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3566⟩⟩,⟨⟨⟨Z161,Z4052,Z161,Z161⟩,⟨Z1003,(R (R Z5123 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1765,Z6082,Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R (R (R Z7446 u16 16) u80 80) u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4300 u56 56) u120 120),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1197 u88 88),Z5275,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1947,Z6674,Z1947,Z1947⟩,⟨(R u113 Z2933 113),Z7598,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z556,Z4534,Z556,Z556⟩,⟨Z1401,Z5454,Z1401,Z1401⟩,⟨Z2210,Z6853,Z2210,Z2210⟩,⟨Z3323,(R Z7796 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4964,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1496 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),(R Z7169 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4975 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),Z5678,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z181,Z4068,Z181,Z181⟩,⟨(R u24 Z1008 24),(R (R Z5134 u56 56) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1791 u39 39),Z6118,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2590 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4322,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5303 u56 56) u120 120),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1960,Z6732,Z1960,Z1960⟩,⟨(R u60 Z2959 60),Z7615,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z561,(R (R Z4540 u56 56) u120 120),Z561,Z561⟩,⟨Z1407,Z5464,Z1407,Z1407⟩,⟨Z2217,Z6858,Z2217,Z2217⟩,⟨Z3333,(R Z7802 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z923,Z5019,Z923,Z923⟩,⟨(R u93 Z1535 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2473,(R (R Z7299 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u65 Z232 65),Z4115,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1041 u88 88),Z5181,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1825,(R (R (R Z6310 u16 16) u80 80) u98 98),Z1825,Z1825⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7471 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z486,Z4364,Z486,Z486⟩,⟨Z1304,Z5340,Z1304,Z1304⟩,⟨(R u103 Z2015 103),(R (R Z6764 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u127 Z3044 127),Z7716,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z587 u16 16),Z4616,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1423 60),(R (R Z5517 u56 56) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2249,(R Z6882 u64 64),Z2249,Z2249⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z960,Z5068,Z960,Z960⟩,⟨(R u93 Z1593 93),Z5954,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z291,(R (R Z4174 u56 56) u120 120),Z291,Z291⟩,⟨Z1127,(R (R Z5218 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1850,Z6386,Z1850,Z1850⟩,⟨(R Z2757 u56 56),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z506,Z4427,Z506,Z506⟩,⟨Z1347,(R (R Z5378 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u103 Z2061 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7744 u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z616 u80 80),Z4910,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1447,(R (R Z5573 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u106 Z2281 106),Z7059,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,(R (R Z5098 u56 56) u120 120),Z992,Z992⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6026 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4235,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1158 24),Z5253,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1906 109),(R Z6562 u98 98),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),(R Z7563 u64 64),(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z542,Z4495,Z542,Z542⟩,⟨Z1383,Z5434,Z1383,Z1383⟩,⟨(R u106 (R Z2183 u98 98) 106),(R Z6839 u98 98),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7774,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4940,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1476 29),Z5619,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),(R Z7129 u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4981,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z5698 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z188 u72 72),Z4079,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1019,Z5143,Z1019,Z1019⟩,⟨Z1800,Z6142,Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4334,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1212 24),Z5315,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1970,Z6741,Z1970,Z1970⟩,⟨(R u106 Z2989 106),(R Z7689 u98 98),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z565,Z4571,Z565,Z565⟩,⟨Z1411,Z5475,Z1411,Z1411⟩,⟨Z2229,(R Z6862 u64 64),Z2229,Z2229⟩,⟨Z3351,(R Z7822 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,(R (R Z5043 u56 56) u120 120),Z927,Z927⟩,⟨(R u29 Z1555 29),Z5777,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7305 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u8 Z249 8),Z4130,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 Z1070 93),Z5193,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,(R (R Z6322 u16 16) u80 80),Z1829,Z1829⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7475 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z492 106),Z4384,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1323,Z5347,Z1323,Z1323⟩,⟨(R (R u103 Z2024 103) u111 111),Z6775,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u60 Z3056 60),(R Z7726 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z593,Z4687,Z593,Z593⟩,⟨Z1427,Z5527,Z1427,Z1427⟩,⟨(R u60 Z2259 60),(R (R Z6939 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z969,Z5078,Z969,Z969⟩,⟨(R (R Z1629 u16 16) u64 64),Z5974,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4184,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1139,Z5226,Z1139,Z1139⟩,⟨Z1854,Z6418,Z1854,Z1854⟩,⟨Z2777,(R Z7500 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z519,Z4451,Z519,Z519⟩,⟨Z1354,Z5388,Z1354,Z1354⟩,⟨(R u45 Z2096 45),Z6799,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z3181 u64 64),(R Z7748 u98 98),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4921,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1456,Z5588,Z1456,Z1456⟩,⟨(R u45 Z2297 45),(R (R (R Z7072 u16 16) u80 80) u98 98),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z996 24),Z5110,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6046,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4248,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1187,Z5262,Z1187,Z1187⟩,⟨Z1924,Z6582,Z1924,Z1924⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7582,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z546,Z4508,Z546,Z546⟩,⟨Z1389,Z5441,Z1389,Z1389⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6845 u98 98),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3293 127),Z7779,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4948 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),(R Z7144 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z900,Z4997,Z900,Z900⟩,⟨(R u93 Z1527 93),Z5719,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2446,(R Z7249 u98 98),Z2446,Z2446⟩⟩,⟨⟨(R Z192 u72 72),Z4088,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1029,(R (R Z5153 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1815,(R (R Z6174 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u113 Z2614 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z465,Z4350,Z465,Z465⟩,⟨Z1254,Z5322,Z1254,Z1254⟩,⟨(R Z1975 u98 98),(R Z6747 u64 64),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2994 u124 124),Z7698,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z573,Z4599,Z573,Z573⟩,⟨Z1415,Z5494,Z1415,Z1415⟩,⟨(R Z2236 u111 111),Z6866,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3370,Z7830,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z932,(R (R Z5052 u56 56) u120 120),Z932,Z932⟩,⟨(R u29 Z1567 29),Z5805,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),Z7344,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u8 Z262 8),Z4140,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1083 93),Z5199,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,(R (R Z6338 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2708 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4403,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1330,Z5354,Z1330,Z1330⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R (R Z6783 u16 16) u80 80) u98 98),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u60 Z3066 60),(R Z7734 u98 98),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z601,(R (R Z4696 u56 56) u120 120),Z601,Z601⟩,⟨(R u60 Z1431 60),Z5537,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2264 u42 42),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z983,Z5088,Z983,Z983⟩,⟨(R Z1654 u88 88),Z5994,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2518 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z4200,Z300,Z300⟩,⟨(R Z1143 u88 88),Z5233,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1864,(R Z6494 u98 98),Z1864,Z1864⟩,⟨(R Z2781 u120 120),(R (R Z7530 u64 64) u98 98),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z525,Z4462,Z525,Z525⟩,⟨Z1358,Z5410,Z1358,Z1358⟩,⟨(R u109 Z2121 109),(R Z6808 u98 98),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3199,(R (R Z7762 u64 64) u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4925,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1464 u124 124),Z5598,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2303 45),(R (R Z7079 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3879,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u24 Z1000 24),Z5118,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1735,Z6066,Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4273,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1193,Z5268,Z1193,Z1193⟩,⟨Z1943,Z6614,Z1943,Z1943⟩,⟨(R u113 Z2921 113),(R Z7590 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z551,Z4520,Z551,Z551⟩,⟨Z1395,Z5448,Z1395,Z1395⟩,⟨Z2198,Z6850,Z2198,Z2198⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7790 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z750,Z4957,Z750,Z750⟩,⟨(R u93 Z1491 93),Z5653,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),Z7156,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R (R Z5008 u56 56) u120 120),Z908,Z908⟩,⟨(R u93 Z1531 93),Z5738,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7291 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z218,Z4104,Z218,Z218⟩,⟨(R Z1036 u88 88),(R (R Z5161 u56 56) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1821,(R (R Z6294 u16 16) u80 80),Z1821,Z1821⟩,⟨Z2628,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4355 u56 56) u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u93 Z1287 93),Z5331,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2007 103),Z6755,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u127 Z3037 127),Z7712,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z580,Z4604,Z580,Z580⟩,⟨Z1419,(R (R Z5504 u56 56) u120 120),Z1419,Z1419⟩,⟨(R Z2241 u111 111),(R Z6877 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3417,(R Z7850 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,Z5062,Z941,Z941⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5853 u56 56) u120 120),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2506 113),Z7362,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,Z4155,Z281,Z281⟩,⟨(R u24 Z1107 24),Z5211,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1837,(R Z6362 u98 98),Z1837,Z1837⟩,⟨(R u113 Z2720 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z502,(R (R Z4408 u56 56) u120 120),Z502,Z502⟩,⟨Z1337,Z5368,Z1337,Z1337⟩,⟨(R u8 Z2045 8),(R (R Z6787 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7740 u64 64) u98 98),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z611,(R (R Z4716 u56 56) u120 120),Z611,Z611⟩,⟨Z1441,Z5549,Z1441,Z1441⟩,⟨Z2273,Z7001,Z2273,Z2273⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,Z5092,Z988,Z988⟩,⟨(R (R Z1658 u80 80) u88 88),Z6010,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z4216,Z340,Z340⟩,⟨(R Z1147 u88 88),Z5242,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1868 u98 98),(R Z6542 u98 98),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2786 u120 120),Z7547,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z533,Z4471,Z533,Z533⟩,⟨Z1369,(R (R Z5427 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u106 Z2172 106),Z6815,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3208 u125 125),Z7770,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4933 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1471 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),Z7100,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3569⟩⟩,⟨⟨⟨Z165,Z4055,Z165,Z165⟩,⟨Z1004,Z5125,Z1004,Z1004⟩,⟨(R Z1786 u39 39),Z6086,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),(R (R (R Z7447 u16 16) u80 80) u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4306,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R Z1198 u88 88),Z5279,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1948,(R (R Z6716 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u113 Z2934 113),(R Z7604 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z557,Z4535,Z557,Z557⟩,⟨Z1402,Z5455,Z1402,Z1402⟩,⟨Z2211,Z6854,Z2211,Z2211⟩,⟨Z3325,Z7797,Z3325,Z3325⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4968,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5661,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2359 109),(R Z7172 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31473 ok31473)
