import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s39706 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16577847519) (lf 9002947933666353479692) (lf 90117)) (node (lf 972861642219094152) (lf 1008913529384468508) (lf 936849882931986480) (lf 972861642219094152)) (node (lf 4094009373) (lf 116558702215196) (lf 4094009373) (lf 4094009373)) (node (lf 53332287332425) (lf 882790749048438804) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 1677795335) (lf 3227943) (lf 9076861011850404134926) (lf 1677795335)) (node (lf 3288653861) (lf 819754099167117364) (lf 1099005864776204344) (lf 3288653861)) (node (lf 98531217785703672605851654) (lf 109963242962996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14832738461) (lf 1098979474550980664) (lf 14832738461) (lf 14832738461))) (node (node (lf 783705509597364358) (lf 3539285) (lf 7674674279463350894614) (lf 783705509597364358)) (node (lf 3288719405) (lf 5756068777307456864272) (lf 1153051261475323992) (lf 3288719405)) (node (lf 100344827939109294114897932) (lf 963864884029276204) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040927463) (lf 8707529810309797806088) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321931657349) (lf 878301992559493136) (lf 1044943976207532068) (lf 86321931657349)) (node (lf 135802505322663) (lf 9298167898639304491024) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972254741) (lf 1008918473160114252) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753327947984) (lf 9002947931467330224136) (lf 140753327947984) (lf 140753327947984)))) (node (node (node (lf 1335435) (lf 17248821441) (lf 6789140487533087719438) (lf 1335435)) (node (lf 990895282651873420) (lf 13423108168) (lf 972886377069330480) (lf 990895282651873420)) (node (lf 4228309039) (lf 8264961085922410414108) (lf 4228309039) (lf 4228309039)) (node (lf 123709622493385) (lf 127553751924758) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 900803498022609030) (lf 3391797) (lf 882786895388868628) (lf 900803498022609030)) (node (lf 11611234443) (lf 1008906378532012067) (lf 1044953873959813188) (lf 11611234443)) (node (lf 48933166964745) (lf 112163071557696) (lf 48933166964745) (lf 48933166964745)) (node (lf 141302345474257) (lf 1071965573368102982) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 44533509398543) (lf 3490145) (lf 1153040261929697302) (lf 44533509398543)) (node (lf 16308936883) (lf 702640711941718032) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 963865983540903982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 1153011673687425032) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 734172511369134104) (lf 9002983975657512042532) (lf 1237015)) (node (lf 466999) (lf 112160387203096) (lf 466999) (lf 466999)) (node (lf 134704738771093) (lf 738675560167014408) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576181) (lf 7305550241306580729868) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 1153012773601722382) (lf 10000343173)) (node (lf 319523) (lf 16912769148) (lf 1098997064119550000) (lf 319523)) (node (lf 140750441922748) (lf 954848888547295260) (lf 140750441922748) (lf 140750441922748)) (node (lf 680011) (lf 1107975678689460260) (lf 680011) (lf 680011))) (node (node (lf 80999653353768227677749252) (lf 3547567) (lf 1044943975133790228) (lf 80999653353768227677749252)) (node (lf 90673421238059478307602444) (lf 918844288233209928) (lf 9002947965552190685254) (lf 90673421238059478307602444)) (node (lf 119311039013061) (lf 14227767374) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876131) (lf 129757942603884) (lf 1876131) (lf 1876131))) (node (node (lf 79724123619464) (lf 3482023) (lf 9076545771971115532324) (lf 79724123619464)) (node (lf 99517816152213) (lf 7379472327789397770256) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412305) (lf 7896161325630509187124) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906676909) (lf 127552476020744) (lf 15906676909) (lf 15906676909))) (node (node (lf 963870385950048390) (lf 954852741401444376) (lf 127554489286694) (lf 963870385950048390)) (node (lf 864792845495992472) (lf 7084360455804573614104) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 103367511432038939215151174) (lf 738675560435449868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805995245751) (lf 9002749775282748817420) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4764852231) (lf 3195157) (lf 7969876223440722624526) (lf 4764852231)) (node (lf 1026915284114751620) (lf 1008900885470511148) (lf 9002893914660080746552) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 116559775957036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389402717) (lf 108862053597232) (lf 8389402717) (lf 8389402717))) (node (node (lf 112710479093893) (lf 3391821) (lf 7305649325995941199894) (lf 112710479093893)) (node (lf 61026184060943) (lf 1008918479804039244) (lf 1153040265822011472) (lf 61026184060943)) (node (lf 5302231115) (lf 7822230229749414133804) (lf 5302231115) (lf 5302231115)) (node (lf 6778560549) (lf 7674476113383164837896) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944596496403) (lf 3383707) (lf 7969822192339821985828) (lf 15944596496403)) (node (lf 1499191) (lf 864770298527350800) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 8265060184905422045248) (lf 15101206729) (lf 15101206729)) (node (lf 16040911023) (lf 8707745983091911983112) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945329673) (lf 878301993364799516) (lf 8707800042780114944038) (lf 48929945329673)) (node (lf 1548443) (lf 7822338305145354944536) (lf 1548443) (lf 1548443)) (node (lf 8191327264458147414166) (lf 738675560569667598) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 1044936278015410188) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286739) (lf 140753998954686) (lf 1153040261258608652) (lf 286739)) (node (lf 972878684850651272) (lf 11543273516) (lf 1071957873766367280) (lf 972878684850651272)) (node (lf 12953559213) (lf 7527046286976412385308) (lf 12953559213) (lf 12953559213)) (node (lf 48933972287513) (lf 127553751908372) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 79791760533807327459983364) (lf 3408169) (lf 6789077440436839301140) (lf 79791760533807327459983364)) (node (lf 3288653833) (lf 918833285130903604) (lf 7674737355146901635140) (lf 3288653833)) (node (lf 118210990497927) (lf 117659824472116) (lf 118210990497927) (lf 118210990497927)) (node (lf 6376054863) (lf 891820488761327684) (lf 6376054863) (lf 6376054863))) (node (node (lf 95667176464518) (lf 3178841) (lf 9002839852772854530070) (lf 95667176464518)) (node (lf 3288719377) (lf 7084234350616960499728) (lf 140753864818804) (lf 3288719377)) (node (lf 112713566560397) (lf 8265105209906579554348) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577847527) (lf 8707538817509052563464) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108257235077) (lf 918813493921603600) (lf 9076689887159191650340) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 7084252369413516525592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 963886874261880910) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 9002983960264349253640) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7969732108252646506510) (lf 7158066364012550996100)) (node (lf 6509797401) (lf 13690830915) (lf 1098987168514752560) (lf 6509797401)) (node (lf 12819292335) (lf 7896071240443822080028) (lf 12819292335) (lf 12819292335)) (node (lf 1008925627905638600) (lf 140747891458070) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 11476770955) (lf 3522869) (lf 140747420860436) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 918839882200670272) (lf 1062977068562481220) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 123158187999296) (lf 48933703852041) (lf 48933703852041)) (node (lf 1153045214564942040) (lf 127557308735568) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 3288473613) (lf 3195235) (lf 1153051257046138902) (lf 3288473613)) (node (lf 8929043885775664726162) (lf 98965710602256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806735) (lf 9298167915131978907694) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 7305658325498614562824) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546404981246148614) (lf 10201096216) (lf 1071984265669754916) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 123155503644696) (lf 3825639449) (lf 3825639449)) (node (lf 134704470204565) (lf 882790748243132424) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 8707502790911056789516) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11074117765) (lf 3260685) (lf 972855590743572494) (lf 11074117765)) (node (lf 1400995) (lf 878297596391964716) (lf 134155988795440) (lf 1400995)) (node (lf 565315) (lf 7896161312436369653788) (lf 565315) (lf 565315)) (node (lf 1810635) (lf 882796796832153638) (lf 1810635) (lf 1810635))) (node (node (lf 86321394720907) (lf 3260741) (lf 8707800032884510294036) (lf 86321394720907)) (node (lf 103915460010125) (lf 954873077803057219) (lf 9002983994349209714758) (lf 103915460010125)) (node (lf 119310502109321) (lf 117661971955796) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892515) (lf 17181769883) (lf 1892515) (lf 1892515))) (node (node (lf 114358941237384) (lf 3449251) (lf 891802890870849572) (lf 114358941237384)) (node (lf 101716973625493) (lf 7084333429808762830864) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632502292552) (lf 8265006136212335362102) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104127590573) (lf 7231952413996934955016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759301653) (lf 1008895936929988632) (lf 8707691956389057855526) (lf 31337759301653)) (node (lf 499755) (lf 7896017195049270280216) (lf 499755) (lf 499755)) (node (lf 119311441748167) (lf 882790748511567884) (lf 119311441748167) (lf 119311441748167)) (node (lf 1112522164304265398) (lf 1044926382410612748) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9597689991) (lf 3277079) (lf 7674737325460087685134) (lf 9597689991)) (node (lf 3691372583) (lf 810743601377476654) (lf 7969885253729721565240) (lf 3691372583)) (node (lf 117111478853765) (lf 98967723868206) (lf 117111478853765) (lf 117111478853765)) (node (lf 6241820701) (lf 129752774836272) (lf 6241820701) (lf 6241820701))) (node (node (lf 7527046280383705464964) (lf 3539277) (lf 8781388851895389683734) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 138546787237955) (lf 140753059315792) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 8264961094718503436332) (lf 1679437) (lf 1679437)) (node (lf 15638241445) (lf 1152998479547695112) (lf 15638241445) (lf 15638241445))) (node (node (lf 46731190542357) (lf 734172510832263184) (lf 9002839860469435924516) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 900799095546380304) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229187940496) (lf 8265096213702441074752) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248936169) (lf 1153029265873731592) (lf 17248936169) (lf 17248936169))) (node (node (lf 48932092846089) (lf 900827138327379996) (lf 8781623047872106397734) (lf 48932092846089)) (node (lf 1466539) (lf 7896161310237346398232) (lf 1466539) (lf 1466539)) (node (lf 9076798001593970114710) (lf 882790748645785614) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050138345532) (lf 7969876222341210996748) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1204357) (lf 17249050849) (lf 9076861010750892507148) (lf 1204357)) (node (lf 1269899) (lf 13087653934) (lf 936856480001851440) (lf 1269899)) (node (lf 12685058205) (lf 7527055294175667142684) (lf 12685058205) (lf 12685058205)) (node (lf 5973286937) (lf 738675561106538518) (lf 5973286937) (lf 5973286937))) (node (node (lf 84122371432581) (lf 3391789) (lf 7305649324896429572116) (lf 84122371432581)) (node (lf 3825508361) (lf 954862082686738484) (lf 9002902928456405270596) (lf 3825508361)) (node (lf 8486466154191170060422) (lf 109963377180726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1843297) (lf 1062957274601717828) (lf 1843297) (lf 1843297))) (node (node (lf 1140973581) (lf 3391835) (lf 1044942875756363798) (lf 1140973581)) (node (lf 35737416605713) (lf 7895891089861657165840) (lf 1153056760375722092) (lf 35737416605713)) (node (lf 130306155323533) (lf 8264961095818015064110) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781927) (lf 738665108900970504) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136348821) (lf 954842291477438480) (lf 8707800041680603316260) (lf 117110136348821)) (node (lf 1515577) (lf 7895909108658213191704) (lf 1515577) (lf 1515577)) (node (lf 119311307530437) (lf 8265105231896812109908) (lf 119311307530437) (lf 119311307530437)) (node (lf 1108019665060905138) (lf 8781713103371979554824) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 9002749776382260445198) (lf 2483101701)) (node (lf 4362280977) (lf 1597518) (lf 1062963868517138480) (lf 4362280977)) (node (lf 4362592305) (lf 7896107269240841109532) (lf 4362592305) (lf 4362592305)) (node (lf 1008925627905540248) (lf 882795697320525860) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7453250302387237781643) (lf 3440955) (lf 1044936278552281108) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 954870336271843392) (lf 9003074065242245660740) (lf 59926672416805)) (node (lf 128106595147973) (lf 116561655005256) (lf 128106595147973) (lf 128106595147973)) (node (lf 843877) (lf 1107999867945271376) (lf 843877) (lf 843877))) (node (node (lf 5435957257) (lf 3195245) (lf 7231871364596804927524) (lf 5435957257)) (node (lf 64324987297813) (lf 112159850332176) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465358) (lf 7527136372163099492404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944845590604) (lf 8707610875103090622472) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 100615582834823) (lf 878300893584719896) (lf 9076861023945032040484) (lf 100615582834823)) (node (lf 4362543129) (lf 774702704026288152) (lf 4362543129) (lf 4362543129)) (node (lf 9002984002601856041108) (lf 127553751810056) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513849524) (lf 7969669056758351577100) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 13221798021) (lf 3244303) (lf 140747018207246) (lf 13221798021)) (node (lf 6778363941) (lf 918828887084204067) (lf 1108015258624950320) (lf 6778363941)) (node (lf 1614019) (lf 9298122869240100470812) (lf 1614019) (lf 1614019)) (node (lf 1826971) (lf 127554490163238) (lf 1826971) (lf 1826971))) (node (node (lf 112710479093899) (lf 3211591) (lf 1062977065341255700) (lf 112710479093899)) (node (lf 1062952877763674276) (lf 112161125417036) (lf 1108013064970485830) (lf 1062952877763674276)) (node (lf 128107132035209) (lf 138552827412566) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990851) (lf 1099009161364930670) (lf 1990851) (lf 1990851))) (node (node (lf 3422740499) (lf 3219847) (lf 1062939679261065252) (lf 3422740499)) (node (lf 134702859460757) (lf 8264925050528321617936) (lf 134702859460757) (lf 134702859460757)) (node (lf 12396644407632502259728) (lf 9298167919530025418806) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13503516619794991923246) (lf 8707691939896383438856) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5972893719) (lf 10940022812) (lf 9002893904764476096550) (lf 5972893719)) (node (lf 516139) (lf 864774696573861912) (lf 516139) (lf 516139)) (node (lf 122610110881943) (lf 127553751842828) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852466233) (lf 891789696731316236) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 10134610055) (lf 3490077) (lf 7969930266636251168782) (lf 10134610055)) (node (lf 127005875364007) (lf 918841538044854318) (lf 1153030368606601272) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 112161863598126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305045) (lf 17181138992) (lf 15101305045) (lf 15101305045))) (node (node (lf 1171471) (lf 3211601) (lf 7969741119849947774998) (lf 1171471)) (node (lf 131404458746023) (lf 1008922871206674499) (lf 1153052360450097232) (lf 131404458746023)) (node (lf 44535388872717) (lf 900814488709169196) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547845) (lf 7674485120582419595272) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840614172431630340) (lf 9664225296) (lf 7674728330355460833316) (lf 83418980840614172431630340)) (node (lf 105015777091735) (lf 918813494055895056) (lf 105015777091735) (lf 105015777091735)) (node (lf 16309199059) (lf 918844280381472840) (lf 16309199059) (lf 16309199059)) (node (lf 15906709713) (lf 8707754990291166740488) (lf 15906709713) (lf 15906709713))) (node (node (lf 101715094462601) (lf 89620667285532) (lf 1099005863568244774) (lf 101715094462601)) (node (lf 1548349) (lf 94568469331996) (lf 1548349) (lf 1548349)) (node (lf 5973401685) (lf 127553751859214) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609204256988) (lf 7674737324360576057356) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1204359) (lf 17248821441) (lf 6789077437138304417806) (lf 1204359)) (node (lf 103914386137229) (lf 13087719478) (lf 1098986069003108400) (lf 103914386137229)) (node (lf 16980091037) (lf 7527082315773431414812) (lf 16980091037) (lf 16980091037)) (node (lf 119311441764505) (lf 882790749182656534) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 684626317392527492) (lf 3522861) (lf 7231871355800711905300) (lf 684626317392527492)) (node (lf 1333096279248781320) (lf 1135006070465912884) (lf 1044949475913236548) (lf 1333096279248781320)) (node (lf 48933166964805) (lf 117659958689846) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345490649) (lf 140750642962500) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 26939175854089) (lf 3375457) (lf 1153030366324899862) (lf 26939175854089)) (node (lf 3691421747) (lf 6420169578360718196752) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 900815588220796974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108541542600) (lf 7674584199774221926408) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7822230220957885309074) (lf 1008885487811190800) (lf 1153035864822644772) (lf 7822230220957885309074)) (node (lf 3825655861) (lf 98966247473176) (lf 3825655861) (lf 3825655861)) (node (lf 121510599237829) (lf 698134917183275016) (lf 121510599237829) (lf 121510599237829)) (node (lf 8389566517) (lf 1153055654153191432) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 7305658328797149446158) (lf 4630618117)) (node (lf 1297071878934036496) (lf 14362894422) (lf 140751447654448) (lf 1297071878934036496)) (node (lf 141300197728441) (lf 7822338307344378200092) (lf 141300197728441) (lf 141300197728441)) (node (lf 761931) (lf 127554355945508) (lf 761931) (lf 761931))) (node (node (lf 24740957921293) (lf 3440961) (lf 7305793440084505690132) (lf 24740957921293)) (node (lf 90673421238059478307651620) (lf 1135012670153392192) (lf 1153056757691367492) (lf 90673421238059478307651620)) (node (lf 114912455614601) (lf 116561923440716) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892581) (lf 127557845606488) (lf 1892581) (lf 1892581))) (node (node (lf 79724190736521) (lf 3244399) (lf 1044926384021225508) (lf 79724190736521)) (node (lf 93091568007182266614972436) (lf 123154966773776) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53331750412365) (lf 7527172400960118521908) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726061) (lf 882780298319101960) (lf 15906726061) (lf 15906726061))) (node (node (lf 963853893275631750) (lf 900803493190197272) (lf 882796790993518630) (lf 963853893275631750)) (node (lf 106115288719513) (lf 783709903281045528) (lf 106115288719513) (lf 106115288719513)) (node (lf 65426915254343) (lf 140747891343368) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798679) (lf 7305649320498383061004) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2617319431) (lf 3375377) (lf 8781478919489890746382) (lf 2617319431)) (node (lf 125905692565637) (lf 94568939372588) (lf 7305793459875714990136) (lf 125905692565637)) (node (lf 1613893) (lf 105564659515436) (lf 1613893) (lf 1613893)) (node (lf 999920077649821850) (lf 1107976778201088038) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 95118293082253) (lf 3342663) (lf 6125057705276382412822) (lf 95118293082253)) (node (lf 1062952877763625100) (lf 954875276826345539) (lf 1153055658313941062) (lf 1062952877763625100)) (node (lf 8560226109437932765320) (lf 7527055302971760164908) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852630117) (lf 5534653800828964536328) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013723795) (lf 3441021) (lf 140748494602276) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 8264952072126085890064) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912724066449) (lf 8265042170506912530496) (lf 114912724066449) (lf 114912724066449)) (node (lf 1958119) (lf 7305793433487435923464) (lf 1958119) (lf 1958119))) (node (node (lf 1677893641) (lf 774704902311346204) (lf 1044943976341749798) (lf 1677893641)) (node (lf 94905178124558540946620442) (lf 900803493592891416) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116164807) (lf 140746883817484) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338862694456) (lf 1062926485121531916) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13355901063) (lf 3277089) (lf 1153035863346249742) (lf 13355901063)) (node (lf 1035927981531652258) (lf 954870335063883822) (lf 1153035866164822072) (lf 1035927981531652258)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 14832804045) (lf 127555698122808) (lf 14832804045) (lf 14832804045))) (node (node (lf 81605370723237347941498886) (lf 3391829) (lf 1098960780235505686) (lf 81605370723237347941498886)) (node (lf 1071961176664260774) (lf 1008923977362178134) (lf 1108013066178445400) (lf 1071961176664260774)) (node (lf 100344237589254090412032012) (lf 7822338316140471222316) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1892455) (lf 1152999579059339272) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235091) (lf 878296495001272336) (lf 9002893903664964468772) (lf 117108257235091)) (node (lf 135802102669463) (lf 963849490866487312) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309182611) (lf 1008916274136858696) (lf 16309182611) (lf 16309182611)) (node (lf 140753462198504) (lf 1153030365385375752) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 119307280490633) (lf 954848888547205148) (lf 1153052357631524902) (lf 119307280490633)) (node (lf 8389140541) (lf 105563585773596) (lf 8389140541) (lf 8389140541)) (node (lf 53332287348761) (lf 738675560972320788) (lf 53332287348761) (lf 53332287348761)) (node (lf 1139544861982818492) (lf 7969930265536739541004) (lf 1139544861982818492) (lf 1139544861982818492)))))) (node (node (node (node (node (lf 155653) (lf 16577847487) (lf 1044953870201716748) (lf 155653)) (node (lf 972878684850667668) (lf 1134992876326379548) (lf 972878680487821360) (lf 972878684850667668)) (node (lf 8389107757) (lf 117658213859356) (lf 8389107757) (lf 8389107757)) (node (lf 6510288981) (lf 891797948303196180) (lf 6510288981) (lf 6510288981))) (node (node (lf 40133852274697) (lf 3260711) (lf 1153052356020912142) (lf 40133852274697)) (node (lf 3825524773) (lf 864790095440904244) (lf 9076861034940148318264) (lf 3825524773)) (node (lf 98531217821732469624815622) (lf 112162266251316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980353181) (lf 140749836845083) (lf 16980353181) (lf 16980353181))) (node (node (lf 79174434898054) (lf 3359063) (lf 7969822184643240591382) (lf 79174434898054)) (node (lf 35737416622125) (lf 83572547584016) (lf 1153055659521900632) (lf 35737416622125)) (node (lf 114912724082885) (lf 1008900880974069804) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577798375) (lf 9002677715489687502856) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339658901) (lf 864780748316999696) (lf 8707755005684329529380) (lf 99516339658901)) (node (lf 135801968320663) (lf 85772107743256) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610133) (lf 8265096220299510841420) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 1153035862943596552) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1597579) (lf 3162371) (lf 7231862345302922264590) (lf 1597579)) (node (lf 8117414155484147122316) (lf 13422362691) (lf 127556636950576) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 7527136358968959959068) (lf 12953575607) (lf 12953575607)) (node (lf 123709622493337) (lf 1062934734277804054) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 900803498022609028) (lf 3424565) (lf 891794094777827348) (lf 900803498022609028)) (node (lf 15772000427) (lf 900825489529700416) (lf 8707836088069808390212) (lf 15772000427)) (node (lf 48933703852101) (lf 12885540928) (lf 48933703852101) (lf 48933703852101)) (node (lf 141302345441489) (lf 1098987171132375110) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1140957193) (lf 3514795) (lf 1108013061749260310) (lf 1140957193)) (node (lf 12282388627) (lf 8264843985735028801552) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 1008901980485697582) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 747672308155727880) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447000599) (lf 702645109250031640) (lf 9076770951952484466724) (lf 47832447000599)) (node (lf 3825655833) (lf 10201186328) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206597) (lf 747682759421771784) (lf 134705007206597) (lf 134705007206597)) (node (lf 134706483601589) (lf 7674485122781442850828) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11074084997) (lf 3178765) (lf 828740400520232974) (lf 11074084997)) (node (lf 417827) (lf 16912449603) (lf 1108004263508508720) (lf 417827)) (node (lf 140750441922744) (lf 963856087936253980) (lf 140750441922744) (lf 140750441922744)) (node (lf 104576584825608356753915930) (lf 140748495478820) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81000833945388945089052676) (lf 3178821) (lf 8707754996888236507156) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 109956397858851) (lf 1153035867104346182) (lf 95119232770189)) (node (lf 128107132035269) (lf 14362001486) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925351) (lf 130857454231662) (lf 1925351) (lf 1925351))) (node (node (lf 936828446616682632) (lf 3252619) (lf 1153012775078117412) (lf 936828446616682632)) (node (lf 134702322573461) (lf 7527046280379342618640) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395977) (lf 8265096207105371308084) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980484301) (lf 1062924286098276360) (lf 16980484301) (lf 16980484301))) (node (node (lf 1253401) (lf 954846689523949592) (lf 1098969576328527910) (lf 1253401)) (node (lf 101717040857240) (lf 7527082313574408159256) (lf 101717040857240) (lf 101717040857240)) (node (lf 103366625961301253300994070) (lf 747682759690207244) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781975) (lf 1153011673955860492) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2617434119) (lf 3277077) (lf 1044942875219492878) (lf 2617434119)) (node (lf 1026919682161262724) (lf 1008900880973979692) (lf 9076680890955053170744) (lf 1026919682161262724)) (node (lf 97926681115941660810297348) (lf 117659287601196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321693) (lf 114359611818032) (lf 6510321693) (lf 6510321693))) (node (node (lf 112711552966797) (lf 3440973) (lf 7674584207470803320854) (lf 112711552966797)) (node (lf 61026049777679) (lf 1135019264605519939) (lf 1062977069367787600) (lf 61026049777679)) (node (lf 15772262603) (lf 7896017206044386557996) (lf 15772262603) (lf 15772262603)) (node (lf 15906709733) (lf 7969624018563054534664) (lf 15906709733) (lf 15906709733))) (node (node (lf 29138736029715) (lf 107212852977692) (lf 1044936279626022948) (lf 29138736029715)) (node (lf 31339772698647) (lf 7822284257551779889168) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085524113) (lf 9298077853035035983936) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040960233) (lf 8781532959386884407304) (lf 16040960233) (lf 16040960233))) (node (node (lf 3825410057) (lf 864780749122306076) (lf 8781587019075087368230) (lf 3825410057)) (node (lf 1564851) (lf 954846689524039704) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061571222) (lf 747682759824424974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088513050675347548) (lf 8707691942095406694412) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140753462083774) (lf 140753058758668) (lf 77978150488493595035746308)) (node (lf 237595) (lf 13087637548) (lf 1098979471933243440) (lf 237595)) (node (lf 12953559197) (lf 7895981168451274506268) (lf 12953559197) (lf 12953559197)) (node (lf 5973385241) (lf 1062934734143586324) (lf 5973385241) (lf 5973385241))) (node (node (lf 84122371432583) (lf 3457321) (lf 8707538824106122330132) (lf 84122371432583)) (node (lf 3825524745) (lf 98961281540148) (lf 7969885260326791331908) (lf 3825524745)) (node (lf 1035945575462789314) (lf 123157382692916) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101321431) (lf 936856485035114564) (lf 15101321431) (lf 15101321431))) (node (node (lf 95667109314694) (lf 3277145) (lf 1153022669743390742) (lf 95667109314694)) (node (lf 35737416622097) (lf 7526956208386795044880) (lf 140753999036534) (lf 35737416622097)) (node (lf 130305886871693) (lf 9298122878036193493036) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911047) (lf 8781325793804024987656) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136316053) (lf 918841536031588368) (lf 1153030367264423972) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 7379400274593406222360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 1008923970718318670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 1153040260990173192) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1089541) (lf 3227907) (lf 1044925283033186318) (lf 1089541)) (node (lf 4362313745) (lf 13691805772) (lf 1107994367903711280) (lf 4362313745)) (node (lf 1564855) (lf 8265006121918684200988) (lf 1564855) (lf 1564855)) (node (lf 8265118743802991411352) (lf 747687708499165220) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 13624254603) (lf 3359031) (lf 7231952420594004721684) (lf 13624254603)) (node (lf 1417261) (lf 918841539252813888) (lf 1099005865581510724) (lf 1417261)) (node (lf 12101460473106039095364) (lf 138551351017536) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1153045214564942032) (lf 1062963871671484496) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5435957261) (lf 3228003) (lf 1153052356557783062) (lf 5435957261)) (node (lf 1482805) (lf 100065222246416) (lf 1482805) (lf 1482805)) (node (lf 61028197523471) (lf 7084369478396991160372) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792478765) (lf 7674593206973476683784) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10256777044238889312262) (lf 13087473688) (lf 1099005863434027044) (lf 10256777044238889312262)) (node (lf 466997) (lf 138548666662936) (lf 466997) (lf 466997)) (node (lf 9003002018649834406084) (lf 891797947497889800) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134705544077493) (lf 5534689831825006821388) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221601413) (lf 3293453) (lf 127552878673934) (lf 13221601413)) (node (lf 1466531) (lf 810742501865848876) (lf 135255500439600) (lf 1466531)) (node (lf 581699) (lf 8265096193911231774748) (lf 581699) (lf 581699)) (node (lf 1810587) (lf 891803996086911014) (lf 1810587) (lf 1810587))) (node (node (lf 95117487743115) (lf 3293509) (lf 1153035863748902932) (lf 95117487743115)) (node (lf 130304812884133) (lf 963880277192015939) (lf 1153040265150922822) (lf 130304812884133)) (node (lf 128106595131529) (lf 123159530176596) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990891) (lf 1071986464089030764) (lf 1990891) (lf 1990891))) (node (node (lf 114358941221000) (lf 3506553) (lf 936838887815643172) (lf 114358941221000)) (node (lf 134702591025317) (lf 7527055287578597376016) (lf 134702591025317) (lf 134702591025317)) (node (lf 101553310987325458780586000) (lf 8265060179407863906358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 139104127393965) (lf 7305739390291907379208) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 48929945346069) (lf 1134996726496591896) (lf 9002839861568947552294) (lf 48929945346069)) (node (lf 499739) (lf 8264952076524132401176) (lf 499739) (lf 499739)) (node (lf 135804250415315) (lf 891797947766325260) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986913369) (lf 8707610877302113878028) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 7969885230639977381902) (lf 10134560903)) (node (lf 6912598055) (lf 864786796906020910) (lf 1044943977549709368) (lf 6912598055)) (node (lf 125908377247941) (lf 100067235512366) (lf 125908377247941) (lf 125908377247941)) (node (lf 8389369933) (lf 130852286480432) (lf 8389369933) (lf 8389369933))) (node (node (lf 7527046286980976582794) (lf 3359055) (lf 9002749780780306956310) (lf 7527046286980976582794)) (node (lf 96218744414351) (lf 138551552344142) (lf 9003074071839315427408) (lf 96218744414351)) (node (lf 44535388921925) (lf 7896071249239915102252) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443613413) (lf 639585917098639368) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801155093) (lf 702640711203520528) (lf 9076626836764408348708) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 7822320286348798918672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728595) (lf 9298113881832055013440) (lf 1728595) (lf 1728595)) (node (lf 16040927441) (lf 7674737322161552801800) (lf 16040927441) (lf 16040927441))) (node (node (lf 84628054252196339615170568) (lf 918823944650850332) (lf 9002983976757023670310) (lf 84628054252196339615170568)) (node (lf 1466523) (lf 8265096191712208519192) (lf 1466523) (lf 1466523)) (node (lf 1777753) (lf 891797947900542990) (lf 1777753) (lf 1777753)) (node (lf 114852565098911132447113276) (lf 1044942875085275148) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335429) (lf 17249050817) (lf 1153051256375050252) (lf 1335429)) (node (lf 1286173) (lf 12080930868) (lf 972885277557686320) (lf 1286173)) (node (lf 16980091061) (lf 8264925057125391384604) (lf 16980091061) (lf 16980091061)) (node (lf 103971162662587912732344344) (lf 747682760361295894) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 110510650499205) (lf 3440941) (lf 7674584206371291693076) (lf 110510650499205)) (node (lf 3825606665) (lf 1008905283517022260) (lf 9076689904751377694788) (lf 3825606665)) (node (lf 1035945575395639430) (lf 112162400469046) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6510288977) (lf 1071964473856475204) (lf 6510288977) (lf 6510288977))) (node (node (lf 26939175854093) (lf 3440987) (lf 8707745990788493377558) (lf 26939175854093)) (node (lf 4362477585) (lf 8264825971336519286800) (lf 4362477585) (lf 4362477585)) (node (lf 130306960629957) (lf 864786791201767470) (lf 130306960629957) (lf 130306960629957)) (node (lf 15503777959) (lf 6789140484234552836104) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283269) (lf 954870333050617872) (lf 8781587017975575740452) (lf 117110136283269)) (node (lf 35737953558581) (lf 8264843990133075312664) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311307530389) (lf 9298122900026426048596) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 9076861008551869251592) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 9076536752677232869390) (lf 4630585349)) (node (lf 6509764625) (lf 14227767363) (lf 1071971067906097200) (lf 6509764625)) (node (lf 4362543153) (lf 8265042150715703230492) (lf 4362543153) (lf 4362543153)) (node (lf 1008925627771322520) (lf 891802896575283236) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 1155085) (lf 3350935) (lf 8707691946493453205524) (lf 1155085)) (node (lf 59926672416781) (lf 963877535526600768) (lf 9076861041537218084932) (lf 59926672416781)) (node (lf 110514274869385) (lf 117661166649416) (lf 110514274869385) (lf 110514274869385)) (node (lf 827427) (lf 140751447654427) (lf 827427) (lf 827427))) (node (node (lf 44533509398537) (lf 3309933) (lf 7305658340891777351716) (lf 44533509398537)) (node (lf 93089501971846011145191444) (lf 9664315408) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929432590) (lf 7822284277342989189172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429720636300764741676) (lf 9002758780282980319240) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118207768879239) (lf 878301993096364056) (lf 1153055656032239652) (lf 118207768879239)) (node (lf 466969) (lf 7822194189957278826520) (lf 466969) (lf 466969)) (node (lf 9003002017000365523092) (lf 1062934733338279944) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 738667307924226060) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 7231862348606289805445) (lf 3260687) (lf 7305739393590442262542) (lf 7231862348606289805445)) (node (lf 88255274414894044026257412) (lf 918828892922937388) (lf 140753461166128) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 9298167905236374257692) (lf 1630403) (lf 1630403)) (node (lf 1728715) (lf 1062940781927301158) (lf 1728715) (lf 1728715))) (node (node (lf 86321394720901) (lf 3227975) (lf 1099005862360285204) (lf 86321394720901)) (node (lf 1062944631225090188) (lf 112155421147203) (lf 140753059233862) (lf 1062944631225090188)) (node (lf 128107668906121) (lf 138553498501216) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990819) (lf 140753461534830) (lf 1990819) (lf 1990819))) (node (node (lf 10134659219) (lf 3375485) (lf 1071946878650023972) (lf 10134659219)) (node (lf 134702322458773) (lf 7084360451406527102992) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632368042000) (lf 900825483825446976) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1648378493358686254) (lf 8781478916191355863048) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 31337759301641) (lf 10469531676) (lf 9076680881059448520742) (lf 31337759301641)) (node (lf 516123) (lf 7822284261949826400280) (lf 516123) (lf 516123)) (node (lf 135804250415303) (lf 1062934733606715404) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716105818200) (lf 936825693676109836) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 11208351879) (lf 3522845) (lf 1044949472289357838) (lf 11208351879)) (node (lf 127005338427527) (lf 95668451000366) (lf 1044949475107930168) (lf 127005338427527)) (node (lf 8412634141899923931268) (lf 11677581358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305037) (lf 882806692436803640) (lf 15101305037) (lf 15101305037))) (node (node (lf 43433863553039) (lf 3244369) (lf 828744798566744086) (lf 43433863553039)) (node (lf 131403384938639) (lf 1008922877850550356) (lf 1153055658985029712) (lf 131403384938639)) (node (lf 59928820162573) (lf 7896107278036934131756) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443547813) (lf 7969633025762309292040) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980840616371656237060) (lf 13087408144) (lf 7969876235535350530084) (lf 83418980840616371656237060)) (node (lf 135802505339063) (lf 7822338300747308433424) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916691) (lf 7822338331533634011208) (lf 14295916691) (lf 14295916691)) (node (lf 17248919761) (lf 8781541966586139164680) (lf 17248919761) (lf 17248919761))) (node (node (lf 119307280507017) (lf 85767142006812) (lf 1108013062823002150) (lf 119307280507017)) (node (lf 4362575925) (lf 95667980976156) (lf 4362575925) (lf 4362575925)) (node (lf 48934106603545) (lf 1062934733740933134) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153060609204256956) (lf 7969885229540465754124) (lf 1153060609204256956) (lf 1153060609204256956))))) (node (node (node (node (lf 1335431) (lf 17249050849) (lf 7674521152677973508110) (lf 1335431)) (node (lf 846763051944411276) (lf 12886237248) (lf 1107993268392067120) (lf 846763051944411276)) (node (lf 9298023808193998979228) (lf 8264952078723155656732) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709622509769) (lf 891797948437413910) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 7379382255801213173892) (lf 3359023) (lf 7674593213570546450452) (lf 7379382255801213173892)) (node (lf 1333096279248764936) (lf 864791194952532022) (lf 8707800059272789360708) (lf 1333096279248764936)) (node (lf 40136939708425) (lf 123157516910646) (lf 40136939708425) (lf 40136939708425)) (node (lf 141302345490641) (lf 936857584546742342) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 44531361898505) (lf 3408225) (lf 8707800033984021921814) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 6641530507245635469328) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117504253868195217548) (lf 7822338317239982850094) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 7969732104954111623176) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230218758660702340) (lf 1134996725959720976) (lf 1044953871812329508) (lf 7822230218758660702340)) (node (lf 4362543159) (lf 100065759117336) (lf 4362543159) (lf 4362543159)) (node (lf 121510599237781) (lf 698136016694919176) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852433461) (lf 6051171644292049518604) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630683653) (lf 3211529) (lf 7674593210272011567118) (lf 4630683653)) (node (lf 1297089471120080912) (lf 15033720928) (lf 127557845057584) (lf 1297089471120080912)) (node (lf 106115624304824) (lf 7896125283639350624284) (lf 106115624304824) (lf 106115624304824)) (node (lf 761883) (lf 1062939682415673380) (lf 761883) (lf 761883))) (node (node (lf 42333143965709) (lf 3473729) (lf 7969876226739257507860) (lf 42333143965709)) (node (lf 90673421184014633310388236) (lf 1135014321366990912) (lf 7969930297422576746566) (lf 90673421184014633310388236)) (node (lf 128107668906183) (lf 117661435084876) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925349) (lf 1062968269717995608) (lf 1925349) (lf 1925349))) (node (node (lf 114908697059469) (lf 3285391) (lf 8707610890496253411364) (lf 114908697059469)) (node (lf 93091568025198314593222676) (lf 138548129792016) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535523155985) (lf 7822338320538517733428) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127639725) (lf 891787497708060680) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963870386017198226) (lf 918817891968114712) (lf 891803990382477350) (lf 963870386017198226)) (node (lf 106115288703129) (lf 7895990173451506008088) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106488855) (lf 698136016963354636) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 7674584201973245181964) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4764803079) (lf 3408145) (lf 9002839848374808018958) (lf 4764803079)) (node (lf 125906229436549) (lf 94563235029036) (lf 7674728341350577111096) (lf 125906229436549)) (node (lf 46734412161093) (lf 109962706092076) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810525) (lf 140748629434406) (lf 1810525) (lf 1810525))) (node (node (lf 112710479126669) (lf 3408201) (lf 738672805482364950) (lf 112710479126669)) (node (lf 1433647) (lf 963882476215304259) (lf 1044953874765119568) (lf 1433647)) (node (lf 8560262138234951729288) (lf 783720898397323308) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693637) (lf 630578717843881992) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161207443) (lf 3473789) (lf 7231952429390097743908) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 9297969740255699828752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206733) (lf 918839882334961728) (lf 15101206733) (lf 15101206733)) (node (lf 16040911023) (lf 7674728314962298044424) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410069) (lf 783715955829489692) (lf 8781541983078813581350) (lf 3825410069)) (node (lf 1564861) (lf 7822320290746845429784) (lf 1564861) (lf 1564861)) (node (lf 135804653068487) (lf 140746884603916) (lf 135804653068487) (lf 135804653068487)) (node (lf 206716105588792) (lf 1098955282677366796) (lf 206716105588792) (lf 206716105588792)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 1044953870335934478) (lf 13356032135)) (node (lf 1035923583015338118) (lf 1008901984982138926) (lf 1044953873154506808) (lf 1035923583015338118)) (node (lf 47834058006599) (lf 138550143057966) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353237) (lf 1062950677531951160) (lf 16980353237) (lf 16980353237))) (node (node (lf 9961593105863934074886) (lf 3424597) (lf 140747555078166) (lf 9961593105863934074886)) (node (lf 1071952929991475342) (lf 1135024762163740739) (lf 140753059381336) (lf 1071952929991475342)) (node (lf 100344827885064449117683724) (lf 7896125292435443646508) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927751) (lf 5534689829625983565832) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516339626131) (lf 810737552788455440) (lf 1153029267752779812) (lf 99516339626131)) (node (lf 100617327796375) (lf 8265096187314162008080) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929188018558074372242) (lf 8265096218100487585864) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 130857723298000) (lf 7969930263337716285448) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 119309428007061) (lf 954870333855924252) (lf 1153055656166457382) (lf 119309428007061)) (node (lf 4094074925) (lf 109961632350236) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 747682760227078164) (lf 5973401673) (lf 5973401673)) (node (lf 17249001711) (lf 1044949472155140108) (lf 17249001711) (lf 17249001711)))))) (node (node (node (node (node (lf 90119) (lf 140753999085790) (lf 8707836057283482812428) (lf 90119)) (node (lf 7969822186296669536392) (lf 1135014318951071772) (lf 127555697311792) (lf 7969822186296669536392)) (node (lf 8389107741) (lf 123155772080156) (lf 8389107741) (lf 8389107741)) (node (lf 53332287332377) (lf 936833944576983060) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 4899086345) (lf 3309863) (lf 1153055654555844622) (lf 4899086345)) (node (lf 2617548809) (lf 878307492533633076) (lf 9003083065844430651448) (lf 2617548809)) (node (lf 98531217821735768159698950) (lf 12080234548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6510338135) (lf 140749837656120) (lf 6510338135) (lf 6510338135))) (node (node (lf 783705509597364358) (lf 3408215) (lf 8707691947592964833302) (lf 783705509597364358)) (node (lf 26941189365777) (lf 6346364587667236257808) (lf 1108015266275442796) (lf 26941189365777)) (node (lf 114912724082829) (lf 7896161321232462676012) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257863) (lf 6789077433839769534472) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525703317) (lf 864770297789153296) (lf 8781541981979301953572) (lf 117108525703317)) (node (lf 7010591510958326464662) (lf 6346382606463792283672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 9298113888429124780108) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 1044953869933281288) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1335443) (lf 3187075) (lf 7305649321597894688782) (lf 1335443)) (node (lf 1946361873) (lf 13423370312) (lf 1062958370958917680) (lf 1946361873)) (node (lf 12953575599) (lf 864776895597117468) (lf 12953575599) (lf 12953575599)) (node (lf 119311307448473) (lf 1071941933532561430) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1006739467) (lf 3473717) (lf 936830091722620948) (lf 1006739467)) (node (lf 11745452171) (lf 900827140743299136) (lf 9002983993249698086980) (lf 11745452171)) (node (lf 44535120437257) (lf 116561118134336) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445746397716005191888) (lf 140750776483867) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 26939175837705) (lf 3539297) (lf 140753058840598) (lf 26939175837705)) (node (lf 16308953267) (lf 94567664025616) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806791) (lf 8265096203806836424750) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943787) (lf 6789149491433807593480) (lf 16040943787) (lf 16040943787))) (node (node (lf 10256632912558071889926) (lf 878287699444989976) (lf 1153040262869221412) (lf 10256632912558071889926)) (node (lf 4362543157) (lf 116558433779736) (lf 4362543157) (lf 4362543157)) (node (lf 121510330671253) (lf 85221278351368) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 7969633027961332547596) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 891790796242944014) (lf 13221568645)) (node (lf 1351843) (lf 16913031292) (lf 140751984590896) (lf 1351843)) (node (lf 140750441906360) (lf 1008892084881047580) (lf 140750441906360) (lf 140750441906360)) (node (lf 1827037) (lf 91269867372582) (lf 1827037) (lf 1827037))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 1153030366190682132) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 109956397858883) (lf 1044953874094030918) (lf 130303739125925)) (node (lf 114912455598217) (lf 15033172046) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990887) (lf 134155989114996) (lf 1990887) (lf 1990887))) (node (node (lf 936828446616682632) (lf 3408249) (lf 828752495148138532) (lf 936828446616682632)) (node (lf 103916265447573) (lf 774698305979777040) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535388905489) (lf 8265105214304626065460) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980484269) (lf 1098953083654111240) (lf 16980484269) (lf 16980484269))) (node (node (lf 1677910037) (lf 954870333587488792) (lf 140748628820006) (lf 1677910037)) (node (lf 105565532897432) (lf 810731501045317656) (lf 105565532897432) (lf 105565532897432)) (node (lf 103367511432038939215151126) (lf 85221546786828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 747674507178983436) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764917767) (lf 3162391) (lf 8781532962685419290638) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 1153029269094957112) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 123156845821996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6241820749) (lf 118757658394672) (lf 6241820749) (lf 6241820749))) (node (node (lf 6346382602072256233604) (lf 3457357) (lf 7969732112650693017622) (lf 6346382602072256233604)) (node (lf 91276186993368266130636814) (lf 117653516173379) (lf 1099005866386817104) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 8264952087519248678956) (lf 13758980235) (lf 13758980235)) (node (lf 16443580645) (lf 1044912088490803208) (lf 16443580645) (lf 16443580645))) (node (node (lf 46731190509587) (lf 684626312694005776) (lf 8707691955289546227748) (lf 46731190509587)) (node (lf 65424767508519) (lf 8265006115321614434320) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027399313) (lf 1008911876090347584) (lf 14027399313) (lf 14027399313)) (node (lf 17248936173) (lf 9002893888271801679880) (lf 17248936173) (lf 17248936173))) (node (node (lf 5972893705) (lf 878307490923020316) (lf 1153035864956862502) (lf 5972893705)) (node (lf 1564843) (lf 963853888912998424) (lf 1564843) (lf 1564843)) (node (lf 9076770979996205891734) (lf 85221681004558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347516) (lf 1153022669072302092) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1106053) (lf 135255903944894) (lf 8781713105571002810380) (lf 1106053)) (node (lf 1286299) (lf 11678277678) (lf 140749836845104) (lf 1286299)) (node (lf 16980123837) (lf 8264916049926136627228) (lf 16980123837) (lf 16980123837)) (node (lf 6510288969) (lf 1071941933398343700) (lf 6510288969) (lf 6510288969))) (node (node (lf 110510650499207) (lf 3522857) (lf 738671705970737172) (lf 110510650499207)) (node (lf 3825606693) (lf 107214463942708) (lf 1044943978355015748) (lf 3825606693)) (node (lf 963880284776317062) (lf 138550545711156) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1843423) (lf 972885282054144068) (lf 1843423) (lf 1843423))) (node (node (lf 1187857) (lf 3342681) (lf 7305793441184017317910) (lf 1187857)) (node (lf 4362477613) (lf 684626313432203280) (lf 9076870070726705397868) (lf 4362477613)) (node (lf 130306155323589) (lf 9298167914032467279916) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911015) (lf 1153003977105915912) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626117) (lf 79170072240144) (lf 7969930278730879074340) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 7526974227183351070744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974708232082422267924) (lf 1135024762163740750) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880275) (lf 1062977064535949320) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 872488965) (lf 3260675) (lf 8707601871202370748430) (lf 872488965)) (node (lf 6509797393) (lf 1335374) (lf 140750776483888) (lf 6509797393)) (node (lf 1564847) (lf 9298023790048298139676) (lf 1564847) (lf 1564847)) (node (lf 1008925627905638552) (lf 90170355744804) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 11476787339) (lf 3359035) (lf 7305739396888977145876) (lf 11476787339)) (node (lf 59926403964965) (lf 107215269249088) (lf 1108013064836268100) (lf 59926403964965)) (node (lf 99135164195684672269221896) (lf 112163608428616) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1153045214564909264) (lf 1071971070926241872) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 44533509398541) (lf 3260771) (lf 747687701318516772) (lf 44533509398541)) (node (lf 64324987412517) (lf 105562780467216) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929465414) (lf 819754093462863924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792429613) (lf 7969741112153366380552) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 100615582834835) (lf 774708756306296856) (lf 1108013062688784420) (lf 100615582834835)) (node (lf 3825639449) (lf 7084324427007554584600) (lf 3825639449) (lf 3825639449)) (node (lf 8117540287063797563540) (lf 936833943771676680) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980628) (lf 6051207673089068548108) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11074183301) (lf 3162383) (lf 1062927584633159694) (lf 11074183301)) (node (lf 1351717) (lf 864785697394393132) (lf 17181769776) (lf 1351717)) (node (lf 614467) (lf 9298113862040845713436) (lf 614467) (lf 614467)) (node (lf 1827027) (lf 936839992360697894) (lf 1827027) (lf 1827027))) (node (node (lf 112709673787531) (lf 3342661) (lf 1044953870738587668) (lf 112709673787531)) (node (lf 130303739076749) (lf 1135017065582231619) (lf 1062977068696698950) (lf 130303739076749)) (node (lf 128107668971721) (lf 138552693194836) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925315) (lf 1099008061853302892) (lf 1925315) (lf 1925315))) (node (node (lf 1204243) (lf 3539321) (lf 972867685371478052) (lf 1204243)) (node (lf 134702591025301) (lf 783705505234534416) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396576851988690042896) (lf 8265096208204882935862) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9298226494919463764140) (lf 7674674271766769500168) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1677910025) (lf 1134990677303123992) (lf 7305793449980110340134) (lf 1677910025)) (node (lf 1007677) (lf 7084369463003828371480) (lf 1007677) (lf 1007677)) (node (lf 119311441748119) (lf 936833944040112140) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913337) (lf 828739301008605196) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 11208302727) (lf 3391773) (lf 1044943974731137038) (lf 11208302727)) (node (lf 88859811120685952352403462) (lf 900815593925050414) (lf 8781541992974418231352) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 105564793733166) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241755165) (lf 134150821412912) (lf 6241755165) (lf 6241755165))) (node (node (lf 7527046286980775231620) (lf 3457359) (lf 9076536757075279380502) (lf 7527046286980775231620)) (node (lf 131403384971431) (lf 963886881576763476) (lf 9076861048134287851600) (lf 131403384971431)) (node (lf 59928551710789) (lf 8265006130714777223212) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676933) (lf 7231763262812585050120) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801187861) (lf 9663963152) (lf 1153022670682914852) (lf 46732801187861)) (node (lf 101717107957927) (lf 7896107262643771342864) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167571) (lf 8265105220901695832128) (lf 5839167571) (lf 5839167571)) (node (lf 17248936145) (lf 7969885227341442498568) (lf 17248936145) (lf 17248936145))) (node (node (lf 84122774184073) (lf 918820090991370268) (lf 9076770953051996094502) (lf 84122774184073)) (node (lf 1400987) (lf 8265105198911463276568) (lf 1400987) (lf 1400987)) (node (lf 53332287348821) (lf 936833944174329870) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224719069) (lf 9002893890470824935436) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1597573) (lf 2105569) (lf 6051198666989325418510) (lf 1597573)) (node (lf 1946329101) (lf 12080144436) (lf 127556502716464) (lf 1946329101)) (node (lf 12684992669) (lf 7084360458003596869660) (lf 12684992669) (lf 12684992669)) (node (lf 123709622509781) (lf 85222217875478) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 110511187370117) (lf 3457325) (lf 1044925283435839508) (lf 110511187370117)) (node (lf 1333096279248781348) (lf 1008905279020490804) (lf 1153030369411907652) (lf 1333096279248781348)) (node (lf 1646665) (lf 12214452278) (lf 1646665) (lf 1646665)) (node (lf 12986944728738600517712) (lf 1098986071620747332) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44531361898509) (lf 3490139) (lf 1153029266813255702) (lf 44531361898509)) (node (lf 11215908654132681342992) (lf 85771570872336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121509793800333) (lf 7896071250339426730030) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257865) (lf 7231862342004387381256) (lf 15638257865) (lf 15638257865))) (node (node (lf 6641530511650192507012) (lf 963849490866135056) (lf 9002947946860493013028) (lf 6641530511650192507012)) (node (lf 3825655861) (lf 94568200896536) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319301) (lf 9298167936022699835476) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389566579) (lf 1153051256106614792) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1153011674090078222) (lf 1409392645)) (node (lf 6510092313) (lf 14228676692) (lf 1098992666072973360) (lf 6510092313)) (node (lf 11806208975238779568176) (lf 9298059818845317169180) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778333) (lf 936838892849070116) (lf 778333) (lf 778333))) (node (node (lf 24740957888523) (lf 3375425) (lf 9002839851673342902292) (lf 24740957888523)) (node (lf 59926403915789) (lf 1008911876090257472) (lf 1153051260133146692) (lf 59926403915789)) (node (lf 119311039013063) (lf 123158724870216) (lf 119311039013063) (lf 119311039013063)) (node (lf 843811) (lf 140751448268880) (lf 843811) (lf 843811))) (node (node (lf 5436219409) (lf 3342701) (lf 7674593222366639472676) (lf 5436219409)) (node (lf 93091568025198314593337380) (lf 116557896908816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 8265006135112823734324) (lf 1712209) (lf 1712209)) (node (lf 16980484331) (lf 1153012773199069192) (lf 16980484331) (lf 16980484331))) (node (node (lf 118209782161559) (lf 864780748853870616) (lf 1153056755543883812) (lf 118209782161559)) (node (lf 106115288719541) (lf 7895981166252251250712) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002018649834291348) (lf 1071941932593037320) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041811574325428) (lf 6789140486433576091660) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1105927) (lf 3293455) (lf 7674674275065304383502) (lf 1105927)) (node (lf 99517413499013) (lf 918828887084392492) (lf 140753863868464) (lf 99517413499013)) (node (lf 1663171) (lf 95669054717996) (lf 1663171) (lf 1663171)) (node (lf 1728667) (lf 1071947981182058534) (lf 1728667) (lf 1728667))) (node (node (lf 95117487743109) (lf 3260743) (lf 9076861015148939018260) (lf 95117487743109)) (node (lf 1062952877763674252) (lf 112163272900684) (lf 9076861042636729712710) (lf 1062952877763674252)) (node (lf 8560262142083443769540) (lf 6641611587432091074604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8929278100447367282850) (lf 5239505895649074839560) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 12013707411) (lf 3391869) (lf 1098968476816900132) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 7527082309176361648144) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 7822320312737077985344) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958123) (lf 9002839845076273135624) (lf 1958123) (lf 1958123))) (node (node (lf 48929945346057) (lf 13087506460) (lf 1153029267886997542) (lf 48929945346057)) (node (lf 417835) (lf 7896071238244798824472) (lf 417835) (lf 417835)) (node (lf 119311441649815) (lf 1071941932861472780) (lf 119311441649815) (lf 119311441649815)) (node (lf 206716105818168) (lf 972854491231944716) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 13355835527) (lf 3178785) (lf 8707800029585975410702) (lf 13355835527)) (node (lf 127005875298439) (lf 107214061289518) (lf 8781587028970692018232) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 116559910174766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980386013) (lf 891813891691561016) (lf 16980386013) (lf 16980386013))) (node (node (lf 9961448974183116652550) (lf 3342673) (lf 891795194289455126) (lf 9961448974183116652550)) (node (lf 131404458745999) (lf 1135023665269669972) (lf 1062977069904658520) (lf 131404458745999)) (node (lf 59928551661581) (lf 8265042159511796252716) (lf 59928551661581) (lf 59928551661581)) (node (lf 15369543845) (lf 1044913188002447368) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321931657363) (lf 774708755769425936) (lf 1044942876695887908) (lf 86321931657363)) (node (lf 101717107859607) (lf 7896125277042280857616) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 8265060189303468556360) (lf 16309215443) (lf 16309215443)) (node (lf 17248886993) (lf 9002902895471056437256) (lf 17248886993) (lf 17248886993))) (node (node (lf 119309428007063) (lf 107212853329948) (lf 140753058971686) (lf 119309428007063)) (node (lf 4362575917) (lf 98966515908636) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348809) (lf 1071941932995690510) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153060609204125884) (lf 1044943974596919308) (lf 1153060609204125884) (lf 1153060609204125884))))) (node (node (node (node (lf 1597575) (lf 17249050817) (lf 6125057700878335901710) (lf 1597575)) (node (lf 990878240020267148) (lf 12885450816) (lf 140750642249776) (lf 990878240020267148)) (node (lf 4362592311) (lf 7822239228152575868956) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509721) (lf 936833944711200790) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 900799099506311300) (lf 3309873) (lf 1044926382947483668) (lf 900799099506311300)) (node (lf 3154485291) (lf 878307492667850806) (lf 9002947964452679057476) (lf 3154485291)) (node (lf 48933703852103) (lf 138550679928886) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709890961617) (lf 127556637646918) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 3288473615) (lf 3440993) (lf 1153035863883120662) (lf 3288473615)) (node (lf 12282405043) (lf 7084252365015470014480) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 8265060175009817395246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 8707601867903835865096) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957683957892) (lf 1134986279256612880) (lf 8707836070477622345764) (lf 7822230220957683957892)) (node (lf 4362543159) (lf 105563317338136) (lf 4362543159) (lf 4362543159)) (node (lf 134704738771141) (lf 698139315229851656) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 639588116121894924) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630814725) (lf 3227913) (lf 7969741115451901263886) (lf 4630814725)) (node (lf 1297089473536000016) (lf 15033172035) (lf 1062968266563715120) (lf 1297089473536000016)) (node (lf 1153027620231151800) (lf 8265060165114212745244) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778323) (lf 1071946881670430756) (lf 778323) (lf 778323))) (node (node (lf 42334217707533) (lf 3506497) (lf 1044942875622146068) (lf 42334217707533)) (node (lf 90673421238059478307651596) (lf 918844280247222307) (lf 1044949476047454278) (lf 90673421238059478307651596)) (node (lf 119310502125705) (lf 123158993305676) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990885) (lf 140751984590875) (lf 1990885) (lf 1990885))) (node (node (lf 114908697059465) (lf 3309935) (lf 8781397866791225835556) (lf 114908697059465)) (node (lf 101716973740197) (lf 6641602564839673528336) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412361) (lf 8265060178308352278580) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484325) (lf 936823494652854280) (lf 16980484325) (lf 16980484325))) (node (node (lf 7896026202252887867526) (lf 918841536568459288) (lf 936839987327270950) (lf 7896026202252887867526)) (node (lf 864792845495992472) (lf 8264925054926368129048) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426915254295) (lf 698139315498287116) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880279) (lf 7969732107153134878732) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1543626759) (lf 3440913) (lf 7305793436785970806798) (lf 1543626759)) (node (lf 810742502000967812) (lf 107213927071788) (lf 1044942878038065208) (lf 810742502000967812)) (node (lf 97926681115943860034904130) (lf 112161729380396) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510321749) (lf 101165472088112) (lf 6510321749) (lf 6510321749))) (node (node (lf 112711552868493) (lf 3457353) (lf 6789140491931134230550) (lf 112711552868493)) (node (lf 26941189316623) (lf 1008918477656555596) (lf 8707836094666878156880) (lf 26941189316623)) (node (lf 8560262142083443769480) (lf 7895990184446622285868) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693605) (lf 7231754255613330292744) (lf 7315693605) (lf 7315693605))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7305739405685070168100) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 8264961079325340647440) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556881) (lf 7822338327135587500096) (lf 123709085556881) (lf 123709085556881)) (node (lf 1958063) (lf 7969876220142187741192) (lf 1958063) (lf 1958063))) (node (node (lf 5972893717) (lf 810737553593761820) (lf 1153030367398641702) (lf 5972893717)) (node (lf 1548467) (lf 7896107267041817853976) (lf 1548467) (lf 1548467)) (node (lf 135804116066455) (lf 698139315632504846) (lf 135804116066455) (lf 135804116066455)) (node (lf 206715971371064) (lf 140746883989516) (lf 206715971371064) (lf 206715971371064)))) (node (node (node (lf 7305658333200028598407) (lf 3326245) (lf 8781623034677966864398) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 1135002774548742190) (lf 9002983986652628320312) (lf 1035927981061849222)) (node (lf 98531217821735768226848834) (lf 100067638165556) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 14832803997) (lf 1071957876786708536) (lf 14832803997) (lf 14832803997))) (node (node (lf 96216999387275) (lf 3473749) (lf 7231952421693516349462) (lf 96216999387275)) (node (lf 1071961176664260750) (lf 1135030262339436640) (lf 9003074076237361938520) (lf 1071961176664260750)) (node (lf 100344827939109294114947084) (lf 8265060173910305767468) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798663) (lf 666607514862911496) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525670547) (lf 810727102260609040) (lf 7674737337554715590692) (lf 117108525670547)) (node (lf 135801968418983) (lf 9298113855443775946768) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 8265105225299742343240) (lf 1744981) (lf 1744981)) (node (lf 140753462198480) (lf 1044949471886704648) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 119309428007049) (lf 963856087936163868) (lf 882806686598234160) (lf 119309428007049)) (node (lf 4094074909) (lf 112160655638556) (lf 4094074909) (lf 4094074909)) (node (lf 48934106505241) (lf 85222083657748) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249001695) (lf 8707800028486463782924) (lf 17249001695) (lf 17249001695)))))) (node (node (node (node (node (lf 155659) (lf 140753999085758) (lf 9002983962463372509196) (lf 155659)) (node (lf 972878684850667656) (lf 11544059948) (lf 1062950674377408560) (lf 972878684850667656)) (node (lf 12953559221) (lf 138548935098396) (lf 12953559221) (lf 12953559221)) (node (lf 5973385289) (lf 972862741596012564) (lf 5973385289) (lf 5973385289))) (node (node (lf 4899151881) (lf 3326247) (lf 6051207677487115059220) (lf 4899151881)) (node (lf 3825606695) (lf 900827139937992756) (lf 1153055657374416952) (lf 3825606695)) (node (lf 127008023060679) (lf 116560312827956) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510338127) (lf 140749837393976) (lf 6510338127) (lf 6510338127))) (node (node (lf 95667176464522) (lf 3473751) (lf 8781478923887937257494) (lf 95667176464522)) (node (lf 4362477615) (lf 6420151563962208682000) (lf 140753327947884) (lf 4362477615)) (node (lf 130305886871749) (lf 8265096202707324796972) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257831) (lf 7969669054559328321544) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516071190661) (lf 878307490117713936) (lf 9002902910864219226148) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 6420169582758764707864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 9298122895628379537484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 8707836055084459556872) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597587) (lf 3195139) (lf 7674584203072756809742) (lf 1597587)) (node (lf 4362313753) (lf 13691543628) (lf 1071965570347876400) (lf 4362313753)) (node (lf 1581247) (lf 7822284264148849655836) (lf 1581247) (lf 1581247)) (node (lf 123709622395033) (lf 1098963531296833558) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 9597722763) (lf 3506485) (lf 127553281327124) (lf 9597722763)) (node (lf 15772016811) (lf 918839888039215168) (lf 1153040265016705092) (lf 15772016811)) (node (lf 48933166948361) (lf 117660629778496) (lf 48933166948361) (lf 48933166948361)) (node (lf 1013431976714764496) (lf 140750777180230) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 44531361882121) (lf 3162467) (lf 9076861016248450646038) (lf 44531361882121)) (node (lf 16308920467) (lf 95667175669776) (lf 16308920467) (lf 16308920467)) (node (lf 44535523106831) (lf 8265105211006091182126) (lf 44535523106831) (lf 44535523106831)) (node (lf 1071986469458493610) (lf 7231871349203642138632) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10256777027746147745798) (lf 10939990040) (lf 1062977066414997540) (lf 10256777027746147745798)) (node (lf 4362543157) (lf 117657945423896) (lf 4362543157) (lf 4362543157)) (node (lf 134705007206549) (lf 828747552714588168) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461493) (lf 1044913188270882828) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 936826793187737614) (lf 10000375941)) (node (lf 1368227) (lf 783720904101576748) (lf 129757942218800) (lf 1368227)) (node (lf 1597507) (lf 1134992876326469660) (lf 1597507) (lf 1597507)) (node (lf 1810643) (lf 828753601303609382) (lf 1810643) (lf 1810643))) (node (node (lf 81000834017453136398098436) (lf 3227973) (lf 1044949472692011028) (lf 81000834017453136398098436)) (node (lf 130303739125901) (lf 109964249645128) (lf 8707836089169320017990) (lf 130303739125901)) (node (lf 128107668906181) (lf 16912449614) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892547) (lf 135255500742774) (lf 1892547) (lf 1892547))) (node (node (lf 114358941237388) (lf 3424633) (lf 882795691481890852) (lf 114358941237388)) (node (lf 134702859493557) (lf 8264916043329066860560) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750395921) (lf 9298167918430513791028) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906480301) (lf 140746615554056) (lf 15906480301) (lf 15906480301))) (node (node (lf 13745439023113) (lf 963853888912908312) (lf 1044936279760240678) (lf 13745439023113)) (node (lf 105565532881048) (lf 7822230218754297856024) (lf 105565532881048) (lf 105565532881048)) (node (lf 103367511432038939215052822) (lf 828747552983023628) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 7674593209172499939340) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4765048839) (lf 3211543) (lf 1153029266276384782) (lf 4765048839)) (node (lf 1368103) (lf 1135001675037114412) (lf 7674737348549831868472) (lf 1368103)) (node (lf 117111747322053) (lf 138550008840236) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369941) (lf 15570526256) (lf 8389369941) (lf 8389369941))) (node (node (lf 7526974222789667537028) (lf 3490125) (lf 1044925283570057238) (lf 7526974222789667537028)) (node (lf 91277957943850287122169894) (lf 123151745400899) (lf 1108013065641574480) (lf 91277957943850287122169894)) (node (lf 1053954476615417994) (lf 9297969755648862617644) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241477) (lf 8707493781512778776584) (lf 15638241477) (lf 15638241477))) (node (node (lf 29139004497941) (lf 878285499884830736) (lf 8781478931584518651940) (lf 29139004497941)) (node (lf 65424633159703) (lf 7527172381168909221904) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206673) (lf 7896161332227578953792) (lf 15101206673) (lf 15101206673)) (node (lf 16040960209) (lf 9076680864566774104072) (lf 16040960209) (lf 16040960209))) (node (node (lf 5973155865) (lf 900805692213452828) (lf 1044953871946547238) (lf 5973155865)) (node (lf 1564827) (lf 1008889885857792024) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061472918) (lf 828747553117241358) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050675216444) (lf 7305793435686459179020) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1138821) (lf 2105597) (lf 9003074034455920082956) (lf 1138821)) (node (lf 1269907) (lf 11677491246) (lf 891820483057057840) (lf 1269907)) (node (lf 12685058221) (lf 6715398554930970476572) (lf 12685058221) (lf 12685058221)) (node (lf 6510288921) (lf 1098963531162615828) (lf 6510288921) (lf 6510288921))) (node (node (lf 110511187370119) (lf 3375405) (lf 7231862348601457147924) (lf 110511187370119)) (node (lf 3288637449) (lf 954862087988478004) (lf 8707755023276515573828) (lf 3288637449)) (node (lf 1035937878814244998) (lf 105565330604086) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1827031) (lf 127556503429188) (lf 1827031) (lf 1827031))) (node (node (lf 9346855575561) (lf 3359067) (lf 7969876227838769135638) (lf 9346855575561)) (node (lf 3288702993) (lf 7822104113566684741648) (lf 9076897092324469669996) (lf 3288702993)) (node (lf 114912724033677) (lf 8264952088618760306734) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781959) (lf 6125057697579801018376) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670533) (lf 107212048023568) (lf 1044949473765752868) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 7822122132363240767512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400518164) (lf 1135030259721961550) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880243) (lf 140753058725896) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 8781388847497343172622) (lf 1409359877)) (node (lf 6510092317) (lf 639043) (lf 127557308121136) (lf 6510092317)) (node (lf 1581121) (lf 7527172387765978988572) (lf 1581121) (lf 1581121)) (node (lf 977398781112287384) (lf 828752501791981604) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 13624270987) (lf 3391803) (lf 7674674278363839266836) (lf 13624270987)) (node (lf 26941055082509) (lf 954868685058244672) (lf 140753059217476) (lf 26941055082509)) (node (lf 114912455614661) (lf 13422411848) (lf 114912455614661) (lf 114912455614661)) (node (lf 1153045214430691536) (lf 1098992668690514000) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 3288473609) (lf 3178861) (lf 6789149506826970382372) (lf 3288473609)) (node (lf 64325255864341) (lf 109960827043856) (lf 64325255864341) (lf 64325255864341)) (node (lf 100948774286038799349235726) (lf 8264961099116549947444) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 1044926382142177288) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118207768879251) (lf 810737553325326360) (lf 140753058955300) (lf 118207768879251)) (node (lf 532537) (lf 7527046284777389129752) (lf 532537) (lf 532537)) (node (lf 9003002018649834406036) (lf 972862740790706184) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513980596) (lf 675616913140924428) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13221666949) (lf 3211535) (lf 1098956382188994574) (lf 13221666949)) (node (lf 3557138469) (lf 864785690951942188) (lf 1099008059235991600) (lf 3557138469)) (node (lf 680003) (lf 8265105201110486532124) (lf 680003) (lf 680003)) (node (lf 1827019) (lf 972868789379727398) (lf 1827019) (lf 1827019))) (node (node (lf 95118293049483) (lf 3162439) (lf 9002983966861419020308) (lf 95118293049483)) (node (lf 846771849111306380) (lf 1135017070347386952) (lf 1099005865715728454) (lf 846771849111306380)) (node (lf 119311039013001) (lf 123159664394326) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925283) (lf 1108015261108060268) (lf 1925283) (lf 1925283))) (node (node (lf 1543675923) (lf 3187075) (lf 127554355068964) (lf 1543675923)) (node (lf 134702859460773) (lf 7822203192758487072784) (lf 134702859460773) (lf 134702859460773)) (node (lf 12396644407632502292496) (lf 8265105215404137693238) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1957999) (lf 1044936277746974728) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 1135014318682636312) (lf 8707745999584586399782) (lf 3825410071)) (node (lf 516147) (lf 8264961083723387158552) (lf 516147) (lf 516147)) (node (lf 122610110881991) (lf 972862741059141644) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986683961) (lf 882782497342357516) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 13355786375) (lf 3440925) (lf 1153030365788028942) (lf 13355786375)) (node (lf 100617059360903) (lf 918829992434565166) (lf 9002902921859335503928) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 109962840309806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389369885) (lf 135250333057072) (lf 8389369885) (lf 8389369885))) (node (node (lf 7527046286980976582788) (lf 3178833) (lf 1153011674626949142) (lf 7527046286980976582788)) (node (lf 131403384971407) (lf 1008922875703066708) (lf 1153051260938453072) (lf 131403384971407)) (node (lf 59928820162629) (lf 7527172396562072010796) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676901) (lf 7305550239107557474312) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980732527781374738436) (lf 10939924496) (lf 7305793448880598712356) (lf 83418980732527781374738436)) (node (lf 135802102669491) (lf 8265042144118633463824) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430150867) (lf 9298167925027583557696) (lf 14430150867) (lf 14430150867)) (node (lf 17248919785) (lf 1044943974328483848) (lf 17248919785) (lf 17248919785))) (node (node (lf 101715094462613) (lf 918841536836894748) (lf 1062977066549215270) (lf 101715094462613)) (node (lf 855787295240175770) (lf 9298167903037351002136) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 48934106603593) (lf 972862741193359374) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304224653501) (lf 1153029266142167052) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1138823) (lf 2105537) (lf 6051207674188580175886) (lf 1138823)) (node (lf 85837127663780156267462668) (lf 12214362166) (lf 1071964470836232240) (lf 85837127663780156267462668)) (node (lf 16980091053) (lf 7379508363183486566428) (lf 16980091053) (lf 16980091053)) (node (lf 119311441764553) (lf 828747553654112278) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 110511187435657) (lf 3506477) (lf 9002749779680795328532) (lf 110511187435657)) (node (lf 1333096278577676296) (lf 1135006073083625524) (lf 7969930296323065118788) (lf 1333096278577676296)) (node (lf 44535120453701) (lf 116560447045686) (lf 44535120453701) (lf 44535120453701)) (node (lf 123710025179345) (lf 1107993270875504708) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1140973577) (lf 3318163) (lf 1044943975268007958) (lf 1140973577)) (node (lf 1466419) (lf 6346382602065745772560) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 8265006131814288850990) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241481) (lf 7305649318299359805448) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822122132367603810436) (lf 963849490866397200) (lf 9076734923155465437220) (lf 7822122132367603810436)) (node (lf 31339772813337) (lf 95667712540696) (lf 31339772813337) (lf 31339772813337)) (node (lf 117112149942421) (lf 9298167937122211463254) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566549) (lf 1153052355618258952) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 747675606690611214) (lf 2483134469)) (node (lf 6510092305) (lf 14362001475) (lf 1107999865461932080) (lf 6510092305)) (node (lf 141300197744825) (lf 918820091125661724) (lf 141300197744825) (lf 141300197744825)) (node (lf 761939) (lf 972867689868099620) (lf 761939) (lf 761939))) (node (node (lf 42333143932939) (lf 3408193) (lf 1153022669609173012) (lf 42333143932939)) (node (lf 90671650296583557193433100) (lf 1008913531800387648) (lf 1153055658179723332) (lf 90671650296583557193433100)) (node (lf 128107132035271) (lf 138551887888456) (lf 128107132035271) (lf 128107132035271)) (node (lf 106994141370981130044981282) (lf 140751448006736) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 82209907429028706310520840) (lf 3162479) (lf 7969741127546529169444) (lf 82209907429028706310520840)) (node (lf 93091568025198314593337364) (lf 117657408552976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523156041) (lf 9298023803242437673012) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726093) (lf 828737101985349640) (lf 15906726093) (lf 15906726093))) (node (node (lf 819738705199775878) (lf 878307490654584856) (lf 828753594659766310) (lf 819738705199775878)) (node (lf 101717107974297) (lf 8264916047727113371672) (lf 101717107974297) (lf 101717107974297)) (node (lf 1761367) (lf 1107970729612066824) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 7231862344203410636812) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543577607) (lf 3326223) (lf 7969822180245194080270) (lf 1543577607)) (node (lf 125906229502117) (lf 918841537910636588) (lf 140753998102576) (lf 125906229502117)) (node (lf 1728707) (lf 98967589650476) (lf 1728707) (lf 1728707)) (node (lf 1663131) (lf 1098969578946330662) (lf 1663131) (lf 1663131))) (node (node (lf 112709673787525) (lf 3293511) (lf 1153051256911921172) (lf 112709673787525)) (node (lf 8707709974640019669132) (lf 954875276826345507) (lf 1153051260267364422) (lf 8707709974640019669132)) (node (lf 7969930299079227113608) (lf 7084333445201925619756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069))) (node (node (lf 14161191059) (lf 3416479) (lf 1107975676205858852) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 7822230214356251344912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 7896107289032050409536) (lf 14027432137) (lf 14027432137)) (node (lf 16040943791) (lf 1153022668803866632) (lf 16040943791) (lf 16040943791))) (node (node (lf 48932092846103) (lf 774708756574732316) (lf 7969885243834116915238) (lf 48932092846103)) (node (lf 352283) (lf 8265006119719660945432) (lf 352283) (lf 352283)) (node (lf 135804250415255) (lf 1098963530625744908) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862694456) (lf 127552744456204) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 11208417415) (lf 3211553) (lf 8781587005880947834894) (lf 11208417415)) (node (lf 819750800901554310) (lf 954858784151855150) (lf 9002947957855609290808) (lf 819750800901554310)) (node (lf 8412670172895966150788) (lf 117659421818926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101304989) (lf 936849887965347896) (lf 15101304989) (lf 15101304989))) (node (node (lf 9961593089371192508422) (lf 3375445) (lf 972859988790083606) (lf 9961593089371192508422)) (node (lf 855780147877691534) (lf 1135023662652096579) (lf 1099005866923688024) (lf 855780147877691534)) (node (lf 100344827939109294114947140) (lf 918828887218683948) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9003074085041038983332) (lf 8707502788712033533960) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516071190675) (lf 774698305241579536) (lf 8707745998485074772004) (lf 99516071190675)) (node (lf 135802102669479) (lf 8265060158517142978576) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 963880277192065096) (lf 14430134419) (lf 14430134419)) (node (lf 1153052362330144976) (lf 9076689871766028861448) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 101715094446217) (lf 954852741669879836) (lf 9076861025044543668262) (lf 101715094446217)) (node (lf 4362575901) (lf 100066027552796) (lf 4362575901) (lf 4362575901)) (node (lf 6510288983) (lf 698140415546802196) (lf 6510288983) (lf 6510288983)) (node (lf 1153060608667254972) (lf 8707754992490189996044) (lf 1153060608667254972) (lf 1153060608667254972))))) (node (node (node (node (lf 1204363) (lf 141304224555201) (lf 738668407435853838) (lf 1204363)) (node (lf 990895282651873428) (lf 13087801408) (lf 936857579513495600) (lf 990895282651873428)) (node (lf 4362592303) (lf 7896026204447548293148) (lf 4362592303) (lf 4362592303)) (node (lf 119311441666201) (lf 972862741730230294) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 900803497552822404) (lf 3277107) (lf 828743699055116308) (lf 900803497552822404)) (node (lf 11745468587) (lf 107214598160438) (lf 1153035866970128452) (lf 11745468587)) (node (lf 44535120453641) (lf 109964048269376) (lf 44535120453641) (lf 44535120453641)) (node (lf 141302345474265) (lf 1062958374113345606) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 5435957263) (lf 3473761) (lf 1044953870872805398) (lf 5435957263)) (node (lf 12148170899) (lf 7379400270195359711248) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 954858784151945262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 9002749773083725561864) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957885309060) (lf 1135014318145765392) (lf 8781623046772594769956) (lf 7822230220957885309060)) (node (lf 3825655833) (lf 109961363914776) (lf 3825655833) (lf 3825655833)) (node (lf 119311307415701) (lf 698140414741495816) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576213) (lf 7231763265011608305676) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 9463472261) (lf 3260681) (lf 8781397854696597929998) (lf 9463472261)) (node (lf 303139) (lf 15033983072) (lf 1071975465952673840) (lf 303139)) (node (lf 1153027620231151800) (lf 9298077833243826683932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778315) (lf 1098968479434702884) (lf 778315) (lf 778315))) (node (node (lf 42334217805837) (lf 3522881) (lf 1153029266679037972) (lf 42334217805837)) (node (lf 90673421238057828838834188) (lf 918844280247222339) (lf 8707800060372300988486) (lf 90673421238057828838834188)) (node (lf 128106595147913) (lf 138552156323916) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876163) (lf 140751984877656) (lf 1876163) (lf 1876163))) (node (node (lf 114908697043081) (lf 3342703) (lf 9002758795676143108132) (lf 114908697043081)) (node (lf 101716973740181) (lf 7084324422609508073488) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523123217) (lf 1008905279020580916) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906676941) (lf 972852292208689160) (lf 15906676941) (lf 15906676941))) (node (node (lf 963870386017198214) (lf 107212584894488) (lf 972868784883105830) (lf 963870386017198214)) (node (lf 105565532897460) (lf 6715425574329711493144) (lf 105565532897460) (lf 105565532897460)) (node (lf 65426780905495) (lf 698140415009931276) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880247) (lf 1044925282898968588) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617368583) (lf 3178773) (lf 7674728318260832927758) (lf 2617368583)) (node (lf 1026919682631049378) (lf 963877534184423468) (lf 8707746009480191049784) (lf 1026919682631049378)) (node (lf 97926090784102505085681668) (lf 11543363628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321741) (lf 107762541953072) (lf 6510321741) (lf 6510321741))) (node (node (lf 95118293049477) (lf 3375437) (lf 7231862349700968775702) (lf 95118293049477)) (node (lf 61026184060967) (lf 1008918473160097859) (lf 9002983999846767853648) (lf 61026184060967)) (node (lf 8560262142083443753096) (lf 8264925065921484406828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564549) (lf 7305541231908302716936) (lf 7852564549) (lf 7852564549))) (node (node (lf 1220629) (lf 3539325) (lf 7674674287159932289060) (lf 1220629)) (node (lf 9002857885867424645268) (lf 7527136352371890192400) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432081) (lf 7896125303430559924288) (lf 14027432081) (lf 14027432081)) (node (lf 16040943791) (lf 1044942874816839688) (lf 16040943791) (lf 16040943791))) (node (node (lf 31337759285257) (lf 878300893853155356) (lf 1044949473899970598) (lf 31337759285257)) (node (lf 1548459) (lf 8265042148516679974936) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061571270) (lf 698140415144149006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 7674674273965792755724) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1122313) (lf 3211559) (lf 1153040261392826382) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1135002771931029550) (lf 1153040264211398712) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 105565196386356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980353229) (lf 1098979471933243419) (lf 16980353229) (lf 16980353229))) (node (node (lf 96216999387271) (lf 3490133) (lf 7305739397988488773654) (lf 96216999387271)) (node (lf 1071961176664227982) (lf 1135030259721961539) (lf 9076861052532334362712) (lf 1071961176664227982)) (node (lf 100344827939107644646129676) (lf 954857684640317484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 6912794663) (lf 6789068426640514777096) (lf 6912794663) (lf 6912794663))) (node (node (lf 117110136283283) (lf 878300893047848976) (lf 7969885242734605287460) (lf 117110136283283)) (node (lf 105015642742935) (lf 8265105194513416765456) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327403610181) (lf 9298122893429356281928) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753462165712) (lf 8707800026287440527368) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 828746454143238280) (lf 1008895937198424092) (lf 891813885987192880) (lf 828746454143238280)) (node (lf 8389107765) (lf 10469621788) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 828747553519894548) (lf 5973401625) (lf 5973401625)) (node (lf 17249001663) (lf 8781587004781436207116) (lf 17249001663) (lf 17249001663)))))))
set_option maxRecDepth 524288 in
private def p39706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17442e68658a9370de48cb54998d961eb2a4bc4490dbe15fc23145e7a856409a2f2c5e50c9a179a9c4c07b2711525630c94938ade178aa48c7870de21b52a45d489291606a2a47c6f10b3a500a084c451021152362258483034e522ea3c88d4a9131bf42df8482a90f07cc1c6c06b013d0e2e1c583e30719521601f81392891520e02e81a6a9031b9438c547f92862142a3ec011001a06daa3dc00d0371122e229848aa8f324ec434547789a6028a1afc075091d0d6e1af83dd06b551d633894738d161a9a481c07b120551c60c2867d0b5d51be2e9848a99cf0fe41f983f519cd51b632281bf885620220ddc1bf003206eaa35c24500920972a34c3b3075e2f02a33c15303291ed633886210d4d1ec63da86bd0f61519633a856128c7206c35554619022202aa2fc7df0cd602f49ed872f057a51764ad889592822252a2dc7990f3635aa44cc8c111310ba614e82e8a8b31bd413245978b2e1962a2bc0a701c951563c387aea8a71e1c37887ae86e75104a29436f86e60dbc1f754538d1a1a9aa28cb9d17320e4c5cd544f88520e12a26c153037150ce40a86aca85350a4a198fa30252411aa25c71d0e99512605380e8a88f1e1c3d95445902e1102a21c17d287109fe388827ea8831144338867308ed50fe204943d884e11029e9d3d328791abe1f288088d5b1abc32286aca87b2ea4a1dc225180950e633e9314a86f4f44a1b8237173950de5d493d1846608c46544221841a08825c4d3d1046e08cc1168b88a86b50d4118822b170550d65ce822517f150ce08e81111fa550c605380e6a85f084410680e6a85b15c43c8542b814e040aa14c11f025604d47ce542784920a840145425884a10eaa11c01b0da9508637f848188961202a0fc31d07dd4f360f993cca83b091c38686d482b7056c2e6857aa8370f8432c541983b22c02a0bc70d00da09eaa0ac09f2827028c0348146a8230b745a64b7d96fa2d6c3cb8b5696fb1e643cd8b7ca81f1644a01540d92a220eaa05d3f311dd5026467894f1071501e2c3940592b223ee4a488faa8071144264804508e9500636a878d0cb14ffe20f8434a7fb1eec4a3c9590fae20c64188946a7f70fe43f253f984d247029fbc6610fc54fd6224846088fb112c23e53f3929e233a9f8c64b0cae146a3f2c7df0fc94fbe0918131025e3f4a844c1d9039a078c84447e38fbe1f8a9f6ce0903b207146d8806b1c414fae3ef83ff0fc92e3e10a8b8ea7d307742c08beaa7cf1e2432c53e58f521fd29f1c153032d03be270865f09f103ae075800f01dd4f8633c84670a354f7e34787c710114f763d2879f0da94f6e201872f0fd14f5e213868d10322024384840d0cea1fdc38e819e8a031a349eb44fb89f618e428053d98cba180434a53d790324f56213880aa7a708cc1168b82a7a34f445c9822b17ad4f46112823118554f3e33f87f6833f1fd43fb87870dd61b520ccc1990022067a222c24500861bcc1a58262888711141ed84428147028c00680a0a79b01ac05053cb809e11c29e4c01f0032040a414c00b1052209a9e3c72309cd4f16055850501d1124e03c849290d72524435449388a617743878492a77317749dc53c3885a20329e0c6e708dd4efe123837504f94ef621588068b4716542d18658a777091c383827aa7730e0c9cc53b78f0e0de43e453b5864a0fba9d9c6790a3d4ec622984b70e0a12428f9d1e70f9e47ca9d7c31d070d4eb600f81b8a757054c0de53a988a209140288028a74f15bc32c53a589624e529d1c6ed0a2611da9d0c29f059d4e7e4a88860926f253c49b4df59bea19629cec6f500a211ca9cdc91711954e663c387c8a72f12dc9cac705272521f60aa83ee905f20bc43e40b1842202c2485c93b12151236229848ca727114c24753918e164e3e38982f8a713114c9c4538d87be0bf29c5c71110194e26389848ea70f1c4413e538582a606da9c1c5550d4d21c633b8870a703105410f537f831e05f4014537d82f20624014537b853e0bf210fc67d043d4de633c85aca6ef114c249537588a61c4c2495357841a4d5a9b9c2470e2609fa9b8c40b08814dbe33985550a354db640788171add4dae2b785b2a6d3231c423c943108d4d9e2068440a6cb08349aa48eb92c223aa9b1c8c926c324ec431535f8cea19dc61f535d8f0e1eb2454c6730a3520de41b88a8a6b7254446249038e2609f2476c961120520ce41988ec9123255c448535992aa246a9a7c20d269d4d5e34093558816088298bc681262d4d4e451894910dd4d3e341934ea6a30844081534f883208829a6c79907fe1f9a9a5c8a3129225629a4c29f05f14d1e41a895ca67b0ff499e534587764c729a1c24904960fba9a0c29f05a94c8e3ef9322a67f01a404e800f02054cf63ef866f0f321f9a436c95710d94cee9968434a67322dc450c95711414cde22a84570cb14cd62f8856d0b154cce18e9331853e103c1f7532f8fbe0e9c3cc84350fca4cb64aa88b6a6572fec5cf8c81265310440c19314a64f08ac597532584420874208819aa64719bc3f3492783160822084c6f108e9041e0838017021122fe41b88be904b209449386b69137258444d532182a600a298fc56f0b5d25564ab8954a63b101c21d531b881e0b4298cc3d105794c5e10680e310e310541104835906a21c210fc20d030a087a98ac20d043d4c4e39383ed0cb1) (ReplayFast.packedGroup 6 0x218c49d88d5296d233e03394af1251169e8c794c11e3245f41a88009099645c40508fbb0072024c04b84d3231a112c71a90e300ca16ec14b86ff0906234446a8951127623144308869292e465419c9093069a0f0c1e38361035205340cd81950b4e4d5219cc039029e160410a816e852f45f48c690e30b7601948c794c10722112c89a82470e0e09f41b08377232e1794a4488d5052e1f2c49d888b232a21a44a081a9114a05440a7833921260d345e440a1a2fa0d440048097099645c4269918d0272452c8138061014244d437f82dd0fda438c467892907860cac5b5938521252dae030844b00761604a4b919516d6120c46888d312a2250c430885102e2001c07a4b6b8b6e16e48cb8703273124a637f824106c20de41369197110e528ca5448cf8dfe090481380610896232c4618917129e2214467826d09060d84a5a47ed80c2112c2dd8483291a234c003894310a203d2050d18d22fa091c38393bf04fa438c1bb85bb0bca2e9a004ce35001202740508045008200fc0fe917121263eec8c68581042a2dac49e8b1e8013002487181f1013e0114020803f1715002600491350dfe019c3f68fbb1252027c0228041171745c48498fbb1c6a466410a918d1716160410e867d17b546668498fbb1c6a08545c5821d0cfa19dc3194929889607f40fb8091231a424c2dd814f006a085424188d112a221840b7857d0b0616048ca91710dca11d622884748fdb00fca4e809e8013112c1238707277e09f438c948121c60d841bb86d70dc64654032919723221e1437e85bf2912234446a8951127624a443481a9001252f48cc4351a2be0d443f694eca9fb13d43b19190a9db070c04f804103b6424a3f6c4d303ce46321a8c3510dae1fb426594eca9b31204a68c0f928fe234a3f6c7190e0e11821a8d15f06a21fb4871493d8cfa08723f6c7ed2a12134c8c682470e0e24f413e47edaa12091c383827d0e320e0c37291970bcf1f348ca435186a2118689a94d122bd0d468be80650bce3eec8af844b048e1c1ca80827d04f645c41b0846109a646342dd94fd212601041a88099231a10a48a5843322e23eec1d587d10f9e46548cb91990dca1e1c3f6876f2322148c27a8b5f268a2d521a8d17d089654048b8836100ca134c8c685bb29fa424c0208fbb0072025c0a3844b06c201942dd94fd212638d417582f323261beca6c848306fa234446a8951127623144348463292e06a42be9195029a0d440cd550b8daa0a9c3ab82fc88c354048b880390e0e091c13d82db08961c64371919109ea11844658917113a452c15984330629179e8af85e72a1344d4a68c2872295179e8af82470e0e09f4a8484d3231a179c871893d870653422f3d17d2a12134c8c68707048e09ec16d827d08520d84a809171089601942dd94fd2126542c2dd8065089646643b787692322464c37d871b0906235c48b893d0ea214ac2f3550ba2be025c8a58433173a0eac3e8843b17320d448ca55098e0e091c13d827d085200fc8af809f229610cc64f934507563202a83c81708855416211838507ba10eaa81c6fb2959540638394ff89965392a7ec03b0b02053c23181a9118653de4a78864a98353dca6054fb86f206f2a75c451009653aaa74c59f0b4253a48b854f98bae0de40dd54f7825e452aa7ac345067e0fbaa79c71b0e6553c61a68198a9b353648cb54ef8d8e1b24014549fa93e235aa75c51708e5145628a85090cb117662ec8658a9c316148ca54d38d1e202aa60d18f2982537436b82470e0e09f438c836129c2465ca69915f277e438ca7594eda2e21b6ca65d4cb232153ae26384b1231a535c8be54e18e0e5382a74c6df2329538e02d94a8a9b31f3c8af43818f160fba1bec37d07020fbaa60d4c1231d535e0ea86fd29b15306a6594c0a987091c13e54c1a9ba535ca6094c3232e539c8b8918d0e0a114c8c8824704fa09eca6883610852457c9df836d21c616f4a7154c3a9ce45c4019918d29d244d402c828b22be530c46289511076079404454e98e0a538612394e104f9539e38284b129cb1b9c38c54e383aa015c71a84490066022441d883912a2253c4628865292e118423181a9232a13d42be8581029a3eec8498047069a00a40ce80a904320fbaa70c37729bf534c8af54c1a982535e8be94d322be535ca6ed13529b70a248a554d980b6112c2dd8483119e23544a7893b107221a4a6c54d780b6112c1238707277e09f4871836106ee465ca4485bf119e23544a7893b107221a4a6b918d03aa536604480030351535e02d94b3039a0222a6ac01f01d9534e149914aa9a31f3c8cb54cf885a0fbaa66c37704f94eae2db85bb21c607bc9d554b188a252c2a65c76f2331530e224803308c6525c2c094c3232a0d3484954c9854e0fbaa06d40d1189531e10c819ca98b00cca4b54c38066118ca4b857d232a1b94a2347ed8b4e1fb43d654c18e0a114c25d848ea97f203c3d654b1809e52c2a5ec6b70e361da48c954bb8e0e4efaa5cc57d0b3e118c8b854b3805600cc01794b2a96f120ca5ac5b7037552ce84991710b3e114437394b1898e11d2a57c2df295b464c3b49198a957464c3fd9198a953112c37e85b90905529e006801d0de2167423a54a5a6b62342a51c8b311b152862d0834d0335527e48b8884a93b070c0fe81f7231a424c2dd814f2919174632785188b9b)) (q (ReplayFast.packedGroup 6 0x221a465c07b26e916960ab86588b2f16942cb44638892118a456c41307dd09fe03b8247070609fa43fc24710fd221e2dd84829107167c0fd862e90ff0dd448141d380ea4dda0e4c711299900260a781cb035100068c780090e0a114c00084950392074c78c45db83ee21420e4d4db039117662ed85d88b27164c32c41c9a31e00243828453000212540e49134891f19e42d743678e0a07a622981d380de123a0e4c07b091d0026004805522fa112c8c781e91e3201ac036806921c644d481382410dfe074c38087032326465c171852b0b7e0d9c0e441d3a29607a478c81d3231e00048be94ff22e212648c681fd28ee043424a87190dc646440048069204e01b489a8055295a213616e86ff0a56213449f88b310ae03ea0e9c00903d2074c78c484d8a561c6c3a841e9a31e07a438394dc83d300048be849b22e2463c24a94e4839309b4a4f8484801345f40008495231e00240f4918d094212640e48f1922e244d402294ff0482019c37f809f0e021c0c0e181f103ee464c8cb90e3212616e40a78367035221a449d888304da0b7c8a546f9929e213236bc943127107a62258001092a463c8a5888703fa218c04f90930022011401f91711f7607a437c87070e021c0c89a9193232e090416f86d700ce438c456826d10fe254449894cb118b0acc36d84f529e522b61b081b68daf0904032814f06ce16fc1368883127621a40e281a883d3000424a918f0e321b5c3719191056613d40f488cb122e24cc399871b2959221e8a5918f1e32221c38382892269221e78c918f0002125424d94e522e121960fa94f8801300248be486383f22146020809e8bcf1b9c42841e98dce45c436b81e900761192230c81503ab1a34355400980121182003c007034900260e4800923190726000918f0942126478c950122e100268af918f03aa438c8c7870722be000424a94df1e32540438c948122e21b8c8ca91910bce027c020803f21260d6c7dd81e9065e13d40e48bc700122f0a2f3d1952296457c0fc909306b610cc197950718fd07560ea919710c61b942f34863a31e1c1c0008861892a1c62428c59f2961209e4b088ad07b107568c78707048e0e0c13e41bd90d224ec41f40098cf2148a000c009000201bc78c807b29b90006004918f22fa06f40ea806d226a01a4813914b05ba1bfc03590e300aa0474000918d0fdb07443f64001a296409c08e90e305ba1bfca4e824109a62e7c0e29093000209b41b083c3078a0d142dac42728890006225887f110e22044a888b31286231446c8851090603d42db80010b6a18ba19fc14f0396160401d817083ab463c0ea8008852f038c0cb41d583aa44d4a6d8f1883d31b9c37294e122e1075678c81bd00aa006c03b807303d201dc8718861231a01cc81381bd0e0e45f402a801b022e16ec0ea8e35104e0a5c000909310c60f0c1e28279067e0d1421282db07de0bb48c9852b29a20d42431c36106ee535c8cb486180ee438c0e681bd296601cc813807721c61c1c8be80550036045c413c44b1c6a022442088b311b252241a8919723260ddc1e183c504f2101c21282ed07de0cfc19090930f9216dc14b41e9a04e3c648be811721c63c6481381e9231a070c3838149104e0d8413c82db2a061fb2413d0e329ae465c1bb8b2a852f00bc0a78297011107a60e18707296607ec8498117029e02244208297116616fc46c919706a20ddc8c9875d04f106f60de81d380da11820ded15f1e3206f478c8073204e074c08c914a83a745f478c81d3231a01dc87185bb22be07a402a88270006540ca464827a2fa3c640e9918d00e6409c8af81e900aa022442088b311b20d44a5641d3a2be074c03b81bc83a7457c145913522be438c0e994b3089601540399027022e022442088b311b252241a894ab232d16d6a7494b88b630cbc2c281708b4f0d840d243518df614ac24042979072253c43281a6837b0a2c89a417383f2010404d4009801204348a5811d0252409ca158fba8013530478c918f0012054e2298705097e123a05bc247120502862d886470b6900268be94c11e32463c1a880090386028487194bb226a02dc26984cb231a45c40a980990082077484941538dfe019c0e1844b1c6a024c0ee909302a605cc24188d112a223140de8fbb0072525c8ca834d28ce0f1c0cd867d26a906f603381392296409c16e8929036d02de05090e3038652ec89a914b013e00fc7dd8041212601148b8802b00221bfc033844b042a02dc24188d111ae254448b8845110a06f41b0947c837b1bfc033824104da0b7c180919329fa031a05bc5b70371028605084d303a24632050c1c3013e01040e290928013463ca608f1906a245f400484d3099646348b880a1016e07c404c8011008200fc8498fbb0b022c3c0b98b110ade16b433c8b0b09ea532a0b9c5b70b72526c0de40b7a31a530478c917d0896438c03285bb02e6090437f848311a22544462882710c20a5c04c802b008200fc8498fbb029e1604005816f016e117a14bc065293905ce8be918d21c616ec032918f29823c642259135052e091c383827d03ee0d841bb9093232e053ca4540a1a31e530478c917d06a20024265917109a6463404b80a10b4e452ca5d91350dfe019c7dd80390896233c1e1832b02e60d349d5919509065294a4b41738dfe019c7dd80390896424c2c0821502e6) (q (ReplayFast.packedGroup 6 0x2da47cd8d7503f207f4a479015204240c41ad8215065e305c49e821d0d0211c26bacb69163640ac5b6d02916de405ca5190250b7600049d1814716d92da658d8045000252bca518d7503f207f4a4793a326da149c0a38b689aeb52bca518b1b000252dc0fb8d750d5a1da4a5954b7963652bc000804529462dbc1018109296a45fc8ae87d1230d52be58d80450002519ca5781f903fa523ca5a936ca1d7421c86e832f21d5505ea5b8faca6db0d6c7dc915d2122461ca0b936d065e08743408d38a9733ee410a90909aeb000458d80451aea52d62938cae9aeb3ee4a5094b5282e08743408d74a96f085484354b59f7252848488215186552ce8c28caea963149c8c054af96de0004a338b1b295b46042938d77233616ec87354a18d2645fa8c2c5290a4e4612084c5a90211519e037848ca77f4efc8b14b1b808a0004a3386e708ea52847cd94a3204a127481481f903fa523c80a893d06b64e8c8109031042a0cbc0a38b1aa94701bc4a454a1808a519c37384750002528c04594a10c464e8ca5254ab8e0253faa50d4a300de022ca3394a100015296599853d1671528e0228147013952869d1949f80022ccc29e85290a4e2ce48c2949d8ed21ab2a4dd15d093a4582a48d0e5093a4382a33cb6f00025244037806d28ce40aaa48d02b000212344ab81f903fa523ca46d16306b646048d590950a4e0cbc642548b89ca02c2a44ce330cb1519e4ab81fd22c607e40e19181089601848738fbf227242541b1814f014a00d412081a528f2002a6a9d3f50d6212025b7c06b1aa600440dc948900d6519c4a48d53008200fc5b78000a91301aca3389491aa601140088001269a07cc0dc5477a26645741439148a8eb409424b9022a8cf354c008806b037251d40008d53008a00fca33804116df07cc0488b6ea8cf01aca33547580d61232a33c48d284350848c04d79894645d26a9c06b0002354c2469467013a027ca43810d03e24584810915d0d2612742938d790d5a1da48b3946fa8760d42a33c06b1aa6027c0f89162a8bf50ec8cc54598e161242a1dd40b0aa1508624b9174a82f13a427884f322de460c9edc6ed08e54efe3e791ac9aa70e440358001091a521c9ed93bf282e1ab49e08d530ed24f7aa0bc48d195e505c293901f20521a4c6be82870b7240744989032a82f0e448a4902522fe10cc29486931ab246143b48442a77f00049df8d77273a24c48c0919b0b7246b29b6c39106b642447dc936d230d354e1d78d52a7bf40bc812852923094f6e0008957269a54049e5d3cb093a4f5e8a68287226d4f2e8a4828722654f1e0648028a77f4efc8c053c19032110a9dfc52720552dbe9d18b69277e149c814901516de3e6a9dfd17f1f7242445b7c693042a2dbc58f93ab8cee08729d1c11f02563e6a817c5270a4a40ba4abc95723354e768a7828722714e1e386827aa6db08541978c16a69b4d348bf849722e54d36251849d22dd4c962a890938d2218c24b0d3610015255e24e918092a31c4c248494f823e04d480f49498e0a12424a1c0692725213602f884c92830834992433983ba0ce249dc40328bd24b62289092925707eca50492388a25242490c44b2911245e119943a922b1f7c9ed4913a7ae1402077c53901dd244640a936c8fd71f7c3f54253847e094a10bc20b042d1176224845c88bf112422f446588921192136c24104d9120e225848291831f7c9a647e78fbe1f9a23fc44b08fd121622584848fd31f7c3f4488d91822232439c8c110e522be49188ae91ff248c49048e7924623fa459c92311cd215e4598856908322cc4204855922e2152425c917109523964a088e491bb250446e488b9282222a451c9491145227e4ab889e905b255c41648e192ae2382458c961116122ae4b088aa863724ec18d4879927621e2479c94311e521164a888449047253c41146b7925a1ada487c92b0d6d190e48986429163243c32148af922a190a44fc9110c850f6645883d8905b22bc1ec431b913e0c6a005c82d001520ae415800a9047208c00553858dfe019c2938480927b083449e53738e16122a1a8c06106a14d7e30a9474a6ab07f4a3b53338942538a1afc45306bd4c8e122945882b7115c0ad519980ce50828cbc455278d465622893caa32711449d1519188a24f028c7c077277d21c61068870a31b19cc9af415d841e0572154c249055109ee123827a84f3091c13c44e788aa139a10dc20d04350876106821c844708341114265848a0992131c24504c5097e122825e84c309141304277848e09da238c45108e111de22884768923114c248432984960ca22bdc4570af50976122825ca2fb1014991447388a211ca237c45108dd24c603b8930a2e301dca5d515f88564f7a8a5c07b26e544d6228939ca1c70184033901ca127143c239438787d20f941c350278786101c1e24fbb8ade177a16cc67d03350b4e16983df05b13c660af820290d321a449d88529c6b12cc9c94bc980de4dda5e3c06f17871c2c9c942f18dda53aa176c429266509f60368247282e1c3417682f104f92e2e15580c096d701b40e44b0f8c8e177a1b6c4e50a3d09f613e836d07dd2c2e10a80c2927f011426494869273234ca3f80fa9263091c1c19386837b06940de808892530dd40dd4903848e0ddc38882788393091c0e448f98e1e51ba46bc91b119f255c47c48878896) (ReplayFast.packedGroup 6 0x2dbc80b80f70186466446988f3014604340008bd903a23eda5e2cbc501ee4d32818c6df08c52f160008fad29462f1407b8cae9f5b3eb48154fb7a64a40a27d6c00116de03dca3390e70186028c08691812272149c02e938511a651fc6bbc0fb05ba453a47ad14d0b7a455a440c235196903de061800101ee23d480e806d12a22204a3a48f596de03dc80b88f501860004031902b29464094a3a86ff0dce34b427480a3021a255c31894ff20661a4438085bf205e1214a05854e81ef030c07b888380da027c01f814701452206022809e909b0f6c1c740f78186028c08680f728ce23d45b780010c621a4442684970a4e220c0a388811aee44c2440c0a3028e000424b86ff00c2000429380a3021a35dc8a382dd01f62e8ca3f88d3110212140d1826c9aef028ca7f8d2d05e21c0406d877d17fe2e8c4108227194534b602289378dce11ca441c52726da436402286e729fe1bfc239870109d243a42a782e311de24dc3a9484d818623d407b884d16de028c086946700024384899914905ba220c5e2d1850ed2462a441c05d0c621a44000885717460714848888322de13bc8c1876f2315213606180a3021a03dca338001178a44bc7d6915d028e45141789165109a459c3b4916c978b03dca3388f501862dbca3b80010a4e2f140e78ba2978b0004870936d0a4e523c2f3908721d60d6c0ed8bc481ef519c0008b6f018623d49ce916321ce52c407b4b698c9e1aaa07bc0a3021a44e45b4805d2842523c07b8fbf05e2453c8c082dd01f6469ca3f884d11a622048d4848504da16fc1b08d2d235903de02e9421014a03dc42988790c62220c3489095038a085411d4d2d8e12409c1e188830f921e3c1ae4b698dfe460247ac0c300022da447a902b2052528c24e902496d32da40228b6780da027a4abc7030e3123d6061800116de519c4ab80a3021a2da402286e708e613a4a488b67028e0bc4696849d226e467442688f5233d34b602e80012266528416e8857230a23d6380871890af03ec2a7885711e924e68bf81d11745030e061893903f207f4696901520423edc815870729020d6c6bb90309f6f408480f8287203934b649c81fd03f2519c0618d2d1f6e4d36a5a80009f6f42448ae94770e0e52041ad91871aef0cbc6404d2d800252d48c04c1788164c5249cd467127240945b79017205216ec69680c300021a4c6be86ad1aee1da48174b6d8076525a49ccd2d28ce030c5b7800112722db40fb8b6b1f6e149c60b934d234616fc6594c17a11e35da5b6c001296a00048ae9149182e10cc9e08c9e92732dbc061946716da04346968001274607dc7db852700c24f2c9a69137229a4e1416e8938a69b4d3400053cb8a4e439486c869328764e127dbd0911f6e1c0ca4094ff0142461c8b7858519614e8e9d193d722c14e8e0009477269a437486c828721b5437e2df91a2a11f43942dc90ec9f6f43848bf8d791965305e60b917e9a5b40aca3380c316de52b40004b6d8002047c59740c383862dbc00080c316d207e40fe9467284251d49b6805d1f5a2db40368707298652041b0835b1a5a149c8b79091230e053c01d832f0b0a06940b8939f10cd34b61d58c8496db2da40fe81f928ce3eb4a3a94211f6e2db41ad8fad284234b438187190d7a1f24a828ca3074a3212696cd2d1f593edea4087010e064614696c38b1a593eb68ae849722b534b61d08c9496db149ca3b40c396de00040619017297a40ac812849d205207e40fe948f2a024054810903106b640741978363295640bc6964b67a29a12748a4432780da0272061c0c308a200fc0009467064e07e40fb895729361b9c23a847302f22d9c04580cd2796091c0144b678002047ca4f8956864f519c061803f16de000419381fd16ce1b9c23a940f0c462db2696cd2d07163e6e38194fe96db1b9c01f847308a22db404580cd01b61c643648701005246140ae83dd07c610ec6518bff045e33125b6c11f29492d9e193948f0002519c0fe948c963f0c8c0ae4327a8ce030c228803f16de00044ab811f0dce11d4239832729564612193c203145a0c9c0458b32864f19e401f809d019a00a42b9815d0b5e0f741f18323064e0c7c1df87af163720742204ac3a73a458a061c1c316de000458d8b6d03f24e8ca6080c31f36408c80a84f1042a051c5b38b1f0d671a0410e40c396de2c6c5b681f90002070ca609467018652d47dc40c380022dbc58d8b6d03f2070ca6093a328ce2b0c2248fad00ba029401c84f1195e149c84894b9029e030c42188471046231c35993f495874e8c7d6805d1f6e423c8b780a5029e00d4225852701ee213c56188289f5b3eb487090df282e029401c84f10a4e01840618843108e4fcc4638d52a9971ac49fa54c1a746530481594a328e95306a33936d00ba530424b85271f6e423c0528035042a03dc4278853108a21e406185430475530602e916f1f7252e401c84f1014a030c42188490df221e407b853d04754db6870849721bd2db658d936d205600045b48b6ca97b01bc4a4902aa97716b4329851aa6db4db4a51800116362da4a5d94b522fd52ee000936d29462c6c5b48caf230a527460b54b78c9e1a9aa59c8c7295f23cc2a9536d80022dbc58d8b6928ce52b29a6c5270b7635da6bcc5bb0b7a46226bac8f3118d305e3498cb496d34d3403789491af2466a58dc0451636)))) (q (q (ReplayFast.packedGroup 6 0x215c80b8929205216ec00087212042075c5b7902f17c92dbe8158769206924a606180032919215e00180c301ee52444989033205645c43e790208e43030c001949100061c8480b80c3012e344c81280010bd61a4c2dd8b7916fe40bc3568769205520061dc843a8e43000c07b81f303e224c481490210f9e40ca163c2c70e4235e23ffc03909e21d4a3dcc89f12351d4e2a688f111de4d6c9f98d5288ff01841a882e129a10d1e18e835483570c94a1641a5854e1b52001c0f700062dac5f180610002149c0618495034a134c8b881ab11a6120423f87b9211e16ec8d141ab80da1c1c13d82db023e51fc479936d0355069600181a503fa03dc5b5800117c646b4293892901f6439a0d2c1a5233506ae80e90e503e224a20d2c001023e03dc0018b6b17c6149c06184950d2638e48d68d770f9616e413e91ab16f246bc1a38439012e0f1a07dc5bf1985000e0008be30a4e03dc03680c3092a047c00184d30e0e132c13d94c305b610a41b081a50f6e24c407d874f0ec606ac8b990e5233a407427787fe8357047c03085270d2606ac8ad916509de215a0d5c06103ce2dbc2dd901d10d206aa07dc0010a4e0bf41ef843b01f645848a6843319450696061849517c6000c26984cb0002047c0308527034a1d8c3a991732346467437e84ef100212023a9c7630d261d4c8b5915b22ca52a427794af11a51d4e3e7876923690696061849501ee2f8c00184d300da1c1ca61827b08520b6c000811f00c2149c17e83df087606948cf86fb06a2234c36b8752834b125434981a522d650eca5441a58f9e079c8ab843316c2025c5e840fb823e149c349943b00c20d4423f85bb21d1000e000811f17c6018429380f700da030c24a90d90992458c8ba914f086643848d68711126209eca6190e705b60d840e780fb109e214ca3f935b28f221e446981a5047212040a68003029e084c358909508c601040fc9166a1c3030c26491750002047c5f180610a4e125437e8481235e234c47990e10eca469c277854ca1c300045f1852700c2030c24a86fd0902234c36b91a905c21d4a86cc001023e149c8cd93bf0d261c44498827b05b6458c8a7843321ce073c80e823d10f2214a6bbc52728de46a22d4c5a908ed2f8e0618be31aed40b63928d7981520aa25f1cbe301ee01b412380010d26344c8c0870704f6530c214902d1af2457421990e09af345c45b58d78a05b03dc5f1800101861a4c68991810e0e01b4a61827b0852132c2f58247092a025c86c902d21c31f443e79187231646243728787102e542c40a8ab6a1b310cc816d15d03ee52926bcd0e103a235e45d350239af2438280ec05d01f535de6bb918109a645fa6bbc4bd097e466a5f1c0f700da2f8a689c0f700da4dd25f1d375229103de000894f01ee030ca4880010186125407b901d28ea409437f90e30d26517c817902b0996408c3b1902d09de1b6c2a988f111de4d6c9f9845d0be2120a07bc0f700c2000429380c3092a047c5f1913909a6132c89b91310d26154447888ef26b64fcc240835108fe1ac489e85f10ec61174277913a97c7000408f80f700c2149c0618495270a234ca3f8be309a6526c9c288d311e6047c293936d22992f8e061849501ee00049c288d328fe047c03085271aed24e636d80a500720acc062936927e9017e16e812100be029427880f90fff1be4477854c81ef030c07b9133097e44e207bc7ff0186000407b84d3097e52848bf8be321c224e40e89185293a2ea25f1c0c30ffe03dc26984bf22fe0004265811f00d62f8c0ee8d1297c745bc8bf8001294212545f191850ec6460c27786db0aa623c49ad845d0b02344ea26909097c751348b7917f00025284848858117ce2f8c33887b50c9a16b207bc0c3282e017c000811f018612542f5932509aa03dc349914f05ba03ec37c88ef0aa11ffe06180970002047c9a6912d273a134c25f91372266149c5bc85bb0b7243648a081f1225e10cc8a187fb0ffe44f440b82ff05c2344a9cec001018650849a680c32266503c25993d722614d36000811f0186025c24a805f28ee07f40fb934d097e132ca528527270a234ca3f949f00024e1446988f30a4e4e72a52c001023e52848bf909122de160401d8b33230a1d8c8c184ef2966117a9a6c0c300025084a3b81fd23364f5c9a654778002047c06184951586134c25f94770a4e4e1446988f3294a1a4c8a6828722c152962a88000a93f4534a4dc2dd01f55246814948d89a640aaa3ac4bf205543b60a7948296df2dbc87640f780de03daa10c0972797149c9e55417a33612f48c0540fa26612f489b53d78002030c2f5845909aa01bc07b80972797047c59953a383a22f929cec0010aa217dc5bc536d8d2615429a6d175264b030c2599180a2db160422f51678afa065a877c5bb16f143ae21583eea12719d43f849398bd624e48704b6f96de43a2843c6ed08ed3ede46388f30a993eb61a685aa97bb1c2c9bb4bd98ce216b25e2c7fb22a52dbe3fd90ee910719cc28c40f78a524ddc38591a88187030c44180f69003502c2a6417f82fe057207bc0f701862dbc0008fad29462f148128bd9205e028c086901d0dfe405c031800110022f7424181c503a2234c80a902911e6179c84990230ec6154c277902c900316fc2dd9033205218c431787fb0ce220043554bd9978a3eb4a519025203a) (q (ReplayFast.packedGroup 6 0x215c94181fd099e028c09e9081021a018c893901124a2176c04f90d50086071401b91b080bf14d40038857250607f402f80450992505202fd251202204b403191272566112401c84f116fe0c9c84080a500ba2e3c037806d25aa47dc24b852700bd2e3e03191272022001c42b928303fa49442ed809f21aa010c0a791b1047e0abc411884301890c9e0038857250607f4031912700d2176c04f90d50086071419391b096ff2de40034063800e2de40039251290e010c03191b090af4c149288ecf051a0a1c8d8885723ed2dd6034813903e6026a5b7c77526212db63b493109683134c0219486932b23ec32148878de6098a3f6c7072901001e00393048df319142f141d1881e4d02003c153000d019606e851c801706bc0ae4007a60a019496a80072362002c97f81d10932127495992ed0abe44d20e8cecf000e46c442b91f700861ba41318065001649443f6908100d204e404f81d120221be4207806525aa001c8d892ff069207c486a821b224e179410a85bb18611fb696a8ecf000e46c442b91f70dfe010c032800b021a4bfc92882dd0fda0a1c893928310eb01ac0f8809e90af010c036902090931ba413046f9800e46c402182610dd24c12032c065202a4bb2032d2d50df2002c04680072362010c9288ecf0a6a135481086e923ee098c130840f00ca0746143928280cb1be4959800b012e125400391b125fe11141a4930f21aa02842c286df007605bc46193f3270a420409c821b202207745c74007800e1be40058065027a4bb40038139049a0b4c9289011055e215c0e8884890af01a42598bc3272a1dea032d25100ca2126031912680cb420400392ff00ca4bb437c9305109232bc24e8b7e9093149c5bf46f989964c120e8c1a125fe4b542f285bb093a33ca032d081049a002c08692ff24a204fc80882d3055e074401b90d5172a07dc1469282806f0294157803700ba0854060884310921be443c80f5060e08e2003c23f00164bfc92892b300ca449c140828d260a47dc941806d0e0e001c09e813f09a2420480885db2902017405290d5261e0cc45e8400780ca449c97f92b303a2494414091f700da4c1438394c306c209ec16d828d250600f4370824d00164bb42518007210204e480882d30a3a0c9c15784f1012e33ba003d2ff0d26128c0e8800b021a001c43a88c3047605bc2319497042643542be930f03ee53c2003c05d0df253dc00380f48b4f193435343278a6a4acc126925120220b4c28e82af09e22eba032c06324a1002e032800a82df1604231406580d6494476780632362010c6899283050e169a031c281051a4c148fb91712505002e0059011007e018c96a806f1aa5018e89380632102002c808803f25fe01940b7832723ed05be2dd805d007e494437f930502de2354a3c82872506028c0e181f721da43520b7c5bb090605bc24c92ed25661b9c4964065a60a449c84084d1110e4bb2031c00b202200fc89392ff24a201a404e8099092a01948fb806316de4b542dd86ff090623449ad8287250607dc86a828123624c1422284cb261e2db4959406580d2002c808803f013a09f403292d5097e12e43bd406580d209f4986800b202200fc04e8495014e449c97f8ecf00ca16ec37d848311a24d6c98284cb20421c1c95991b104f61b8401e93f505d613a40749431082a0b420b7c5bb093a120a005d2ff001642040b7885692db010c169485780d202cc928809d008a010c95991b105a60abc42b81291681215e251849925da215c982416f82de2dbc96a416fa5fe449c0b784790b76179498280b30996134495992ed0a3a13c45ba416f82524942005c16f224e4bfc4ca8095011e25b486a814f006a002a4b6d2511d9e07dc941828d050e46c42d3d305204247da005c08f0386494408980a500ba02cc2d390d5042a25b44b88b1500164eac49e947916722cd42f69482a0431c1c3748b11a98609ec13182ed04c1169e0e1805d24a207dc941896d12e20a1c414930523ee219c38385a7298526560b792510226449c97f899525aa17942dd81d116212c1637a8262932b02cc25984b925664bb428e84f1166105be92881130166449c97f816f132a1794037809b008601048d882d321aa0abc0e58b04932b2cbc30885fb162105be9288113016605bc86a804103ee4a0c2198b2d132a102421d8f1987ca0b524cad251022610cc59689952362109c9a2825c932b044c059824d055e20ae1698b2482df070c9288113014a449c02e80b3029e00d478c821502de46c4169823f055e25dc0608847105505be893814f25fe010c222809d261e01bc2c192d50bca05bc22585bb132a258280bc045098a027280ac4d1260935de37a82609aa72dbc04e4d1380d607c404c4be3808609725e8c03b0892053c4b0833e96ff0d9c96a4b7989a64c125b7c4bf260924a603784bf0139054e0378152910f047c0d085eb08f2149c2dd85e516f1215e9cb92d48e430114265809c8b37060c20885238d024c5228ec51d0c92148a2c9c03b22d909f6179938683af423c2dd90de81ef166c2c940038006030e4a78000801301944434003800603dc06184950002344c812872110ae405c0328929205216ec0eb8b6b2066248446a9479001240bc9d140099bc201b4386827d29860d84004901500820d1404c814703a208640d4814d0329075e0018d13204a) (ReplayFast.packedGroup 6 0x49f4a9550078fa654b49b48cb5045e2fec20a9317270245b406c9491195a32c432d821b196e1e5c301815f030607ec8ca83f90fce1ec4952895912ba401c2789522a6d31f4ca9694ad17f652d465b954322fa25644189368aa871e5c65886712a494da6a568bfb07224da464083b7192252bc2f5861d0fae1eec6595369996e45f44ae88350cde159c1fb94af0c4607f4658814b02da4da2aa0c3370fae54fe41b894caa7b23ec2c5553784de513a3e9d4b50fa632daa5ad52d082e52d465a822f046e2feca488b2e8fa7070ca9683f90fa62cbc993823717f632d420a9317270219dc6568cb126564c543358797074e23040af927d92be528445f83cf062610d23e9d52d24fa2fec1178cb52a4a19c46588797263a256441894af102a17ac30e8cb32a6e1f4aa9dc7bf0f8a54e63a087390da954de3db87bb28da3242a9ac091029554962b38460a4fb0fe43f08a25082a4e04a56916d01b232c465a865b04361e5c301815f03061f9c64095210f620e9c0a5927d0a6a5492a99c3a527fd20062118800aa631e64a72552fa4ae240c8e2552da842327aa95c3ff0f3a1f9a4a5c8ff129554a640e8442aa4f109c21d55258bd625644ae952391f623fc2c5863d0d29548620a80d9043605d40c0808b284e52aaa8ec0d52a39547e1d78434aa3b032c014551b8c9e147aa8cc4eb0b0d545e3768474aa2b22bc4ae5513a6761f9aa88c8371201543e18c950d8f3a52828fbc6670fae47dc3f35509886a4cb43f455058cea53e2a81c6530a3d53f68d484f6a9d719dca7554f98d1a53c640886a8a9db105ca5a54eb90e24c5402380cf02ea00a2a74c1fb0d51539618c94a086d7099c1b554a187fe5282a71c61d0d5952d633a94b4a9c31bc423954df8e1a09e2a6ec75d085a0be4a6dc07305f9535e40887f6a95b1054a5654d190221ab2a66c57302b9531e14291c0a98309bc07f82f6a97b21cc48054b9917e2532a5ac81b282d52ce40d9482a963188ca57c567286552b633b916ca957036410d82d5059e0604a5154a5859e528e3778262a9430cdc45189590fcd527e40b949d8812110258dc42708122c6aa4dc4092619525e2b785e0a92303649a7548d84d20daaa43c0d90435520e2b386aca8f31a2c30e86a8a8ef022c085453189c214c2a3ac18b06b151be0398028a8bf01a4085543b820e4142a10c4090b69505e3a287f6a82b257447f8694a36b051c0a582cf00d246d2a07c667118150261a687b0a7af2e7c1188b2ea77f2fec64f8227173d4ec6206930ca7471c3c245534d88124d329cec31907fe1e64460816726960cda9c3c95511814e161ae83e905a14db605982d2a6d302cc10b534d884e206422053258cce4c863cb87e6a63b1e5c8be531183224c52987c8fb0b0d4c3621284408b8f11ec2e353058cee305a97fc319104d4a0e3459282a5db0fec33280bf25ab05b410b52b39032109c9b852838c2a1aa2928c70704f147de4188958a36b010c04f51b18e1e07a28d4c8b312b9468e379825ea33f256441887dca313139c32c51858e5e245405f917392b6239427e516d81b208828b5c423076a4c728b3c04d04b9458e374825ea2c319dc9b2515d8cee08828a0c079091944f621183b9087d44e60f6944ca2671ba4898c04304c1449e87684bf036a027a876c4bf294543a60389320915b1ecc3d6831d11591c9639283eea1c315b42c350df814e042a86cc68d1011435603a8bc2a0631614818508f821a041a13ec07304f905be01784a702dd420602482609f271bd47c95035809a33ca819c78b065140ae02394c6a04b098413d82ed29850d4e02686f306a6098a482c9050b8140860258470a02b1bd4028847696db02ac8cb4007800e2db498247258e4a0aa2808c6cb0d761eca7c9c05108e9354e2cf91949a271b9c261892c8213013c084492d809624b20d4c1a90b6e4dda679c6e90692098a5dcc07927292e3e37093f4910b1c144424b7f89c61c9a5bcc31d0711164e382835e862b1b9c136c4c70e31018e38284b12901001e98680071f26018c982826d0b264044024831496df1c1c44ec6e90e31164e982802b001a001c7c9925105120a4c147812523ee4a0c8d8870722e2014402686e92986449c95990d506c2015c0e3814f011220ec41c935b29ee06a42db859325da4ec496a85bb25fe133438c4593800e3e4c193859325a9221625b835e90af1c1425d87188b274e5c9ca92ed097613c42c992fe84db09b48d886e9092a001c7c99251051247dc42ac7070e3109b6003826d1f250d46389827a864f1bec02d802d0a4a049c02f848080c7001c7c98063062b46c4136c28f24a1018e0038f9304da4a0c03191f705124942136c0071f260a4c9284063a61a4944031930516de4bb2031c0071f263b3c09993050dd240848b8826300aa01ec039912706924b5484090d5093e00bc0e3835100bf50240444007800e2de402f803f000e215c94181fd24a2027c051948700aa01bc0368069021a04fc89392d523ee420497686ff05ba0a0429391b1260a4074374885528fe1c64130888511a61c04161826d090a0bec0d18bb880bf018c8939011000e215c94181fd24a2017c97684cf0146043409e9081014a0174193800d00de01b496a91f705ba1bfc07a88550502221444e91b1260a09b4374836104c20f14155842f06290c9e02f92ed000e))) (q (ReplayFast.packedGroup 6 0x13bc6e455c19b9a13d474555b9841e084450595b8ab7f56ec26595bdab7a0a041478da2ab7b38ac1448da0ab7738e41408e50ab73281c01455b7827a4d4274cc3e107da0b5474c820f0422394cadb8029048a56e2adbc3e107da0b5474c8e532b6e56e61408e3aab6f1afc13055b5827a040274cc657041e192c10882470052114435f85211d32374cada82611c7556d62288e91055e295c2788eab0ed63b0274cc64b0cae114429095b50562295c74c8dd10c96195c22885210562295c74c8dc909de1dac6e64e9988a213d42798e8b08a21db474c55b58d7e1144ada82b314ae13d41308e30ab6b09846e04a49841e08445248a47005156ce1588dc0ab6315949a853e58cf6104c9f25595846e5652ad7c34b04bd56b63ad9392ab571cdc39f86d4ab531bb437585aa8e471c8c32c55a7a69e011cab055a5845e08d458055a3854a0bf2ad0c45108aa1462acfc65f2969567639e87350da9566e3d087a70da9241e36286b90f6520ce26f84d70e0a4dda1e4c833120d0426378810908ea038411142c18ca6193c2f142bb85820f2415d55998c3255caacbcb2d2b2b08b45fc5593a5323df424d92bcab231ae4361874d0ef5563e38f84e6ab1b10643fa558b8ada17cc2c5558996da19628b9c66b22e64cba93ec68324f955863419560ab030fd41819580ab0f25644519326ab0b157c28e552b8d061064a9555678de6099217fc6832acd0bee17f83e505f5560e0c2893c995b104465649158cbe505448a5581853a0af2abfc7430a3155f62b688b0aaf72054abcc75d2ad955de40a86a8aaeb19dc23055418f8e5502ab9c1850b5955c61c382f8aadf06cc103556d885a202aab5c75d0f6e4f0aab4c6772651559e0c19560aacb036c9a755638cea1a34a31556188324c52aafc6752a4955761868434aab7036c10e55598d1618743535557884e2064aa54c918cea3242aaac71104f1554e059821aaaa31984460493b853a0c1449d554f80820272aa6c40d0fed53a633b840b262a109c40c868d29d210faaa5c407077610faaa4c07304ed551e3cc87d6aa7b54f44ac5541836a0e22a97c68d0d5150f634793d4a64f0fec12783ab067532b60c1821a90e71004976879d10e6257c9974c91903e1fda3c6c1570f1a15ea0eac81903a92e7e03b827691031bbc12f47d38fa6220464f892b8722541a3e9c881193e205c3e98c5b1102327c9938cb712562e7c6568cb50886198420183bb077232046488319049e1e644609439a6960cd2656cb9f18b6100c9e083bb077232046488319049e1e6419a88a312b24cbc6378cac9257220464f892b28724f0465a54399102327c1148bfb268f102c2da4cb1a65e4d1c10b4c6f8ab619cc230492b8fa6316c9938cb70806220464f8c6f19220ed4a1e95491902228c3cc8959264a1f9c997917d1962196c3308cad17f632d42ad93570816208435680e128d6510c98a892b236531be4408c9f2a8e1f4c62d9327196e100caa594391902101c40b930d18de09a4180952ea87350e43cc83192a81552e3db87bb19661a3c21388171011552620183b5287a3204a1c87990675551e30785ff0c1632d46598cb110424a0e3389282a873057c0b3816b17f632c42059438aa8713f431f8694a9af0f5419a543d876a093c64053eb86320e6419a53d78cba180c34a53bf8de61bbc3fc53698e864f3a995c0db26ad4c9e4408c9f14431034409943c91031f4c51093d7165e4c9c0e1823717f632d433b932b074e2202997c72f0cd61faa93ec4190fed289633589149103316c5978311265e19dc1fa888124fa2894656855b08c149f699780b3056a4d3c9d58cb702be061419d8cb1114625649924881a4fa02cc9a78880a65f1e643cd8cb719624c6620c821ea4fb19dc657815f262a1064440ccb711024faa512c677144a32dc20c9315043e057c658927d0f3632ba93ec72929ad32be1fa9368944b19ac460872f110128863e98c5b07ea2894510927d03864efc65a822f17f64c6432e8603265e32dc3418419269e4cac98a80b301b6032406983a70f36057c0ba8cad0052022c657954326d34da445b843507a20f3caa2c2bd066e228c4495369912222849b455438e5254ae40787f6995f0fd41818c6f01fe052429a8caf0d0e138434a891b1142238419d82b109f94cbe9df8cb5263208bc5fd927d03861f4c62d83f5264a256c4af8895117e4cbc640932b03061044340821b195a02cc397830d07ea0b0415e824d07a210d41c8839d06aa0c74648532f8fa6316c1fa9319264a257c45f8959114654ac3e9830d18b54c669df8cb5045e2fec93e81c30fa6316c658867d030a087c995821d083202cc06d8cb7195a1984460872f12b6225418683f526324cbaa95c3f5074a093c3ce8435079e0cd2a91c435079e0cdaa7cc15f0b1152d627084fca77f1f4c62d83f52a4a19dc5fd8673195a02fc32d8675196e24544ae8835042e1cbc1d7830d12be22fc4ad88950fa6316c1fa8881086a2fec1e8821505794da615e83d5066d49f621793bf173e08d465a90078cee5492440c3f512b2256c4af88a3112a22fc21a83d1079e0af4059915d275610440af8c810f320cda3e9d52d085e1f4c9df93d7173e52b444047d3aa5a070c3e99007165e4c9c11b8bfb196a105498b93810cee32b46589315265619940af81fb29f232dc3ce83f30722) (q (ReplayFast.packedGroup 6 0x210e2688ec082c704b42788b4281833a7c0608df32b6e3aac278849719dd030674f80431c761b8411f80411c161124015820d014a044c0308215162e0304048884310962e14411887b02c6094a49cc06307c20fb416a8a0b095e3a443998db3008656cc32586570a42374c49c89431be6044c5e1809309722d0c2788eaa9287084486a8093020524e60318a0b0e6636cc02189391c7500de09481c5006d24e61f683e70502394c760870704f612fc4a182fc8e67018c1f083ed05aa282c00980151d820a3c71d86e90cae0fb41f382890526394c73d870704f61ccc36a872704fa542a412c77509ad12be02880452b9638ea062c0a502260312031c4af07c20fb416a8a0b00c6209415986570c9624e422c84f50a42317249cc3e107da0b545058063095e24e441282b3041a36846d4804f1b3a04a410a8ce1162d33e63b58db099c309340a095c505e656f249cc825056608340228041127236847008129042a2c5c0488b8505020a340e28e491ce63a3c8b88e189273192c32b80450a42010402182b309ea23146fc89391c0a04b45a1809319de0a0424b8dfb1c061c34ad6827a92731dac70448c5841a573a412c6570c963664022804300821484ad98dd10e0220943b595c1118a134ca4048c59b7a372432586551b9e16b42c08cf8904b36f46e08dc907c2192c1f586551bae0d742d98ce0895f12bc03187831ba21c046e88a0b002600541f083ed05aa0f9c144828f0526370c6e0882504f61ba449c4783ab8a0bcc1448dc2895f018c50583e107da0b543c188c5095e34046f895c505e636de1448e509a0324bc747805114a30a3c71c492f824a126c49744af9d3a049432b864b0e164e4c24a84af0a422944ad882b31bd213d42b28b4294a304944978e8e918b1e0c46284f31d51231632b864b0a3e0494159807f07c20fb416a814b16851e0e147878300c623141598a0b07c20fb416a8657041e192c32a821127520134374852105262944ad785b3051239246fd8e5709ea161467c4a518512391a3c1c2930f0523163b48e428f07018c38081250566282c009801507c20fb416a83e704fa09ec46286e90f0624e6365950a925f13d449c48c584fa01fc3b5886187c20fb416a86570c96147c0a2800109e62d0a3c1c27d0e020054107821127521ba4a0e87331bce39cc27a886112711cce1f5865503923a62031ca0b002600541f083ed05aa195c32883e70c960fac32a93130e660be4680828f052620940318e3d1d861e0c73e482587d619546e08dd11b8e1e0e3748707039251f2031c64b0cae282c328865526260fb41f3873305f23404147829300c6148417e802b002600541f082d505661e0c41288c509ea57044428e88918b0acc62e4825841a38e4747804d09ea573c70447838f063a3c36d88c509ea126c499939b27e91e0e37d844b05661c6c3838db71c5e39cc37486db118a13d436a892f14a21e0c4124db78e0e0fac32a9171039236dc374947d8daa3a66ad787909b6f194423c86550bd238c47088e4109ea16fc67d4063802600541f5865500a2013c6e08e391c5e37e438386e70392077c36a87912902018c24a84c31c660c9c0004d0187da0f9c39982f90c96194432b86552626282c009801507c20b541f58e9928fa366415995c308b236841468db11b4e1c1c373917103921b546cf8db70f22520403184c3098e36ac2f08dad0b7e149468055c3a8fa366415983e107da0b5432b864b0a4236a4adac4f518b951f61f083ed05aa282c1f3873305fa195c325804500861484ad9947d027a570462e547d84220fb41f3873302060bf2670c5850662338274cc657041a192c6ea8db50566011402085211d26383427a95ce9b433a6402880451b413a666d480431c612ebe1ba947c83bf083c0e181df038e38bc7088375036d1cce74c8733175e30229c5c04f1bf13026ade827b0e0e38e25d7c7331d3256f4147827b0e0e36c2399ce990e66370414095c294930844ada47338c96195c50580450a420f841f682d51d325734ad980450e6638c427a8cd905be4e2c7154733808a0a0439984f514911cce14086dd00821c6c015820d19b230243998309126a2d0c41780912716094c5d781671bf5573671e82812b9957460858df4ab9f085460455cd9caa4eec7614e998c96195c108820f27521484505804307c20fb416a8e991b320a24ae1cdc304f61c1c6e84e9984220acc74c84f519b24e2c08595c6a71719441f3938b04f53a666d482891493392413d87071d1d282e1f083ed05aa295c74c83e107da0b5410783e70422570cad98a4914160be2ae5c28f1b652926ad98a490422042c10782112b8e282e1238a0b005156ceae495b31ba5572615782b31c75571eae382e105ba3952ae3c6570ca2192c32a8de305be37d2ae2c2110215570e74c83e107da0b5432b820f07ce192c1088e691b8a39ac71695c5056a14842288029048e0be47228a4905c6042c6f24e9987c20fb416a86570c963a647348dc52b86571428f876b1ccd571671682b5041e084452984f309ea398c72f84510052091c3608e4508e613141428da4ab870f841f682d514af083c1088a56ab73370c1408dc11092374274cce9907c20fb416a820f042256e415882b314ae3702adcc3e107da0b54adc4a5784c2091435f802894a7083c1088a5314ae00a2ae0d5c109e6) (ReplayFast.packedGroup 6 0x12d6114854a8353030405a806319c600ac0b28005052606a2257c27d1c9106a602d8211041e4ea401681a9095e12d42a691990902532c724454d8a4a149c3b1865707da19441f3864b0caa084417c95d0896b40d402d8211041e4ea40168707298645c41b08763064e1ffc2928161037a3892193ce931c0238640e38326895f40d402d8211041e4ea4466884101120a2425a9171039212bc70c89211d2d12d60e1820f1bf6071c0f08e131c9e21940dc8e590b6e1bf467044af80b62334420808922e21d4c2928763096a05820d4c05b0422083c9d4802d1ce60a2472381a9107623c404484af118e211c0628de704fa39f4292854c895f070c108820f275239cc9fa845f0d6215f46708b170b6e37fc0dc81c71c2d06a69ad884527ea03143588de7090209f42928e7c816b00b403180c119c6001401581650dc60aac15780b5107620e441e935b27e623cc0d482f30ec6084410793a914ae0134257854d0a4a39d47448e032b5e40c475144af9d26058473e90312b5e3b42179c6570ca2192c32a94891c5e016cade9171039238444908e4083530a4c03140b580c603040158165016a016c02c80571c96386c8b882931ce902d603182af005a0304671802b02ca02241448293016a392c7198e7522e240d470d81c71c0502d6031830d06020a4c15780c119c600ac0b28005041e084422581a90a9a23bc9f984810df602d49d487631c7906a62258063061a0c041498289055e083c10885250a4e02d49d48e2b1c7a30241798de0816b018c15780c10056059400286570c96146c3b18e93016a058671e8e7d206a383205ac2ab005a0fb41f0820d07ce071c0d484d7016a3044611876f0ec610f417c91711c4902d60e1820f016a05a40b0845f1186208c56b86170ec606e471241a982be0834617816902ce12ba0b2c657041e083432582111ba236c47548e9d005a338c24f844b00b606a441982af1c7209149d4851b09b23a3c6178abd158202d4014804d1c12059441d808905120a4c0e181c71ca22ebc73c4165a6b620a40b2845e906737446d88ea91d3a338c0d4805b093e00b432b820f041a192c108828f1c7209149d4851b09b23a3c6178cef158200a402682551c1234e40b3816d0112503422f41a9841e08442788e571d1d00ae031820f042220cc6d88e5700c603044198ea91b62338c108820f08a63414123802900561c4c74784a5051e38e40268e0910fe38840d48361016d06a602b814f038e022441c94f7035121fe43f8e98837b015c0a781c7037920ce00286e31a0a03043288655274a36a443f88570392178c41989489b53018c0028da10ede0a4c7424da19a3600126b9c9570bc5346e3b78db89a0b34146d180c11b5a36646db80050dc6018c32b83ed041e0f9c325865504220a1cade8da7275240d442b851b1b5236742d68daf09e216043b182f91b6a0b7c68d4d05800a36dc37180c100c6195c107864b0caa08446718289052656f46e18e4d1c8e4ea481a88570a3639242d68dfb1c9e13c42c0814b16e5250e3b18dd4896b071c712447f9c9a392471584f1055e33ba060c063018236c423f83ed1b420f9c25a8d0505fa0a241a88e50896b018c3288655096a0a241498d731ca239e4389887f128511fe0608db100c636841f6820f07ce084474e847f05fa395c74e8db11d1e126cad887d29f5b083c106804d069207ec0ca4e99852639e25d7cbaf1c4111fe0608db11b423b0c6e880631d323a3c24d847f2b8a37c274cc063041e084472bd3a914a136de6d88db700c537e601680331b91375e14782931c5d36863b38004806300c40168dc09ae70a241498e51039239e2682c3ed07ce0844085938f06bd3406365874c99c704cc0928dcc88ff0294089852b08fd338602d8482962f083c106804d032d2c2e38e941c80c7018c73349c58bd6083c32586550422397c5058dfd0b5a16040e589c5138200a2505c20f041a192c32a81971f5a06524a1c5e326ed017e49081c700bd24e612a82ce89831bb4260887b8a1a11ca42ac4f11455212e00287ed8ca20f9c3b7876310151cce107821129dd12be371864b0caa35cc69c85b30f525204243c6c30e9903063b8800480c700143b78e70800b0fb41f082d51416018c7348dc5000a397c02880451c5a369406082851cce39140b7c6e7098e2152060c0451b4a013c6fe8e6503c2014471682b5041a194432a8291050a03047338e5d1c8a07248b887071cde178c70a94c30b7a302c5da8d0502da0edc67140c1808a36940288e2d009e192c32a84690b5e0a1473387ed1c8900160318dc51cd2282c01583e107da0b5432b820d0c96195422c86db09ea148425782b51c5a010c0268da51bfa001473285ad094e07840b7858117c2233461c8d73108202e4044805b00b2015c7308e451c2a4dd424381b5298500160268dfd0086369422c802b041a192c32a873301824fd446388cd108e210412f86f31cda16cc2c28d3b187202e40b380048183125424d80c11ccd1cce0218da504b61ccc24d8e6710ae3982399c04d1bfa010c6d2802b27ea231c466884710821ccc0918005811200145854733809a37f402181d91b4912be325865708b214840318dc51cd20f841f682d52b6903069ca8e6080c7282c1f083ed05aa195c32580631ba612bc2908e910e6636cc02195b31272030404981631d56))))) (q (q (q (ReplayFast.packedGroup 6 0x194432a8d9f0bc216ec59b432780560c9c6e28123022236940348de4864f04bc094811d1b3201a46dd41bdab2e2d920b1c7d3025b3a3c0968e9c82c31afc360802881831bb402284c510f5018e6e48e73042a0d24700402b8056018c23f80c080c7212c0318245048e56ea060c031000a1d9c060412d89323ae2060c84b0056018c00280c102c2212c761806307da0f9c17e8df105c204b20b0c0312b6e00aa096c84b1d863744018802b00c60fb41f08a4906a209ec6f88e9d0e6614ac02182cf1c720abc66d40c19d863a3c1f6820f07ce192c32a82111ca20be416f95bb050e1bbc02182631cf200a422283491d8a16cc704858514f1017e2be8169162e3812018c05f018200c4002405f800a017c32b864b0056091c23f851b01821d8c13e806302c204b41f6820f07c2084474784f102c6114c014804300820b3c71c8e09055e23120b1cdf108fe3a3c10782111d3a125c2938ad51ae22dc4049802882c3030400287631ba103060608ea90056017c123847f041e08440b180430052114c0de832709e20584518432788a612bc51841bd8cae192c28d8a2a82c7018c015805f018206f432b864b048e11fc28d800507da0f841678327096a1c4c6e88e8f02c6024c9c944b58cae192c28d84b519ee3a3c2788dd0896b058425784f102c6024c67784971d3912be74485251d250c9e10782110052294c35f86cd0e9a29743bf8539103629920dec2ab037a0bce0218a56837b37441578e388353025c38c40c187da0f9c02f8707005609ec17e8005048e083c10881030182024c04b8029037a06a40efca1f044e26aa0dec3e107ce1dbc22041a9841a2752060c05f0e0e0014371871880bf06f40608063000a0bcc03181a907ce0fb417b805f07c20304167802b041a077c3648a4713b60abc05f8e3314de38d49f841df80c6017c060802b08fe0c9c24a95bb0cae19443258655272a077a23fc20f042211440228028864f018c0d483ed00be0f8406082cf0056195c328864b0caa146cadd8327097e077e0ef8e4a864f56ec32b86510c9619549ca847f03bf0a04a4441a98182077c031405f8182018c0ef83e707da06f417b865703520f8406082cf00be00ac03180050c960c9c25a851b095e13c42a686b1055e33bc04981628d6304b471590e31bc21bfc29380a505ba53622a6c20f042200a4529854d15a112d61f383ed05ee0c9c1078211008a00a417984b48a9b0abc2938de0896b56fc5364327841e084424b84af008a00a419387632b8e291c53982af205d12be7188de91c920abc29382dd19b50c9e1f083eb092a1274a8b8e391d7216742cf82af1d8a38241ae83311495077e6e182811b8106a60d481bd87da0304002806307ce57140ef82f883530fb406080050cae192c228851b00be018c1f382f7035206f4179d5c703bf1d8cadd41bd94e229d427885271bd106a66e18dbb018f149c16e8a748183017c108820f2752195c325851b048a00ac02180290182018c00280c71b92125c3e981a909a637420d4c6510c96373c3538693147d031e108820f048a010c014873327521bbc42a8e49008608343258655018e111474a8263069238042d9821513f6160c7478e8d02cb134c38c40c7850e39ca060c4531b96215474440b5848a010c014405f9c9a37340158063041e0834325865504220a041438ea9000239dc12293a9008640d422280291d16381475785b30b0a08544fd40318eca3ad2015c06307da0f9c10880c1005602d46d68e9b19c606f4756803105f2393408582df028a37b42958b4c8063030405a8dad00563a6c018806319c6059402d820f04220a3c14980011cee4ea481a917103923a2c7028e1d1d62126c02f40b583be00c405a8063018200ac0b2800505e606a419384f11b96031c0b043279d1214943b18e928353077c01882f300c603040158165000a195c10786510c96195410893a90ec606a4292828f1c7905860b08dca8063083c1088031275237e2179c1df00560bcc6e5849f00c60304671800502ca0c9c37d8942864f016c2408289051e0a4c46c8dc31b82371c420903522e202246de81c71b7d0bce0ef80b500c603040158165000a13c41798e89093e1d8c144828f052639247188e73206a45c419342f383be018c060802b02ca00141f6820f07c208449d482cf0422083c9d486570ca2192c32a81a90ede084410793a9093e0bcc1578e4285e7084410793a908a219443258a5919e200a426384690d4a33fc1478d030c0638da05ac0b503bf018c01580c11b4205920dec063000a0304015876302c902d6031802b0cae083c328864b0caa084405a849f094a3a249d481a9851e522205ac0630182338c002802b02ca083c10880b51b96016c1478dc1275237e46e487630ea605862928dd4818f149c3c18dba816b018c14780b5005a018c0608ce30056059432b83ed041e0f84328864b0caa084406382cf2912016c14995bd1bae0bcc12391710392236470885e91c8221042df808914be33ec0ef802927164fc2063c0630182338c0158165018e00b414482931c9639d438394c322e240d41b08e1b037a380a063c0c10422083c9d480b5005a018c671802b02ca016c0d488d111a623649ad884511e6210406280c701120a2414981c3096a1494257845f0afa05a458b8160895f3a4c2578de882c305846fd827d1bb9) (q (ReplayFast.packedGroup 6 0x85470581f71cf60e141b18b2a9343212c748807d1d5604344b081111ba5215e4d0816f8fa6212c748826d00f601b474f8db309423b040b78eba90971f4c4f88db30936129c7608e9f1d76212c136801d001a215c7298a49850a38ea4f8c26d001a0fb41f0806d00de394c74f84991d823aec4f8884905aa01f4755813f26aa39a41438e7a93e3394c71d82811cd109b61368ec092c3012c287942e9073126c240426d80fa3aac1368db3272e3a7c0158d131d22153624d87d284db001408ac13f018f00fc04e407d818e153403e87d309963b0203ec26d1be6045474f8527018e153403e8e3b07c20fac24e8ec11d76523c2f38ecd06ba382c1988c84822b153408a8dd30096031c259806f1071031e136807d022a374c29a83ed07c20b440a480c690af083c108824700f600a22a6c07d1c7604546e985350cae192c28c8e692b960fb41f0820d042200fc16880ec84db39a403e8e3b022a374c29a83ed07c20b4406381392b95031e32b820d0c96084407580e50096146203ec1151ba614d432b820f0c960844024826d1ca601f49d48519285e39a4063813912c1031e08a8dd304220124107807d1cd2091401484531d3e09b472983ed07ce37cc17b80c680fb01f471189f11cd101f642b8e9f0a9a09b472983ed07ce06845248df30a4e39a417b812100fa5042524ce6900d236cc13682891ca527c61368e5300d625861448db280fb0fb41f380f10a4e0b7403e82f7011a346242bc06f1b6609b44d0454d8a9a36cc24f84a91d3e3b0475d884b8dd2215a2a6c54d092a04546e9804907c20fac0378e9f092e12747608e911d761ba44248d2d0bce529c13180dd26aa0d622a6c1151ba60124122820f04224ea401484531d22125c74f426d822a374c024854d00e601b403d80771be636cc74f85271cd23b0437482630e0e212c13682931cf509b63748e231d3e19443258655206a0d2c1368e0b1d9a16bc75d85e10b76160c6c4484b822a374c29a86570092192c28c8149285d15362a68211041e091408a8dd3009200a42298e9f1be6149c518454d822a374c1088049041e091401484531d3e09f476585251461045605981151be6212c2a689611b6505c63cc81709097394c039802a8a9b04546f980b300d2001205ac20f042202d208ac54d1b66045429485271d963a7c385806f272612fc76041158a9a36cc08a85350cae192c059851f07da0f8410686510caa27c4037806b1d3e388c4fd8e911492212c16b9135099217848778eba949302346968ec093f713c424b8b71011a35c24f8c54d1b6614d432b864b0166147c107820d042227c474884f115a227ea4f8c0b307da083c1f0820d042211fc9d489f115a20b5c05f8a5893f72b5461b802900820854705454d822a03c429a86570c9602cc28f83ed07c2083403f89a100560b540a2807b0a9a3a7a07dc52701f526867298961851239a2490c6270c3a122a41cc73327251e0e10684b597fe328c1138ba2895f24840a3802b001a12d41f083ed05aa0c9c49086570c96147c1f38961095e01b403782f70f0656e441c89a11be613cc1598b429343149c74f8e4b09e60b745a54783864e08346e287831bc912be19384af1b8a39a42798b308f0739842a6c527109512be257802b001a0f841f682d50f06153442495b292c312d41f083ed05aa0c9c7558dcd1cc60acc5924921896a0fb41f0802b05aa01a4039892092870ad462e492f801a042a490c02b001a2484adc8dc4924312bc015800d124224bcae488490f0524be73482b5125d2486257802b001a24847228285125f38b442487fe924312bc2a68782918f35d49fa483380e6042a25ac4b51066231a478c66f080a1fa2463c3ed07ce00ac03982f900d2231c0a58106918f00ac0398069095e1dc43ff44b5896a1dc43b98ec8918b0fb41f382fd2b8e31cc769852b1d4d21fe060806f014607f4096487b908e219629485271d41218610782110fa6024c04b8029041a21844f189a1046a27fa430ca1b10ab089c4d3435180f60d42425cb21168a02fc5b848478cae194432586551bda37d42928dea896b20cc32883ed07ce0bf425a8903101920e65a6830716c112d61f6883307ce0bf41938839095e051425a8de51cc639ac722852905c62d3225ac2892b8e378c72a84b51c9920e60a3865110720c9c32586a7037920e61f6883307ce0bf4193814726aa399cae38b2690671d9c41981470eca1d9c19386510c961aac0dec20d037a2c541178b38837b08340de48338ec600ac0398069095e1ffe72882891ccd1e0e015800d05120a3c71c8e511ba23b046bb807300f63a3c6f8892f1d39153625783270056003432b83ed0ca20f9c3258655051e15344248dc11c7601cc03d88611bc252243b58e3d05fa0b842958cda8ea713d466c44af805600341f683e1095e366c0398db10ea60b542a68da48ea7346c6d846b192c205c22a6c8492b7912d62948b4c895f00ac2578dab1b4a01ec6d182dd07ce03c41f682f7096912be2a684af1b5e03c46cc8da5064e0fb41f0820d07ce050458a8301060e08545928b2d1b3a0b3c7d6843a8a9b03c41f683e7096a0bf467c80f1064e36b40a28527166512d6078832702822c9a257c0f11b323694193802b001a0fb410683e7028212bc03b8da305ee0b7458c95bd050e08546d88da719e63672257c5eb08f2) (ReplayFast.packedGroup 6 0x1a4036806f001a00c41f0843b0f0605bc05181470372018c0de876310f506f67268e77050e398a0dcc6ef059a09820b7c3e700620f8421d8651016a01bc0348783041a50d4325808d037a1aac35384d31d5237c43b28864816b058c1f3803107c210ec1f686510c960fac015803f04da1ccc05a809f0132125407d813f02de1aac35384d300c6530c13d83890ff60bf20b7c4af10c102d6015803f04da0f9c01883e10876083c108816f0052091c03181b9013a045407d8763272a28b405a884710ca14ac75641b989a60b5a0b7c02b07ce00c41f0843b08a605bc4b9813f012e1f4c05a81b908f628c20dcc64b095e556451c40b5806202d473a416f841a0d8a0b1c3e700620f8421d820f042201ac015803f04da05bc0318247126211fc0148453037207cc0b181e105e613520dcc45300d6083c32886550372027c2ef861b095d058e0f9809702c505be035802b007e0f9c01883e10876083c26681b9036e027c04c816f224e134407d89310ec61e0c3b78847118a219473144cd80d600ac01f805f0e660f9c01883e1087607cc16b8718895f08341a9ca1f13aa08bc51f42d7841e1944325821109a2025c3538353147628fc01440b58cae194432586551cc200ac146826d2911015672582871cc100c63288655006207f40f882d700aa091c0e4847f0bc602d4257895102c512be123820f041a084404b80950e6600a4a6183b912e60d8e50f822b13a90d4e106959503790bce288942e816b0fb41f386e30e0e530c13d83b90ec61c643b884af012e50ac17e4055806207c40fe86510caa015405a86e3097e35cc87640b585ae015422980b500c5078604e87d3008a04b202ac2d700aa4d4407dc1390055015616b803100aa078404b8095041a084407d802a80ab00c40f881fd03ee0bcc04b80550182195432585ad0ca2178475c8e9d1c123a3c71085810b763322179c03103fa1f4c09680c11d3a3ae424e8ea885af00c404787d30062023c034806f03c2022c43f805483c31b8c3b1895707ce1944406403187da0f9c325865500620b5c034806d00de01ac17b8e131c2a377c70d828105ba38847088763226640d42228e2503c237dc71385b30a5638642c28d1e85af00c4107802b007e027c04c8733027e09b416b84cb09a6282c17981b9036e0de40b742f38caa192c2d686510d4e387470c8e1f1bee1a4c9f442d780c6463c710426d859a0bca0b7c6510caa12fc26985de82c350d458140318062003401f802a80bf083c108816080ab3aa46f893cb1d3900c602f805503420f841f383eb05ae00c4034806d00de018c371826d02de134c4ab838f0ede11041e2416f8342194432a85e1141605bc140800284db1d8c371806f00da01a4106821104da0d4c4ab808d01f750bc3a380e480630b5c02f80550342194432a809f013200c409c80fb00c612fc26985e1141605bc0018281138a399207dc73307da083c1f38211048e072413d802905fa114c3b18651034219542f48ea91d3a37c407d8ec685af017c02a8363013e11fc12382d686c71bb40d083ed0ca20f9c32a806900da01bc17b82d700c61d8c4ab85e900060d4c14095c71c9a378c7258e5910ca0cc21a9c651034219542f483e707da0bdc7318de51cc239147358e6f10ca0b8c198c5bf1a410b5e26595bf1ccd017e02a86ef04c609841a482cd064e00ac02f82d703c3132c3a38d2c80bf0b34015806900de0f9c1f6806d05ee0c9c1a48445041a192c32a85b304da0cc43b181e12b8e023458c8b4f160e2d3443d805e866300ac19382d785ae02349f68b0285af504c015426d8cae192c28d802b00d201bc1938e631bca371472f8e610a4e27ea0f0c3ed07c246d4051405583c204fc015806d04da1bbc131834900a909b63b88063ab76399a02ac1e1027e00ac037806d011a04f406083910c961954377844504c616cc02a80630ee23822031c1a1041a194432a862f0bd2255c0e28dd1042a2e0a02ac3e707da0bdc01580550342083432886550bc205bc12080631c0e39946f78dcf05ba08540e28b8680c70cac0318deb1d12380c6e580a517a1018e0318e0100fb12643e940638b7608340e5807d00c62e420f0c0c10146133c26884b91416195432585ad0ca206842f08e091d1e3a7403e8eb882df195432585ad0ca206842f08e4f1c9639246fd807d8b7616040e58be8800b05bc03e8eab000a210c6d94005800a38ec1478e68800b07840068049000907860f0835302de3b0403e8eab099a3aec0f0826d0caa192c2d686e907c2098c1a58e7b0f9e3b3c3c387ad0eea1fda0f0c07d1d5605bc76084d11b6612dc74f805b04da3a4401984cd1d76125410682111d9a5314466884105ae382c0f08089021a155c073832685af05bc03e8eab099a3aec76690350fa239ea136c16f00fa3aac2618ec082df01f4755826d001a212c748816f1ca60b5c6f980691b663b0442b8a4885af05bc72987d310963a44136800d00fa3aac1f683e107ce0fac07883631c4601ac03c8db31d3e12847608ebb1a26179ca538e0b1d9a215c71d82d706ba0cc473482f705ba56cc66a48579a260fb41f082d51aed0d8e078816f1ca6212c748826d001a01f475583ed07c20f9c42b8db313420d8c09f8e6905ee0b5416e8d772b6631521b1c1a102de394c4258e9100fa3aac10683e707d625840518dd3162a))) (q (ReplayFast.packedGroup 6 0x16ca3f2cce30fc935ee2088d7a9b5b381402183549af7060c6fb8cac97bf2f7c308860b1af52f7e5f5860717bd338e6718dac9c4313ec8d48a248fcb338c6a442ad855a1f9270fc6e90dca0d6a70ec84f0a39386e0d18cce9c331b2c36187c89c2f185c2b78e1588ce4de2709cd6519f2358212dc25b06b5384603b82fa9c1b092412382f89c1709bca9b807105f53826a2e87e49c0f481c8a282b51f9938161aa8df104c1380e17e82f71c031c34a614dff8cf24e9a6fdc4070b69374e6e988469bf3182c6c84df79be242041aa4df592aa4c926f9c953264937c61aa86f306b137be47088cf09f219042c34de788060af4a2e87ea971f2e3c6f38d169bdb057cab04deb817a1cbc15d4baf975e0fba6f4c041032d379e185830519d906de03881b69b13362415b4de5853a0ada6c4c15f1b11378e213934491f313bc47c4de18cf214626efc40310f651745164ddd8dd61b943bb47378eaa1cda6ebc6450b59375644a82b69ba70d34ab04dd1a29e531c7a04dcf836254da6e6c2c506ad372e1d783b317ad22ae7a391c5050a45621b4c8ab06d137261d083b3179d371e8db82e3241137161498289238d0e1618e8384837b06f4167418d881e063406f821a9b874ff48be4dc1807e02626dfc7ad06ad36f613483a1236d36ee1f482ce9b6f00fc04d4db58f5a0d726d9c71100e609ea6d7c703100d36b61d18bd69b57537caaa88069b5301b4a61410f9faa3cfc0879048832319f40c84da7aaaa452c13b80770bc936961fc87e6981b1f1c4064b7f87ee0fd460647378e6e2dfa6d1c18b06b536861db80549b3f1d849e14d9d8e8e0b4a53ac75514e9366e0d081fe9b3301a403882009b1309341ad4d7d849630ba6bbc29f085a1d741b18bc90e224d226b9c271269135c6322951a9a730a8c1f74d2d80d20272604c0e31811348629f847b0a5d33de455889b04d20e6c67b4d1f8412080c035809c9a3718642b794709a33021414d4d05841e0c7c9984cff8f2e182c8fb4cf9944a46a4536436b85f222ac1b54cf7a91a0f541724cf380ee09ea678c7ad06b133be0bd818d0051338e1d8839d179d29b6335872f14d9338620f8c788683103c1f48341059d0a5e023829699b70e7464d4cd987d20f7c1f681a499ab0c843c84c9186ae0d640268260986f19ac3378c3c985f0c7c0144c118cf2119c52485aa98131a041114a6f8f8a29ba5e8cad1001a01149bb84dc97930be45a682fc975f138c27282a896974c545a58220834b4d0c0d283ee9723107464d4b8f86160c4466f4b87809221225b8c07303912d3603994c29697011c0744b45885a4dea5a1c32107dd2c6635e86b90f912c5e1f7934305461b52538c40f14e12c1e12b82d295af012c23b4ad189be2f2426a4abd80da09da53cc4670a3129d605682a894e709541694a7185a20cf41f741918322088a537c7bf0da929b605e8a658a7652d252fc64d101928b63978a2c94bb1894ab94a59882a038c16a475f8ebe2dfa52bc75d0ef1294e44a958094a30a8c393486188222182524c6530a3128b605e82bc941722cc44b49fb913622d24f8c1830822088a4e2c41126291d5e3ab875b0da926862f195208fff19fc3ff41098de2042241cc05b10712586215954092a315bcacc49038a72567a18dc2372b49090e121831a91f300f45c748c5894e531243fc06b227121ee201932e90cb10548b648618cfa4c4242bc45311f10d0e205821e82ab0d0c0aa42f38de20bca427c0511aed212e2068c90908f1a0cac64843899634b203dc07b12a120a602893228fff1434281941b0fed1fb6a6b82b68f0744d417882ce8e970884ad380e88e67104c0c587a906b106fe34681be8d6b19cc2ad86a4821311bc34081088d631054a7545e381b232b22d4c81727a9144e06d95828a23104410f4507814a00d435844cd903a4d9a257c8210d5511fe17c82fd014e51ba1f5c3f926490f9e340822086cf1d2c9e74363885a1d74403434b8a0e144c32c4331808e0864a6a902a82ab055481943278dde0b2c13042f3809e16a216bc4cb06cd0b3601e86e108c509b680f9037050a3baa0f0c6110c1e17fc6be40c5841e084406241c780e2042a07dc06901f506f63a380e683730074a114163845e2e0a07cc65107ce5182062c245009200a2018c005005b1fb401887ff018a05bc015807b0fda00c4062816f005606e43ff807300ee0fb432883e70caa06f474e8e211be203e4016816305fa3b0c2f48ec705c20cc207cce9d0a56149c76187671d5103165288e6680631fb40188db0805b1c743f683eb0caa1ffc38681b9231e06f41478e9d1be2388471c844b00b60464377816f0056374400e800d005a0294a0e826304c20d241a582ab1c121e440e3814f12060b6c07c884f28fe211441488d3107a031435a8839011213a47478495226906f63f68e6683733a64733416f809206e20b1c3ed07ce240ca6d81c8823f0394006942a816b047c2948b3280c7042c0a14055836a080a018c03107da0f9c05a806900da0bdc02a808b00c639746f38e47023a0b745934063816a0154045803107d60f9c0b1806d070a01a400683e1087606f40318327023e04741798e6280c72cb41cd8b2a80ab02d4037806d00d20f9c01883e1087605bc3c180631be239e402a852b1d85018e3b88062837b378c1438de482df1d9c031c3e7016a) (q (ReplayFast.packedGroup 6 0x4c7aad7c66f0d2a4d648be5475863a0edca3a55ad928e3692276c6030f2e19ac3ef856d0d0a4f5c48c891b119e25542c387e70fc60f2c27688b0ab4f103440e9368ab4b0e4c21a559f885a201aaccc24f0001565e382848aab1b1d0c40787f0aa7b503c3ce953caae701cc9dd4a5d8cfa29723afc2a70ebd30de3308c369c1b0fb4018872907c20b5223fce0d08fd1fb61fd87eca9571054a55554180e251328efc28123bd3c6e78d8f4ea47f27548f4c229135541f65cd822917ed41268f4903d20fa0b7c82451e9a3d248fc8df553788061f9a4d3c235134d54861ed8388a837506c50d551b802e00340764aed8bea1804576550d8c063002005c1770015542e79e8285237953de50f94ef845e2752a5ac6e7296953ae378847695af33c41c44125802e00340724113809611ca087c10f02263bcc0928fa48a2f145c56b54db9262177aa44d4a71f09359e6b38f84823352242d941138226046477154d987c60f6c1ab54d582ae065a795c281051e3caaa50c2452941532e34187f8a98f189426e54c5880e50920c8c411032105fe2b9817ea85b0c84a16538f99de4c52797cf2f271d52d60258474a94f4a8424d92c4a943092416854498cbe19746ae5199a3320c4ca2445779f261472005c5770015526630689e896e7197c32e8b72a2e745cc5924d6b8dd652643a64d678512479a5eac6e708e92f4e330865d1ad518163028bd30bf2359a302c6050bda2f52a46c6630cbe197461c53ef8d224f4c5818229162944de2fb860319913aee75d93ef025604d476d4f4fa29a46fc1428f3e9e5f371479782871e9d3cb633f85189a031af46804d7d882235f41ac8357048a33ba78dd1371e5a0a0478d5137851e0a2489b5489a26a0d6aa3fc0bb17e151f623980130da951be71880ec9aaf18346ab546198c633443978cba863f035c014417f863e05faa2ec6c10d9e1d32005c31f0015121e35c8486a27344e411785f7180530fe33086630cbe30faa24cb25061a4662a16c7a32859511e1f1942ca84756a43a6541d86b60d642078260962f103c58b541b845e27422bcc1ad0af1504e33086630cba3132a08c0ed02955036650822f17f94e16207938482c7058c5ce822917f1058e11a8162a8031bb42374ad78dda2b5a9fec3e307b60d729f8c31f06b9463e1d7918ea3ef42048fb53ed805619629e7c60f17d14f2e87593a5817a02e45fe4be98bee180c5f450eb966202fc58a4b1d863a43aa584c2010692081a18dc69106362e2458e822916114e3e8e08f41051648129c5c5f70c06359a9bcc31f02ee05729bad01506b94d9e3748956a6a301c40398384a6635654596822f16294cbe330865f197d31562a18914969331545a44fe18cc2197c6b14c2fa68630bc1f74cd780de05225a4cfe119ae0c3c5a451e985c20b748f4523f85c648fa991c6c50d721eb26dfc245049636fa989c60f0c062e92988c60319994bfe97f92d586264b5297fcb27060e2cb296ac30918d90f9e06d83e69b7f1b4c3608dbe9bcf0a743cb872f1bcd47de636830118b131568fb8c5506162c928fbc30306222c9a8dacfd5056a45328cccc59061e2cb28c7c3a1191d45ce5128b3aa2db24ec62c4d558c1a180c6aa4d858cc2197c32e8d84a27317dc65351278c0632e2877d1950ded438e3489437160608d45965081860e0c3462a4cf186b21e1c6f88cf0a06b1a142e050318e5e100c8b9502b8da21b1c3e44fe186120c0459f4fad8cfa2192775c019001a0672769c6d10d7e1eca768cfe1042a42c2767c84f110251ac28e4ecd8772110a765c67b27ba1fd2764c7b11cea4952763c3af24193b16a35916704350ca69e483289c37386c64d4e9b830a16ca73ace9b1cea351a74dc7991d35254633e89509c37386c5d44725803e0c8c3924ec381be3b060c0821a9d774fbc77081291e793ad6007800d02053ac699b94009d5f511c4044ead849e4512755cc53045635ba194c78f06513aa61fe866925a901de13b8abd00ee07fa748c68103023a42753cca904563012751d32d27fd3a862b69514981310546044e9f8f261fc272ec1671cb914868d1888128d620a48b385209d371e5c6a14e99a34622043f94e9781664d3a74ac2e323893a4e1f983369d23038410e4e8d87f21fa2745c04b289129663a38a5882e7133c0b947eb87fe1faa742c00f003e066a416d5612b4e066a196c891105a0cb415c4367882e0d9a73ec41707dd0406010801b020139ee3dd85f10fad39e62b887c89cef19e432c85090b6539d63cd8d949ce71ca41694e6f88424bfa3c5c78b0f5d39ae3e394949cd31d1444387f29ccf0c6419a45798af20572732d079247204647c14e5f8f3a199c0b594a09cbb05ac6254e3982da38e272cc3230711395e3ae82f8981b10ac6064a7582da1e6c19b42ef85de29d272ac6ef1c91394e13782f69ca30c8c1f74e4f85a239360248e4b8dd2098a724c04304c5391e37482d29c8b19bc0b6950c9c871ae43d74b05aaaa537c406405180a22c12720d339066938f637287ae9c7738ec69783a51a9138ee1ca839b1a6938e69a98336910f0b541688049110d38de25c85e09c67008400980e69c63012402383549c5f10942664e2b8826389e40793689c4b0eeca9442bd87ea0af2305c60b2205388e00681969bef0d64026835699c70bf417c80732855148633c85210ca6) (ReplayFast.packedGroup 6 0x24524decae113de08a44de4aed882e1d143f94ab78816101c4ef4a018a722ab24b1c45308a21594af1486788aa1144abf485f8ac250ca328c6510d51211633a95d89047007400a942f00551a6e34d852b0a4a40ea34dd1e30a4e40fa2edc5db024604bc7ec45db9e8604a477345858222045c77345079dee048c7d44499841a5792222c815088a1ab2223c8192a5d11162b0803686eb0c64722412d8502479a07ad0f72441029634585e0806f1f4c01ac0a5006a00dc07a8aed278103d607a8451006e0294229812d0d365722052c0f50c1a28fa01cc68f0bc100d601a80f5014a00e401a8375006a00e422280f5006e571424a8453003a005422b85e10ace026c0f68af90c0e2ac2222c68b06eb57ac5594339a44a452415a8fd0807357bc01c845108a64a32130c3bb298900e62298451025a1b1c35f801d002a00e49359223051a0a1c8c08b1123b100e607a80372b8a1254229801d002a027401c9222814b183455b403988a604f409f8038806f03d422995ef06ea126425192bc806b03d419c80352bde0dd201ac0f5067211142298451006a0294096869b0b0a00dc28340a58eea111201ac339088a114401a8775006f10cc90a4035888a03d401a87750a0d00d600a801d2b8a125404f81c3027e04f408680f5088e0ce435f845115da21d42ed921520c63fac88890bd00c202942dd814f042a00dc01a81a722ea219c13088451715111e19c844501ea571424a86bf08a6007400a84511d12111c34d809d013e045409e88231fce483c82e925910ea176c88690b9042a00dc8b78263195a5264500458581ea571424a801d002a026c0f881f715e6183430385849047114c2288433241d111e19c849501ea57a41ba4339ab8a125400e8015013a111407a84990946114c19c844708661dd491144478866487a19cc0f50946126424a86c70d7e114c19c871925790ce619c80f50932114c8ff8aed24450ce6ae2813f027a03d424c8445092a114cadd8aed007341b42298ff5014a00e435f8447003a005404f88750bb6445c860833900ba053c10a803710be46044118263195a258aaddc49908a61dd49354445888a03d4ae48aed2b7a56ea576c4952b8a00742ed801510ea027407a86c70d7e114c228948112ae159c05085e515d9572622895c909324abaae4c45325a556f6229845108665722addc45308a256f2866c9d5045625ca57cc45108ae2f62579c5fb01e91616229845115e6375c57c450788a2141c24c925c8a0f114c935444588a61144add437588a61144946849d25310906555845b156103d624a86c70d7e1c6422892a12b8a005400e8495013a1144afb95f3027a045407a86bf0d8e114c0968b1106ea027c131832b0386111c8f3900320f60904033828724f607c42228349223e4bdc86685850a0d57de22992c481eb125436386bf08a603d438c92c481eb03d41bad5ef247503d624a86c70d7e1c64ae28015003a125404e84512be604f408a810d013e1b1c8cd900305020a348f3927b298609ec0f883b905b60dd4a7b80f4abeb0abc80255f3a5b6125c95055ef892a57a636386bf0e31575e909849b2441571622884532bd2575ca5387752b89529ea5384a1094e4a32af4d5d72bd21dd4af78f84abe31a3c32c55ef88a61144af6cf6f09323d7aaf5c47b1559579e2039526abaf575caf34aed95da2be42f78af2abd3114c22895c4abcf114c22895e71eba3db424b8f7aabcf114c22895e7093e129494555e788a6114494b849b2575568633995a0abcb19dcaec469b88aa115c34d86a10cb1575eaeb845308a257947ac849d1eb5579625184991ed5575e25395d6abc7025c26b55e1a53a1a8c95b486f90de23ec2c455df880e1102aeec9bd0a7226faaedc9730a8228c2aecc68d266d575e22984510952128494441b983720412921c58508c943de92185bf21ed562e03685da9baf15bc6eb94968f531ea4a3a48798db6562a429c5ad29c216ba11ec543281908ee33886a681eb070c83d80a5223e017407a885310f208ec11e8215086643340fb927a86eb01b483d95d7013e01041ba83db0435575e801923b195a0244aeb94ab04ba466c146927b0bb607c48668037223d575e1ef829f04363b140fb919b051a49ea1bac06d200641ec91d80430082466c866821b051a00dc1ef927b223e0dd47014463807a118aad8c6752b61562e01c95d6932b15b44ca958aa7a74f4c9f78b389713438ca1b8b3886372e2418d8b1316ca089c59155d789ea4fd2aead3311d4e2ce2ae9c16317525746654822718091b662ea914088bb1b642bf84ef08b9573e7c985552029231e27786db118e154aad8c40d2b61402e2ad85670eda1dac075900a9f7b0ac47de55cd80da010c04e55cb8de24c7aae3c40b04355716ae295c71ef156eeadd92c3252a128c96555c9a48a48b424c921cab8f4a5425392caab8b57147c5849b254d571624c84a11ed156eeadd92a7092e4b82addc479093a56eaae1c0db0a3956e6adc89328a0f053c28355c185064712aded27109324992addd29f09324b0a8e4d17b236615fc8d2513b9e72126479d4f318ca619242d541258c9a1a92063c125018d3c7689d8f1d1ea20a0c798513ba3920a44145913aa393459414291c8ab734e6c23255b78cf216aaadac06d04f5388e00c8e22ab6710343f955b1903e1fd298fc6710c2a)))) (q (q (ReplayFast.packedGroup 6 0x1ac600a86b094330054a9c4757802a1d5a508c01526f9281600a959c94030054ad549f5802a566a4f4c01526fd279600a951c934300544d049e1802a509a4efc01527b9244e00a8912833f00540cf46d5802a1b52014c015005127569c986c309cd273e0378e34937f00fc5ba49bd8ada26de333953c9367011423849b1a36217824d5c06d10c526963838da8933f008c6324963827e36da433c04100d607b404d46bf8ade18542d54509844616b42d7804b0de2142423942ed802a10a414f831d05da34141088e0d1c6200a49a88e528933101405f8cb0804f009c63242bb849e0aea18fc015019a0c7a22ac01501a64f1a229d0891dfe07147824445802a1bbc58540c5802a03140154241802251ea0efc1df04823fe42778fe8848313cc27a929683bf4b7480284f1254500d6a068cbc804f2fc41178c5880472fc41148b94802b005424c8454803b14dc22d929c802b00d486681df002a00740118027147e159c40a868d18de258c518956d08a6042c83c41df8d7e219a01ac03508aa11140ef40f9a9f2558201ac6bf154a00d40ef80f90c3a115207cc6bf1566115435f8aa5006a17ac0ef84990c4603e44f28ab1157619a42b6931d0f2e256447d858718de0902422c8fb11c51116313844483bf009c51f849903bd114e00a8453258614ac97840f9802a03e442249938d1a20124c7d3e50c59077e35f81de931710ac40549878d1e525a4c0d0511d2a494a4bfc425269125e606c82ce876b0ed4a94497390264f524b3cac31047208c1468281238d208e902828323811b4646085f728291b3621388068d8f07f40f885e48d7f115400a850088af0004795950a802b009c51f849900291146333856d02d654f20b2d2b725e6125c96c4015804e28fc00a855b0ce656843948450802b059400a8a2a82cb009c51f84450ace1a7434b8823266d00560138a3f08ae2084a1f8027147e27544b9867112ce115c36686bf002a008c076874d02ca009c51f8821088a1afc36884430f024d543d68ebb133e25e44c980bf0e5e1e5c8074165804e28fc41084450d8e1afc0a581650f0125ce0138461147d259e5108457943e433422b886712c71f4c51885371455219e0138a3f088a189c0ef451ba25e45141448f1288af009c51f88150eba159c22b9279086648e222bc1df088a007401181fd02160522120c241154911560138a3e88a300c4aec443f908e1684ab041df83be275213dc31d1c0900de472891e804f009c01b827b101e10644238683087e08d44d5443fa652087c769427b806e09ec85c8027046e25ca13dca2b004e00dc13d867d08a2115c11a94171d3626aa13dc037041a09ec99b868f146214e45228a3509da28e213dc03704f628c21cfc29f06a710b47f3427b8cfa14e43438027148a28d49eb935907d500dea778027943e109c40b802726e20d4c2b2855f003a00540118443293a03b413d8ecd073e1d74085814103fa00da13dc27b143d0d4e50f8427102e009c9b8923f102e00740118ecd073e110c3ae810b029207f401a835284f7109c40b9371247d09b634a93871235009e01386c70d7e007400a802312e6040c50f8a31087e09ec508830901e6411c81b8269143245ac131826d013a1344825443f902e109c3ae83631fce0bec0e483df2a4d10f63a1927c873f205c21385a9100e1a3c8154297a366495414091fa804f576c4c590b9004e0a5c40b8ecd247d0a5e4c590b929ed009e4c590b9004e0a5c4f28a9d045226f214bc867217214d440b829713ea14f44f48963134a27841cf8a0506561afc36887af08790a5e40b886706561afc22986d108a210fc57587af052e1e6496c8497256d10fe29e8297902e219c19585350d7e1b443d78229052e0d4c4d98399087b1e641e1928686a7258c3e94297959e258c4e740279316009c14b90b906a62a744f0822914010d4e4c5829721721a441a988171d9a45ac4d8822913bd0a5e013898712fe109c40b8407052e0ed421f4027804e146c4b342979302150454f4027931614d435f802708aa1b4422887471e5a14746f0851900ca192c4c38427102e102421e87ad12fe0eec14b898e92ff25fc2a08a8c931f29c4161938492cf262c4b381c32bb642e491f4987930e2ab24b3c98b12ce26dc542859b13c9261e2a0898692cf109c40b8ab70881146e1b0898b0a6a007400a845508a2008c1098229137a109c40b8a0101ca146c3229579020a263c4df854112cd263e4c78541268a25fa4c7c5352852263a500c4270a6a280429e8a8d268a26fa500c817084e47a44b1954b150d258e40b801d0046258c04b81490c3e40ac1b1810a937b26dc556853d0a822a944c3896310ce17ac30f862515762acc55883a10f2e370a4c5c5350d2228042138817158e2b5429e85411582262c555937113792b1e29a8a01102e109c2a185470a72263c563937113ea2aac11495dc95574dc400a8023012e5274a084a0194022aaaa17c42707dd505e35f86d10f5e21843d6533b81b2051a912c66923cf1e6c99a50f78d06106493e936921ed44fe20b9416a21b093c186914490cf157c33f8866a1ef1d143a550b988aa1144340855f01b6146a81fc7452a993f9e3ae82fc9e8720749f24f1f8832088a744c6812ab52e2e3cb8af89623455489f82891e3d2be61fc951295e70ffc99d940e95c3025c10449ef8a72) (q (ReplayFast.packedGroup 6 0x29e4542810b0ace52bc31381490e3207f4411800290ab21544e846518c961942542c22b12dd284e05c8a1294c3092c1228a6094fb1a3435a4a798d1a55ea534c28123e1299e33387970be256b2530c355031636fa35ac8150d69292e30d86ac93ff0c6472f49eb8cc2369233fc67f2b19275e34586150d49272e17182e12379272640888469383175c31846cf8d063c7a32ad4b90fb5133e123824522b2570490644398ec6454a0eec24f060245620cac74f13020b8416f90408057109c01541058b22145204dc55714f100ae00982490036092c010809b081a38d41f7802b2b4e03b204dc6c10da604144e49507140e0774203840b08721b3c3d781950d921b0400982450042026c52580e501da04fc32a871929fe134c4ff8e5313ae091412789c1212e46849f491788137065439480130036272c4ee8a410e5e27fc3c084cf0136157c2b38add045227aa267c4c5099e02824ffc6c90d821c64a7f84d301411b3e4e4950703ba102c20381950872281c08287290d9e1b2436086d303fa1ebc53089dd014253fc4ff8a85098a1e02530c6c10da61ebc39486c9002609140108a4b01ca04fc04b87190f0127fe0ee950708722724082801b13fe157c80b49ff8d9253fc32ac7290f010776a8389c9020a1ca436080130492006c369824b00420fbc32a864b041a195c0158f1301da04fc28c8a61032a1ebc0ee81fd012e123c23a41dd8d821b4c3d7820d0e52195c789801b005604fc3258013004203b428c89ff041a06544e586c9048e004c00d8245013e53fc26495bf1d7207746fe4a618d82004c00d80250da6092c12283bb013e119c0cb8db4832b004c01281f703290a5e1238245052d292e52582b505664552525cfc105623f6a4e4c105102e2724a224a13848e09147e28edb050a3eca4e4c4071392091c1228e3111560ac47908289228527fe012820d002606541228e6d1c1e38fc1588af493bb2a5c3cc8a8e820b00c49a18105102e27724fbc247048a259c3b78f1c93bb101c4fb8a4b048e09244ee83011cae29a24fbc9c91c62091c124879913ba0c0472b8a7c93bb091c12288aa93931b0436987af048e09144d6cb111d96470c1428f44820b00c49a181050816101c36486c10026009436982452a0e10e47968a610f5e1c64a7f84d309a2025c3568195142626b405089c113923bec4ff8167049e425a4e0c245138208a44ee89f6938309144e089dd849e47224ebca9313b926b64d689d694c300c49a184072a0e10e45098f3714cd26b653082291359299e53386c10da61ebc3cc93089e6f093c799c245235d2a4e5498229135d284e2038a129e5b25d44bd86c10da609143d7824f133646ca4edd165240e0abc7f145db8a3606e679b8285236d041601893430816004c010810d01ca276c08285db1fb204ac0889231209a491c00984d11a5904169a1840b0026008408680e51e5a04ac08881050026008408680e528521b3c36486c10da600840dc824704920be43b1922e820b091c124801b00421dc43b382f9020a412a796cf2d0ee23f5a796c10d0d9e1b24360824704921b4c01094291e5a0be40dc4f2d8eca3f724edc0312686101c2058f2d0026008408680e5025204d408e8f331f52276c3b18ffa93b704d412381291f8e092417c89db1ffd3ea61238249003600843b8876705f204147d34f33826a04a47fe8f33048e04a47e5824905f240344edc2df14f608b44ed4f338eda404a796c0130042043407282470492006c7998f2d025204d408e8ffd1f52402c17c81049e67043400d802128ba156c08194289e5b1b0436987af0026008408680e51fb2493c0958e31246202f405c855b13d53cae802812924793c4e009801b00420834072802a805b09241258409294200b41f74efb95261e6457e499b93361e644bd4ed3a83628ea765c28f05023cca74dc1db1df506f620480130492091401081bd29410af64ad895f112a22fc15e83d108693a562c28a1a9c671054a50458584562742283c5850a0d0d9e009802101ca0d9c71941d783ae408c8bf4395872a0e9454d4e538aaa1ab271ac20d08324d0a291c0130042039429180e89c63292c3cc8a66939726bc3cc89ca95eb292c4d6816713ad2a5e54b879b15e92a3e3cb8a8e9bc31cd46f0880b0c8a193c3fb83df0e4d37861ed83e50fee19243934dc394564ef26dbc7c3158535f63ae880c99df1c140e94cd9966614e459840e7802e00340734cb1863a0edc1ac4c2f8fbe199c44f464189f219042c445338d1214fc23d853296eb181c22d86650b1d2c5e18193fe96171b949ae4aebaa3222c2370c6e110112b560af879b0b152b3e3e187bd0da9111614f937b05ee4d0422282ce958f1a3440c842710112b0e34788049583104c3fa4abb8d1a19d440486e110152ade3cc83a72b590b2e33b952e858b0b1416583ee95671c0c3c786d4956302540478028802b029c02380148dc31c243fb871d033d118e370858108c52ab603a848c90531474414800095571a2c7dd4aa58ce615743554a9f835a06c418f434f80920b241a79566953b2c743e447f98096145c23b86f10ff12a3638f8a878156139a00ac01521d12a1600a947c94e300549c74a6f802a35f2522c015162d28fe00a8c2e947300547654a35802a33ba0d2c015034928c600a8cd8945700545374a1f802a54ea23fc01508fd) (ReplayFast.packedGroup 6 0x940158409037b1dbca504067852e133c03381bd1305019e14b84cf037a0a5c267836700ce103c530406786ce2ae414b84cf05560594123824512ce1b4c5418e3d201a0eac03391688b0b1dbc01244cf802600840158a4d01ca260c4f1830f01722c4214bc0250d921b040098249048a008421b8297099e1dbc3ba8719263616144b780e5140e132c28e8a0d149a260c7748aa7061e3f3c7ec84ef1fa5283601284cf0ede0a5c1228249263625bc2914a078b0a0a5c1228249004a133c3b7931b12de10dc291801300420394526898313c60c3c509496f848a1b243608297099e1c6404b8585049200943b7931b0eea10dc0098021029603b44e8880f12dd27460c58625013525be4e886c1048e1b4c12287ad135a1ebc1178823152e1e5c57747af95721e5c55746a79ce21a9c5354585852e1b04369824b048a10440c187ae899f16141228247099e39c46e881f7052e1b04369824b08221ebe17f85111b69161621b8e350049148e2918584899f10dc14b83b715362a045358269099e1a9e1808164899f091c8e04297886e0a5c2678a1a886f009421b802c899f009436082470da609144b78dd10eea115c35381fb099e1a4c79a87af135a277477d81851045026e04d86531c291a9e122824712de00946e8877508ae1b2436087190da6281cab087af135a277433e862528e2133c32686930d4e3bea503c025101e1b0412386d3048a1ebc4e88823135a08bc77d496f9e6a10bc1df81f7085e0e440128815150210ac4b78a411da628341fc8fc127fe4cb47448a0714813cd640780249e1f08547e64e71861a05926fec3af0371133e12382451e9d0dc61478f3486df0a2479040259ff600921a2c287051a3c3a012c025052f05941868301150229aa012c6c90d82091c1248245004a0a5c2679037078e0f141a28e711bfa22ac1b794f50e32134c25f83710bc90a5e01286c90d82091c12486d3048a133c81b83c7069a0d147388dfd11560a5c54e871924ae134c3e59244a06f0094123824503ee22aa815c5610d59408e1238245229246ec14191fe88c727748aa8067848e470c141920a804b42a412382451156133c6fe91c522b21b24360801b004a1c64a7f849509a612fc90e9245245a118c03386ff11864fcc0048483295243ec2db925703e253ea136c6610c1a1a1c29e826c934f269c50d500f8ab2052a806c799150525a633b95588b0b16144b44fff8ce218ba7fdd42100553f9e33a856728c53f8e0c18e049fb7093c19d4a3b8d2600024d3c9a714753f2e55c872f154d3f1620883e685b30b6410d4ee9949a278c05f8aa6944f3ba415a8f94940f289c5128a069f83083420a93429f7719c42b086210d493ede3309415281d3ea6059893c9e6f0ebc5c54f33881e2c72796c8150595371e4ac895f114622fca9145238822060c2918cac950b0e9c57c4969950a25a20dcc247048a146c6e381b89e4b213c02680a09e3f02dca6d4f1da9be5554402471d8efe1c743c0437f8c3651ca1bdc37f06f60fba76dc7051d9701e49bb4ea78166050247cc4ef1f6e23e2710c72f1c4114160558505232d3a56ab089c90b425412749c20d0d1e15bc28a89509cdb19843cc8947118139ae20c94ca9cbf1b9437187f09ca31a3433887190c42158440a86a49c1b083c4f28e0c9c93014428e444588520a7c17b826f082e11144f2820f1ca1111620b8429053e38349da84449beb37d448d4e3f8e8a54aa6f0c68f1bc133de2108cf69c67178ca55409b8cf2026a24cc66d093138c60b692249c1f00ec921445d894611726f0c1b51cd5275e33889d69b3b203c6f04ab384962aca555c615155535f62168d7c8d7f19c435f49ab89a626aa3d4c4130f512a36372945494630f94518450b8a162a325e3c6e91c9112e625c8bc6865b0fec1964725841e1c9267bc30719ed29c62088a709a431a246904a2d880628b255dd5951d4d2a8e3478acf1011133621184cc8dc31a3c20684270dc125ce19287908dc3204c370897294b30a7c52c4a47864606b4a27497990222aea0b2c165150228320b2ca47048a38c4707824912f20594769485581ba36720b2c2450492291c71889791c7e383c36486c10026006c36994ed1046159c55c86ad10aa187431186270f5a12445578aa308ea1e5c0b24e319c1e397c4c1811d026a38fc16d824702023a547188e329cbf383c71f82db048e0c2c4b78101150a06544b484150cee52843b384609c7f383c71f83070612260a71fce0f049209144bc8e35902a3b4a718c1950ece41e20cac19521060b748fc4e0f8812528439480310492092ca174979882a25e2523c02b149a0c1c5408a4690ab215450d4dfd848e3ccc926828123e9371e12382450737146c140828f1e4900b6016802a86cf0e6c1b3810d12dd36fe1c983191d252a4e20c8e269503091c1248a9287370d9c086802115020e6c51d4a81903a569c2068683207e2d2a1cdc22d13a10e561ca8a8307362a02588c247048a3ecc7e282831f991d2e189830f14990d9e08680210cea0d9c20c94ed10364da43a54afd8616371c8214af58af646221b3c3671d292b763b382fa86cf0d9c1248245081a0b3c0154367821a20441b3496f943625bc11b8a3a952f208c57e4a93885a395a547c40f06a9208e42a89d110461874a578a849047274442a86c90d82091c00d82450042))) (q (ReplayFast.packedGroup 6 0x1afa222c44513ba52bc4b249dd888a3cb24e4c81509164e8c4e4496592e208ac4e949058cea53c247bc449089e503c3ce9406888b111434688f71fce08ac4b848f791ee274a222c4450c4617ac52188ad1465111647b84450f6a18bc3388905134608aca928964920b1ed4222862f0ce223dc1139525046225aa3a5c74b120927263ac8992935f11242258083095923de22284e911ee267640a8677041a1a343da899d0eb2122c4d7859f0b22562449e49af8892112c94a499d8cee0834346899310160f6c21593150442386454380f691ef11142f587b50c5e55a447b90070fde267247bc7b5088a18bcab485eb0fde26bc3da84450c5e55a434685eb102a55e43f788f714ee2a4457b841f136b0c2c3cc83a70cd62be247bc449089e113433288ad15f629fc54c8ae90f3603cc2c38d2111d623da3f7c8150cee1184106868d139249f49a789070dd61cd43b3850b052e264a222c5eb09d2187430a87ef088a270c4b288ad045627344cd89a2888b1fbc30e89b5046211124dac5eb0c2a1fbc274861d133608c44ce49af959a22b4564499d932222b44ce49a78d76139a4cdc677041a205434589c924fa1bac39a838113261d640cf810127ce142c2738e850d9d1fbe30a861d0d1617ac3f789c3044e266a3f7d0070fdd266e80389f88fdf266c2228fe7115a1fba4cdc22b134d11164da896a86cf106433b820d0f6a112422589c910220d9c084927d252a4a7c3b389930e1e1e1c3e484450bb1260e27b88450b0d1fbe4d78a028f6b266ca57861b1336158c34687b52ac61fbc80394af0bd6189c4ee8983140527764d788ad044e270a4d7c2271399266e2b094330fde189c4d7899b136b089c4b249af92e2189c3f79575134f08c44d14961863a0edc4b0499b84561fba4bcc97915b1260e4fe89f912f317c445647ef9306082c50e897912e2158c4cd8a430d1a20643da86ad149628cc2f58a370fde1a24517499b805228724c1ca1d130600a45214983943a25e4224844d12e2274c33b94ad26ca4cac50480b3145219ac4bdca250e5e13fe4ad88e509fd25e62b08a1d12f2075433b89d292f320643568627044a26a24bac66f0892113c3cb858692df19bc224844f263a258e3cb940692531ca47354923916237ca489c673270523e604b820091871f1c2f248ad8892113c3cb8667280e0faa3f7c6670fdd227e269814890471e5c333858686cf10ac1b347ef8892113c22687df0f2e18de98786428b1b163431b858e8f5f1c3c4e7412d825a466a3abc29f07ba0c8c16893410092006a24dd2af09364b4a3a5c44d089e227a04dc4670c4a19e40c28a5d013652ec2b9857102ca034421b87218e2a137a38fc41501b24d02370c39d07460e645e046d580ea25221c2d4d907091b4e0ba83548d9308f43e9450d8a1a5002360c305053a29b45058a2c8d63105411046a7885a4d22033c13f007e01a4a18806712c5161609c8dc0888b1bac38f802080130024222452380123832267c0090dc1118e0048aa2802b002400a44558012370a21bc00915610e560048a9e870300245674367801225e2176c00905d90d560048454863f002418f42cd801229c214bc0091d61092e0048a388493002451a4247801228aa122c009143d06f60048a18837300243ab41a9801228420cfc009140905960048a00820300244fa40e5801227a204cc00913c9019e00486b0805b0024491402b8012277a014c00912250096004819e8043002436a401b801200a2009c3810fe9002600488150049002600984370012269a009ca81048e09144b380250ede0024124801b00260ebc1d583b3135e00844da401b82ca1a9c155802a80270024009801b037202640868247048a259c36486c10e3212fc2658495004a1da43ba876f228a481c900920923fa408c29288f880434c6c0154009805a0ebc0048247048a0a5c4b386c90d8206a40dc4009805a39c41238245052e259c009801b0da600841b380671c7a03940dc9145236e482c4948721013a134c81191fd092a480c37f857f059a230c9f9800921e607b405089dc81cb0ebc016406780ce0394016402180ce00b401080e5881e148a010c021005a39c41238245052e259c369897b1c7a0e944cd920a8043019c012802d1ce20a5c009824500421fbc20c8413082e25ec0728975074a381a033c067005a39c41238245052e259c369824b06ce38f40808823043e118a080c24b037a09141248247052e259c012876f05a23c4c3b48067005a10bc9a18a8108560e541aa8a7b02022bf21aac2370059092e1228249048e0a5c4b380250ede0b4403381bd005a39c44bd8975075e3ab20dec02d048e091414b89670d921b0438c80971bf900b61238245052e259c012802d049606f4015424b899e00b4033c245052e009436086d304960d541ab818b297d00b60338247048a0a5c4b380250d921b0412486d307b60f840168585081e104c526876f0e32025c0dc89f707423f2c54d89d1115a1ebc4d6458587b600b4267ca8300ce091c122829712ce1b243608719012e0eac0dc4067848e091414b89670da6019c267898306ce2ae42c28415082229343a5896e8b0b019c14b8013049616147f18247048a0a5c4b384cf13060d9c55c8585149a1d2c369896f950638f4127900d22a916161238245052e259c2c294a0899f091c122829712ce) (q (ReplayFast.packedGroup 6 0x3a8a07cc65f0892113407c8e9709f103e6224844f11c623ec07c403793a6111427d87b50c6a13fc01b956107921a14224844f02be061431b8ad90b12233c48d88df0d2900de27d87b50c6a0f2434284ff089211342a3865f269e02cc01b43c989fe262447b956102be06144c88e97079113fe52188db0e961d9c27f86850ff2262447b8449089a1a5448a891b0a5a25da3fcc68511b6112422682371552151c34a89151236293c296c8e1082a554c27c44ff8ece1d2c52188db06ce266456f8367156a14b4578867d0ff213fc397938114c513fe224844d09fe3a323fcc367016602f4111841514c51d9e3a58a4311b60d9c224844d2b8e02cc3fc899915be208c3b384f890470d9c1a1882315e11fe63a58343148628cc3fc898909da23de29c898c8ff3236c3fc8a2891bf150456947f98d0a571c0598449089a151c01b47678a762b9a3a5c183030a290c3fc876715b21d2c54447f9830606143fc89908ecf060c0c283670ece237c5784767830a151c2768a328c6b1ed427d83670c6a4c64ac1876711b62b8c32f8afe91b70d9c330866b15bd212e0d681b106a91d9e46d8a428c6b13ec3da86350c6e11145199561269e057c0598449089e162447e88e5145203bc517463786ce212c578866515bd18d61b387670cb618d431d8d85265218dc57f48df8e962a523b3ca331486236c656876691b702cc06c8449089a28244bd8a289047238c47d88229097197432f8ad88c6f0d9c578863715291ed627d86810f6a144c06d9329269e3a240af8a43089e28cc4db8a148f6b13ec54987b5068611144b8823714391fe63a5897c8f6b28cc521859b0ecf28543a5c66711ed18de3ef8449089e1134333879d0c6d13ee4d489d3088a13ec3a5823514391d2e3428449089a1d9c9958a33145219f432f936501661d2c01bc0370d291d9e1198970806f00dc27c45c181ca24f2179c4190d061fe4367804f05e611dc3768e6a89f70d9c224844d147a274c1198685046a19744b88a1d265628a42e0874b09f213dc059934f14861cbc27d474b86ce28f4334c539145d1706224844f0896237c47188ed11f617022e1c15f1d1117062e181c50b1114b61b388ad156911161b38a3c87931124227844d11b50d9e1b38445146d0d9e3da8a2306ce14b44ee85ef079114b64ee85350a5a196c0ea452d93ba206422287b50a5a2b2c29a86ad0bd627740148ac703aa2b343db86770fbe279c10589e50e9514b629a89dd03aa19dc339852d0cea14d435685eb13ba170433486890a6e2b8c56387df0f6e1d2a334c67315a619dc33a89dd06ce27cc57484272842110452d840710e62a2a2e0c44515b614dc572452d841627b429b897886cf0d9c50e8669146619c434688190d561aa42f58623088a14b44fe89c70ace08944cb452d8a6a0f2656387b70a021d3c517844f08961134344852d079217023a5c44f08961d2a334c4450f6a19a440c94e90c5e0b2a334c819059619dc0ea84af8d2e19dc60b9161041a140428280f6895b1e5c24c4445888a185451984ad088a17ac257896f148513eea108a08895f12bc27d868b0cea260c29a86aa89f713ec4b8868b095e2a9451444af90322772256c9dd0d1612bc256884b0cd227b2256c4af095a14d427d89dd131219cc0ea44af895a14d44ee868b0ece19dc2574767895a1ed44f3853713e512b627d84450c2a17ac3da8449089611343b3884b13f2279c4b589830cca26e447e88dd11ca12b427c856700fe02cc0a548db8cca211627c88450b11212e95989dc8ecf13ec4ee868b0ece19dc42589890ace12ba425c9dd0cee27323b3c4fb13ba1a2c4f6896b0cd3208455244fb93ba111430e86150bd611244ef89d90ece13ec56c89bb135e236c467882315c619a48c695b113da305c3c9815f0b1913ee3b389d913ba111430e86150bd611242268975138626bc46d88e1134627e48b080b309f213ec335872910962bda4d1c449089a02ec33684f892eb27644ee84450bd6112422789830cca268c47e858902be4c144dc89750cd126e64118a0293471d9c4ec89dd088a18742f58449089a237447289af09f202cc05d916113451d9e4ec89df13ba111430e86150bd61ed4224844d157e26e4564866513062b34112882313ce23f43b39160930719944ee84450bd61124227844d109656c43948793130527663da89df13d2276455f49e993be151429f8ad293bf19cc4ee89cd8d1620842ad86aa8cd319a44ee84450c3a17ac224844f0b12161c0b487932b622732411c449089e208a4eec3671439276629d8ac4933b138c01049858892113433594fd1449111634584450cee55da3b3c8e5016613e2222c985021a11141b387b5143a1404014881925061ab44ce89e713da280c4ee94210ece03ac4ec872f1e5526762809421201602ec05c8a54930b1a2c22289851032520c356898912d650849ea8977017e402a4c2c367295e26124bcc20b13e5111634586b486cf11146378979133a2b8cab18e950a6a0d9a4cec97918de27a422289df15b2205416592831339277e30388ac92f331bc22289ed12f208ac4c4497998de1a3422294af1fce54944ef8ae30ce225e456d49df888a18744ef49e98f6a11146378abe93cb1a2456249df93be26ea4f1c1a9003611b42d649df844e27b2246c48b091a1ae4006847293bb181c4fc496588e6) (ReplayFast.packedGroup 6 0x28b69c491b1071526c64d886f894571f044b94a2991823332096c12d2475288e72782d4943f2ee42ef487d841e21f250ec0f31981286e0798ba29433145c26f4a1785aa1bbc1674a15a3ca0a247c14a138e960e04010875915851faea1c87ea9423328c0798c6c941f1a3cabc4a0d8c8e2922504c18b1c2d281e15187368e1f1c3c38184dc80f315bc2ef80792925281666083eb198d280e597853d166528063478d7c88931a3c22449ff9f260b4a4fed23920a2046c7a349f9808a013c10049f78d0e2cca4fac29f299d27b63ba8f2e93d3105498a46e193da1b844f449f38eda457a4f7cc7f118232aa4f6c6e107620e9c5df49e9979a0eb469549e7a8b634dc3cb8d3293bf277c4a846f98c8e1be24f2c7270041277ea708d1a93bb2cd459683eb167527663018b3493a70c741c749cd8f2e162a24dc49b1f1d271e2ba87909333003c0cd86ce8e9306cc4cc40cf819e1d224e1c1b30bc201bc10049bb864639f22a3c5410a8e356a4dcc603194926be32e865f197126a63ce8cb881df03bc34894212ba925be4c68ca281df10544b780ee9347150c9ec496f853e1a3c216875d1afa1ef43e1896e933306bc00d49978912135a4b5c1af02ea080a21bc61f086d03bea1080ee886f006c21b956e81df1054871821f262e03bc5b9896b05fe2cb459a8b3116761e5c6d2895d11fe2646599898d8d0e14e49eb496b9c7e1054871821f01de2cd45948603262e2cc459d8b330a5f1a1c29c8fb689ff14e45b040efa62e08dc650841521c6087c6528c6d12d61a3c4c69329001632b432380b3019e006c0d98ca30a8e1a1c07984e127ae246448d88eb11c214bc077847908b613fc2f0498d846e263471f8caa931b08dc63f93171942105411b90e3043e3294a07895d11fe151c9eb89898d0e328a4c2c63d136d260e1cb89fe86e30dc48a1497b83aa0aec206881d12f6108c220497b83aa1a0c15d9561103a211c9b290f701520834206815582aa50ba409c2bb10260752487c24706c523a600c800d033522669e78df917d90aee59b82bb1306329a15dc90f03aa2cdc9a780b312f6206c21e927d0e52329c1188c63198632ec5d383112ad24c646448cc90cca29944748899057525ee48794ed03a925deab488ac90f3181c3cd87dc8e93037c00d473b8e921cec010478d90f2163a0eac1d5166e25dc4bd8a790f1925ee4bb934d12f5260e1158c0292f725ec53c897692f7075459b8313061234524bbc1d5166e25ec4bb830f1a1125eea10890e92f318fc9eb41d599a225ec53c81d48daf039ca1541d58dae26144bd81d50ce62cdc34688192aae25e435446d7930a260c1098b372842041c36b80eb01763e724c1c97b14f2260a4c2c97b14f2329c4c1822b166d08ee311823a930725ec601881503aa2cdcab482cb12f3188c4bc87b1020e1b5c842497d88b613e24bdc977199d25e63cc87971a8125de4878b37045a4d1c6014975845a300a4b8c40f196125be0de8ce32681243e667890f194d25ae20a8ec2921f08dc59b4901849e0ada3a8c8172af11b5e63b80f3198502ee36b80bd0176302a36bccfb017230ea0eac1d5174d00de3a886d7006d23de0ae801a83ab07541188b36806f00dc48746b7806e1ada457c41f18ed07565d381d51806089459b41d5915e075465340e38e8e038c6b848e3a04246549d5432d92aa1f7c74693fb0c760cb246fcb431539236e3438cc2915f333c59b8233174d1e36184830f19b912be3cc8a8483ab4c148b08677041a1a342808ac7103207541658505095e1e3432c48ada6321fba41bd1a912051d5e0de875690470f1c1c547f98f26123a3d2c25d23463c9239ac80f227d1c8e1aa8ec0889f1a3c2b7867b0fe21fdc3d283db07c2118c391880a889b1c14258848a888b1e4ca3a4037888a1cd43fc8037088a08bc50e8427045226a4331820b089e1134457895d1046290c99e93451429208e01b8445045e288450e47f9806e11141178a1d084e08a44d487df1486204c20693b1227a36ac5078a1704d2396a3dac7170f011ebe33d802b0fe11d9e40793e48e971d546ce4037806e1112334c81722bd18de20a80d90445162699c8dbe81f315bc2338e1509ae06240bc848900360c7c27293e0806f274c01b80f90cd1038606880e1003503e62c480370c6e03e498c85f715f503e631b85eb01f22544234874b036606bc00d856f0cfa083434786590156560a07cc6370c1a254468d86f1030a2b3436780f902251d2e4a881850d1e5254a4b87af0401162601b85890c6f183c4d44589806e19a431b8237006e1624514851312e118de01b8669068628722c4c6930b1218dc33447358d0e28ba334c603146518de9c08a088137155c04d46358306002c65683550366022c10045898e5e2612296c415290d13fe30f87d2806f00dc22244fb920220dc99344cf901e49f4423873500560d9e3ac8db681f33a4c0c286ce806f00dc4e98367148613ec4e98683099e274c50e8237046a25c420c9565135228a410f8a330cd203e227dc037146d0d9e1b38a3688971a1c4f74367888a0d9c4b89347143a22b4519844b145228bc33086870a721a5448a891b1412255406c88c103222852225c513046a26a21b3c68f089604341b38a1d084e205cabc8809145e283c08380f320fe174c83744498f8e35f21b3c367046e28f21e4ca250606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27140bd8adf86aa08824cdc4cf13352b6e3ef8bad170a2ec45da8bb3041613843448ea107d51cee407873a9597091c4064abf863a0d7254cd29925b6129c7be4a91a7260d7c66b4a6f955a1c2a532d2a1255a16f488849bb853e10a44dd470b8e164e2417d4a63875651a252ed2651fca13c493c4a3f841a10544fa424ba4fa1cf471f86830e961064106842b13320b141254a278f7639b249cc18d127208d46504999901e1d2c53187258d721c9249cd347031a2a42494c7bf048e067c52e416b925230640b58c389253059c0b48d3a8e4b1d6422a42a9944e3c82125c4550eb21c94125819f276a40b44cc82a88347068c647473b8e961d74abc890f0c8a1cf472f87788c0b0c046f245f9a61a110c1ef837705f10b163a5880f121e1cf43fb42759986112c668418d846a0632111c7931252240a0c6c233044606340b1934f01660e8c65385f90d0a203c93e872914ca197c5658694831b0e8c0c68223194e17e43428a651531088e1d182230bf24d1c51082290e76301a111d34715a50636a108275165a0e8c0b19491031a03646558ca710c20b7c23b8223191e06ec0d18ca5194e1814348862d09da3ec4278910e844709541d18163194e1a14a4888610c0a197c111891b157d09d6a108163165a0e8c7d6949118fe329c6528451195509562168d05053e103c1a994dd01fa148c04c8939147d088e32f8cab01b20644652856d12aa17e434283a30d22088c16987290fd20f2c61784e11945088e215840f063a083469c80d905be091c0c883ef05420954162901504462de49d78cf304ea1b143d68a6e8447064421583490c5a088c0ef864528da1db440648df8e12237a564c2a515910b3632282cc87ab0fa41ef835886670f541994ad983462caa569c22918051c7e56e876d24f90e8e1d1871f17412a562b795f08e3f08d454a83a31941113e33d95a9089d183e1d683fb1fb50e8e54a90e307461a3c3078a95173a283c2248d7d101e2e6c3de87c3175610741ce83f902c61c7c5ca8a2512be22fcaae4acf889629da554c565028d2a8e0c78aa915452a7e07f8a9e959b1bb437895b28c1f183c1d1868f0ea2438a565c91b11c22ad2564c429283d2b1658a8ab1817e2c92139c27305f5183e11a860e953b112c64a460f87462a5454e8ab10c1e197c5328ac49563246c4aa868f1afa283c3de87c3101e1c7c5588caa958b262434a4abf94ca1a5255cc429041a105414f80d92682285c9da81bd037235ca55ac90319452ac65128c58955f063c554c17d154f03f407f801a8e3f06f438f4aa388520becad1826f01c92a7e13782fa953b2a540b14a9b901e283a54cccab122a31621d4c3a928d12a5e2258c84952b0e8c544c68f0ea10e8e1d1934715122a465d0822917f92a261d18a2115120e8c9a38691284216d44cf840717562e0c5d18b99017e138429c8a8b8f3240c2544c3a314420e8c9a38229180e183c39dd4210e76112c5f84a87964e08cc5cb48b38cbe23fc4599542950b240c6394a83889631ca540c6011f6d29fe29c8cc6906f1cbc05f883694f72e0c5d58b9910e62e924e5c60d0d291cee9a38bfe8e1b02f4a3f42df8e822c1a151ca7b1396411c16f903a84b71c3467941938f56064c12d425981321cec16a82d30546278412c802084ff09fc2ef4a7ba466478c16e90769427183c306860317b5151e50d8b0289ff151c27f472380221c8a033c067290916c601d85b08a13194c28449fd902e27f22f9c80f142511462f984508b0b01a42c246df8dbe383a15ec3f505791426324850885db103c1764a6b883e31c21d1ca6b074608d45d04a71901e1d2c53843a394d60e8c29c8a77846a2e8a538c41314c6040432387f30e7a067c1c08cd494d729941d142e585ce14a41724a65994214e46514a63882604043fa4a618cbe19745f04a5d88261e9c3f9482d87ea2c5a1d1c3a3046a058c8718ba117462e5c4168bab0a622e947d68861172a2e6452dc3a7079120b6a488b97172a0c0c1fa8ba30d0e2e8432f882d17360e749ff88bd11fe1a54267931293df0e741e4c3f9079114c61f5935913190e8e4f78fe10746058c871868f22be30343a7876d173a328c6508cab0d0e183c48a869518b2246406c88eb028e03c429849ef8746058c8719491105b4d3c20c8683041a10ac3478c0d0e4a2db48168659163a15bc41643a3a1c62e7452d8fe11942058c6478cab19460e8c3078687122a1a5462c891b082a03647d688cf12aa086c65289ef02be1e5c2c693f709ea116c3948c9f05a615941a48fde94b7203c5ce90e314b632847f08163191e32ac65183a30c1e1a1c34a8915123631644678955082a03647d6821b194a057c3cb858d27ee13d41e28fe494b71a3c0b1820d0d064d3c93e88470dd6142c9f38a1289ff13fc5af4a558dee0082367c265009a01243674757853e1d5a524ca490001293e02284768f0744d43c182d0949b0a248fa49fd8eaa27f24c0c755004106560ca8980942b285491c45318d0e14c2167c9e1059d29268ef922e93fb109c23141219cca27f409981211df1290e3fb87f30cf6241a3abc26f0eae03141f74757864a09c43ab4a418f36333251ec1a9041128e61a88da7118706d44614a378dc6391a2e8c6450ba128d63478c0c8aeb15d41a54a33808a01042d64a2f80d601bca4b4a2b8aea28aa13fc27f0bc1) (ReplayFast.packedGroup 6 0xf9475742c1aa7e21e212fc74905810026004825f04b2203c576874b0e8a229c64581010eb2113a004c259082e389c12c8009085e32f447389988be7524412c425f84b25244602425984b2104c7138a2104be32a22a3c0250e220bea1b1c56502910d3e6d681fe84bf096412f81c305fe0d3a12fd5d304be151c3f28259101e4f9442387a70f4217cc4c78e1b0376374c3058cca84bf24a412cca2104b22bf40e1825f2aca009a12fcced04be33f212cca2119522bf412c8363071f157c3a1880f0e96389c3d783db0eb2201c381877686c74c640e1834f84be00d219bc70b27250b9e07e95a282f30c8c0bc94cc84b32884645833705ce32a43a5880f180a326c6658259016602fc01a87430abe19fc713890707b600b2173cc8b05ce1cec63c42e785b60cdc57e81c3101e1d2c215915f0e4a0d8c3a1855f0cfe389c3c983dd005a02cc1a783950d9e1d3c1738d69176a30aa173c3af0606107c14e83fb049e0adc44788931136228c41882e905ce0cec078826702be000c1c782010f6e17ac3ec46cf9bba1152016cd710a3a00b44044363806a239c6b48c2b16e62ed219bd34715fa559410983371a6a34f45bf8900866f0d8c57e81c32aca1c7c606831907f638ec9a780b32ac2057c109880f108e49f43c98729066e229444a8aef04be560468e436395fa1b3c38f8e3b269e5584369808b0166559417980ff02920efc2b28363049e35646b48d6108b6456a606cd4904be352a38fcafd0e3e203c2158c0c95fb2884ae98c6515fa0f043f286cf18ee32a257ec4cd15f900ae407874b0e4a00aa63bd10d191530ce18f8a708497203c1254c2fa8d62f8c0a04c19812e18941044c119822078c0e78f0a98233d4c0e691068b8f17ec2e34bb18ab218946084b798bfe2262577cca9268e301253ace312a2229d2538c51d0a3e11b4272801a8113125404446cf88321a0c9df86ce933324a464548e784be26644078a71114f44fc33d832b15da404420b87451936332c5bc8259114e02cc47382d305aa38c437983e508c6333a538d491065638ec60983bf15dd2666195825f0e8a2664407913f15da19ec8088ccb22be51b4667824717661bcc9b64999a9220cac20b8745101e44fc5768a430cf6404489f867b18962bb43a2915f28da313c123802d0be21b94379878105a6159409f8c330c52122ca444363861a0cac886946b1f99097e6328407133229c412f8b7f191602fc2098a9b101e1d741b18025199e4f943818711061a332c3bf82fb0be2159409d86291fa92dfe5bf82ff18092dfe60d897d901e4c6420c8847120e009212fc25f004e1a0c98c8419262a4d3c683815f01661b4c5d8808b01fe22940a488e50aca340c4be8cf4804b1d2c1b195790c8a009212fc32b1c760efc54d880f06c60c341278b1904be4512538c73b13311c7e3418419262a4d3c369808b01fe09bc0a4871f05f526664808406900b36fc3cfc8a1116e20b20d5c74b101e06aa227c80f08261d2c3fb87f30c8a040440287030ef106ae22785f308c60e043cf944680571d2c40787af00561cf40d5819e920331e44cc880f14e224046328cdb06ce203c9f28413105a22dc45c88911062301405f95810e521fcc3c98c9b199639ec66749019916203c4cc8a7116fe319460280bf120222dc71d882c92030a74181890094e31a0c17f841924fa4c54423934f18ca326c645872902be1e4c059839314e10d9e407836694e30c0c657436786ce29c24cccc79125210ac4078c0d18ca322c6028b7f06060a741d380bf27fe22dc480c891120124a63a5880f133251b43e28928981b08349a7931905fe106493e8847058e4ed4605c73d0f652f6e14f8e328ec30edc3b04bc1819602643a4808b040d29d61fe8a74977f0ff4754879b1c712ed66b68bb39d5252f47184b858436057ca7249bb8116006a3b0c31d1af509665bc93531d510026216829f082e002407f852313764ed412c82710ec21a9a5bcc16d1709096e21593af16f2096c406418782ee061c00d4bb19a0e33a45c2c79b1b7d113e30c856f089d2dce67680bf185506ae12381aa880f2ea42a3840716e5286e50d8b9696e72e845b9942114f22c0c5cb8b950d822e8a5b9c029175529ee0a489ef93de052a203c54728422e845d4854700522dcca9285b50ce2101c53d4b73a68e151a40fc675103e1aaa5b6c5370fa527bea8d90de939b15b44e649238ada248a2a3cb9d175227bc2a38ba096c3116c7f7454796c22e8c40a868d14f24a0c7dd8b97020e0aec3e989c908f6151c8374b61974a058433b881514f211845cb81070ac21f4c471845b0a8e419a4f7c9ef174125b604c896d029527be5d489ef29da2eac3358a792a4a2e5c338841f075e2e9456dc797060e2be24f7c9ef1751294e3978a53144927be8038b952abe2eac56d881514f2457c5cb89ef17352b6eaaf8bab0cd629e4a928b970ce22b6c1d783c896bf0c34a8f4a7b94f62e525a5c72f144a02fc529ca5312b52d0e20f84ae962f199499a4b118d1255f24bec66509c214dc4be45f98846205c3ae85f906c52c1e23d90f495ff03c40a44afd901e092cae94afb8cd654c257bc68d102a159c21581bf101609143df87c50eaa1e0451b802095e32c6438c4aef860e4832574c247037d2b9e1ef82a516952b963d0819e94df29bc2454ae3a80246443c0417b8822)) (q (ReplayFast.packedGroup 6 0x37ec6face7119b237d473e823713ed336666c823709fd3a366fd933096bf0fd45af4e7d9ce226246fa4e7193b208dc4dc4df58d2a246c4aa89dd046e32ac62c8df51949399e05880929ccb2fc41168b249beb100c6fa8694928f251ca9b4e5ba81a1b2448a4e59816237f407f831f2a6a006a639cc67263a31825d7c657175d299e5f8834318b1283e1db8c728a8f1d7440785472b3d1c3e4b0868f1afa1ef438781650d1e35f4507875d0ef61c5c5334e4f863a0edc5648dac9c93329498e8bf89c8f1c349d28c5c9c87012ca704e3d816e530c38384dc9c2f02dc70b94c295930c746e78ac9030d38e63478bc905f21c446be4e1180e23842564c21115911b7e30f81d309b116c636f93630b6138d61dd94249b6f0e8c2fb8db68ebf1d7433c868f27861ef43e181650ebe0e043d5846b26d5388658c89569c3b2e845d58a251729386691c8001051e3e0a058c2a501fa139406680b0812715640498149029603fc18f48db8d0a236a70bc7110bc9383e6d482fa94cf10b43fd87bd14cd383633c95b71e6214642b881649c135224a5395ec9737127c9624b0389ba137c05b884f1e3529de323950294cf28c45e44a4d9f1e293492642738eb609ca398c6db0e3656e4398418d941206346fd85f70b6e1a448718163173a34dc4308ba10c5a2e945338b9b12522eac2988a7694cf21845d287bb073a299c5d5880f1ba649fa0c6cdfb046a1a448718d37031a328250dca1b16052b4e5698ba69c0f36ac8e24dfd8292051c045831e9bcf002c0c18cad0192034c1aa87491b6b022c0ff4da7812226ea6d0c015040d1fe62b7861903161fe235bc6b7167528266fd824292f32eac1148c068d6f08b460342438486282454389791b42369c15d822f1806178c17f8cad18c61adc6684da7831a2e9a6d0c243194d25e61218a0919751ade0598a5284ff452c13f4243848628241d18a8706ce4cbc35b83f912f218640c58861281a1a44aea822f17fe1a1c29c8da10c1a1f4c04b8565040205240a580a7038d36861178da117ee0e7434a8925117e0c1c9ff4979846e08bc35b8367265e25e44b7940c92f30e8c2088183043625e46d380d901dd369e2088183043602cc20f800b1b4e0d5404581b303fe0e441e491f7171631826d3cb49166a379c59249798822060c10d800b19722cc41f585e306aa257c62e808b036622fc0ff8391105925be600853117fd1ade1b3932f083e0e8c0058cbf045e08dc6038b3b0822060c10d88610c6a178c0598355199a187c633808b036632dc1fa830303fe150c22d8391086a22dc45e88e111fe25e427c4243941232841d18a8706ce32ac12186b712de18640c58da1191e090c35b8bf90016328c29c8db50c1a327c04b85650402369c0d98269213608547e3809923ee46f26dacca30a7226240c586190ade090c35b8bf9080a197c00595af08961a543c98c5912361a3c050840f12aa270c3f480990e520b4c16a82a1275125be5fc8ca1194a4c744ae88ff12dd1ade31a85110bc632b430f8ca518b202cc64f854308b63882121c0ef22da2cb20a8c6b702a2090a504ca09150d36961178c029ae7157c06e8d410aed28265048ca7045e36d46014a098d220d9c5048d73045e36d469b8c071bf20fe4703856f0316186424787931bfa3692703c3f91b6a08bc60083eb1bfb257c45f86911ae634dc20f8961231e0c1c21a4df98cc2198c6034df38296051c6f2c069013d37763018c6094130d9c3488cab1ae636d469b8bf91bba15bc0c586191412123c3e987930c1a2624651853d2b5d37763488d731a6e25846da8bf906ce32ac652931d12b220c43cb89b9231e1f726e1c14728be052a6e0c6630cba30026dbc939174d36d67e28d729b3b198432e8ccc9af74f643e94d73a1c6166c9984d5b81ba0b4a543ca8718d1355e40b8ecc9a83025c8074c73863a10440c18cad069f212c1a74a87950e378c6a08a8718da08bc5f985110b3631d4638853118e535065438de3150e31b463d822f05fe2fca543cc691a822e5c5438939265608a45f94d41a1c634ec49c8b969a771a4469bcfc52ba5252e4a587da8d8b1b1472147b58aae1ed2699c8ff139534ae2fb8d5693971a1c29e89ca9a2b0e7467a457781ba1d1c2bb88549a0b14e434a4cfb8abe387267ac7bb14cd33ce01f945699bb157c06e87471c922152023c0470082050266bc1490282157c0764a3d8c3228f2657c55f01b6051a156c31907f622dc15688a11ccd31de51882f893c719e44f14c0d87f6535c4ce4bb5872a05e418f4b7f9dca0a247e44b799e1e427a156c7df116a22dc413895505592bf62af8ece8393205c3ae959f085a110c2da83df29ba072417c4aefab06087c069884b07be05e423f48f7812207dc47b4881a2b2458c9264829800222044144a73835a39624cece090571266628e93b308d62672196c32d116d265e4738f84931f1364a639086909b0f74426492f802200340e049019ea2076485948e79532128c2548f5e914f01c49d681c6914b013c239488f97a253aa031c00f001a018a3f2cc65049e322a3ecc00f125d024e049808d00351e9e1278c648e13035453945f38e12008212cc1c316f1002612c8b1b001217ccae847a18116159430f89968eef080c0ff80970c511c7e103834d0401182e4a287dc8013002412c94211951113e16982d50de6) (q (ReplayFast.packedGroup 6 0x30040d5913885d32e1c174841d1d861cec2248e972272112a174c3f5061a0e9c21a84af117a3a5c47f8a9b22721d9a078d3310abe1a4401383f50126169402e80f10a8e0e9c3d48bf3083e0c0c9ff88b5116e226c4aa82e92aa21d3c2e28e968f530e9c2af875d0b8a37e474b870f91821e648cf45c58e86203c3be45478b8a3a8a02ed3310d22009c04985a50a8e0174387940d0e672fe405f866313122e1c29c84e10cf606ac5458caa8cf714e46d291390da21d9c74b891b123a19ec015880f11c220c4761890307321eec3948e9f0fad1c86699895c8a8f151c387805d01261a4401385a5045e50341fa85f517e6107c18183a7095e10d474b88bd035623fc89c87a88a8f1c3c3488027045e0d8c5fd8b870d0e151c74b860d1cb517162f591390c1a1f4c07cc0970ab203e2108c2110b8917d6331865f17f9069e127918080bb017404985a50d22009c3908ea30f71017604985a50d22009c39985f515fa093c02e869323ee453202ec6932052157c08681c305b605246fe8363000605340d787d30b6e439429e901d00ba21a40d347219d461fa4a068eb11b821a4401383f5045e024c39047e99d46024c2d28691004e1ccc57e830d049e4532399c7330e1e17ac0498691004e16943dcd40d291a2fe475892ed10da246c3d4454786a60f7c2a347338e1e52342f580930d22009c2d2822f281a0fec75887218e422fcc18187330f532e1c3b3c6871a091cce2d28925117e54ca390d40d01261694216875d05fa0f7c2a38b870a5e3a5a1b1c09706c51c3e049855f0bea2e1c29e87d3012e05222fac55f0be91b265fc8ea91d6117d62d28691004e3b3cacc45a58b8e31fa107c19d041e16922e3c22f17e9014e23480a12346014a2e2c6790cb213944f145718ae6123a2b5c4e1151514c634a88d723cd088e29c86951236228447082231b7d104e3cd8412873b17dc1ce4413873239ea1cec399144d0e561cc950e848717b44de4233860612ba0bbc319073229d2049c0930cc6197432f817704860e544308fc5174a08cc59a4395812605dc6e08df90d223d0cae9424392722e344308be082ef024c32d93290cbe05dca468c3f281a0eec39983e3268905de049865b2652198c3308e2b180d024e6fd809321c60cac049818d1bf61a440bb893907462e745ca8ba12ba610444308be9159e2eac341817b01fe151a0bbc0931bf634ea049ce7d012621840bb93290c8a283c2cd82ff1bf60cac1ca8ca1197e324c65c839d0f2e56b43db87bb1afa090a1cacdfb01260bfc430859b1cfa283c6568177072a02cc298844b144a1cbc4ae88b30a861f4c2098c951982328c68a8cc28a6337ec04982ff10c2166c73e83951956283c17f8c9d083a21846668cc7131a2494255c8bf16bd104e30f8634872b31646338c6118ba0d9e2988c5e82ef17ac31a9136812739f46fd832b0d22009c0498a090d0a0d9c0bb89291d2e2e1c201844b281a104c3e9853d0d2a246c4aa87e92a6e1ca43c98395264a3ac21cac3b70316368c67d83951b6a2ed2209ce7d1bf605dc4948e970d22009c195809314120d9c5c3844b281a100c1db809708263ac4992895911f627340af81ff072a35020bbcdfb0656024c50483670d22009c76185710fa605dc7158e970f76171c758818b0cf22e1c29e847b1396246448d891f11da255446e90352a6e15ac3c985b308b212aa0bbc5711bf60cac0498a0906ce1a143488027281a1b2472d86951d2e24643b3880f02ee3ac475e8ebf0ada22c42708b868ae337ec7618e7d0656024c50483670d22009c04b85650b8a38ac74b85c71d62062c3128e1508ce27442b8872102c9171e3dd87970742251a2e2cdfb281a0cac0498a0906ce1a4401385c51bf60cac0498a09281a1a143b3880f1d6215b45c3853909c2263475b8eb30f71104e0c58c1886cf16dc89c40938d2237ec0138e7d01260d9c1db896115923694209870f0fa617d42e3470f9d2e25846d283b7063a373c04b892704123ac40c38b870bda02c4225940c86cf024c3488dfb004e39f41b387d30c1a171e3e98b870a7a1a1c2e38da514de11ec95d92cb0abe203c75045c7970e1a1c0058a9b1d81171674b844b170d0d9e0498dfb1cfa025c2b2814901fe3abc581870f2271024e3488dfb004e39f42f5809312c2369434283670b8a3a5c72d855f0c5239640d6817e8b8b25843d4862886cf024c1db831d1b9e17ac21686911bf6009c73e80970eba1cec2b282e702962e1c74b8187089607fc1ca940c812717ac3488dfb004e39f45c386871d86024c3e9853d0d2a246448d88ed12aa1f4c5c386870bd61a440bb8e9708064c9472d8eb10abe396430c817f1b4a06843dd85c682ef1d9c1b38628812737ec761842d170e1a1c73e875d05ce17ac3488027012e189430f8eb11b4a38642b687bb1c56024c74b817708064c943cb8953128e23b41c88d9b0b893b0e647822f17ed386673e80970aca052c6fd842d170e1d741738691004e503407685390896012474b880f1c313b0674b8e5b0abe3962758cc01045e32925c3cbff045e328a581c0971a8238f45818b871e353abe04b85650292052c07f80fd1c7a03b40248ead9e36393e349845695932b2472782089d47543411789b89d43396c74bccab045e301a6d2cda5194d3a4e650823716613a3611b8b249cfb3a3417f88610b36) (ReplayFast.packedGroup 6 0xb498c9561269e4e2c0af80b3101e3294423879324fa1ca4653865f0ada162c47e88e515690fc6407884684eb057c059827487a734c46b18d5f26325584a248d5d02be1e6c27d43a5965a33e465143678d0a329a162cc7f194e1e742f690e084eb32941b48c9e84670fec12793ea8343068474681a10466318c0788c5d005a09d463382c50fa60ccc1b38c60866706144a884ab127a11a40648748858b068415bc09318ae319c1368c5e84eb00b40788c5d263255849a782f318c2057c05983690fa508ce0d080f118ba197c0498c57005a1a141198c670da214e462f42338cbe024c62b93192ac231840af91e7119e246c4c68c5e834306841198093046e2ca41d382b7167645cc397879912b2228c8cc8274856f068411b8093165200b43418419263255849a78b3502be02cc3cd8093046e2ca41fa9199056e088c20f8b2b058a2c9a15bc3f52332093c1d28435116e22444508333056d068611983d307e20682236c26d19810fc6512895911461cbc1d38799061a09d61278c0c83430f4c13a802d03420fc42558ccd01260e3c23644ab830a18642b7821f127a080c10083dd0192022c47b446d874e180c3cd87dd074e0fd44a2894d114222fc225c335079e2d7a1f8c27507a600b40d08093035e06d40d98c9d06aa107418c9583199a1e6c1d383f5071e39045af43d384ea08cc0d08093191a28944af88bf075e2d7c1e4841d150e112463e43d18a86197c22d89a30c7e13da179d561269e1b4c98c82f30f410da632f854308b61804133891b0d2a18fc31e884484cf2384467864084670684078802d0126099c7498233030a18644a8893d009603244ef874911f108ce65f8c83265e08cc8938ab70f6e280213ac093005a1a0c0d080f1041a4c649a780c90d1e1d2c40784e724fa211c9f38c0a84cf03c40498c83005a4c64ab08cb902be0e9c3cd826718e21e7c993426795360682111c58909550686078802d044606141e88275034224f40598cd128c228944ad88e51206330a0d0c68504ea0f4432f80f1012608dc0d08b3b1652336436841a1805a088c0c2893d016609d41e8809307a606842fb83a704ce294c54142678cbe31ec41688bd11fe1d9c66341a181260f4413a802d0446087c1ed83df030a24f41e980d307ba1d74577847f05f215cc0ae8267034217dc1d38369073a2a721b4c65f198e32743b3841d06320da448c43d3991a17dc54b43d181e232ec13a80f101260f44119ca6b265e320c65f823318e10f46049802d01e2088c13a8185265e320c65f85f7073a2adc7498c930f6e087c49e817910960d54137884c84eb00b498c8223812600b4078853d226e26bc1e88c8904ea55849a7815f01661d2c40788db198649f411187290e7a3264487853908d90f4607889af089637d422580f101260f441e98539198214e41f88a050f2e13ae4ac883105d10f4e04980f107a21ec434289af122a1a54666891b0ada1e6c467858708b61f4c2b2830d24690f4634289af191a321c3ef83d10f2e24542b6895312b2257c47d88bf15d60f4c5af444b846e03c44d7802d01260bccab0815f08962ca459a91e7119e246c4c8444baac2057c34285410a8614e43e98c85101e112c66081fb074e15b48f38e871d06499447d84eb0c8515069a780b308321a14407927d108e1ca4483802508d914f664183a719721e6c65d9137135e14f465f919f07a114f63cd956102be13ee27d91e689571074ad2446d8d2a22cc48d889711c25604542444ba69e5584369808b0aca135c03a836287e329fc65f43d1944a27ac4d48c82871f093c646425f8d1e2a4c10686191a3625446ff846d28a6139412f433b861e0eac68c4239a64a3232078c0f104723a3462c42398472262401680f1012631fc5968ca30a820e3c655833b194a026c13687d2867715f419d438f952600b219dce711f6d08e611b80f1005a024c5948a93167619844fb83f51d22466412e824f074a08e4059833b166a026c50180010a1e254436882ba86770fd4a078af312b60f446ea4239ab061acc59a815f0f3a371ca0741438f3a503ca02858e81e300b4ab2851306762f4c4c483e707be0fc4744817502be3a4406d810d0426070c0498c7f18b208e46528cab194621dc3ce940f26b625644ad895d11f6225447f814301e22a9c636829d23ee093c4148605133a1a4c29e878c867700b41f383df07e23a240ba815f1d22559406d85130126157c0788aa721020cec62b8c67071e318219dcd9d0676112c8408093190e2d0c63a444ba102112c1c7c79d071e503a225ca87083e4c84255895e8677024c6468ccd18f6093c1d2882d116e22843cd833a871f0e9c6e341438a6a15646bd40f1a91626ec0a1402d805a112c33180f101261a4401385a5281a02fc5c3873300bb1b24436891b13721d9a016c0f11312112c02e8093266216942af8b87005a0e3c74b85470f3256bc29e87d308c7025c2fa438f805a0e3c998402d8896024c2d28691004e3ac40b6802d1d2e503c3ce9586805b112c75893310abe024c2d287430e96203c713867f07b6241c01680b317661e046d286e508c517d6233862509ae137c07c8cee8b8b081c0ff86250339112e0788bf885d30eac3ee40f1845e03c20bcc1ad02f103c60788bfd0bea024c5fa8bf105d22fcc20f8303074e12bc4168e97117a23fc5c3898d0ece)))) (q (q (ReplayFast.packedGroup 6 0x14e45ff42b797e60c1c22b82b71cc646f416182c90b8e09a458e8ec2856f107c1838a15095e203c603415986c603fc2918565012e052c06a8aa7053e037420482b7261a109427b875b0ed21d9416883ef10fa01440ac86df040113de212829f12fe2f2405b871509ed0f2e6038bf5074e1c3a136c7d304da00b4a10869103a200d2136c02d28422fe4016942107960a7c12a8bff17ea09b460383cd901e07721e5c65f17fe2fcc18383af09c2272c48c8925117e15649ff8239079a0f2c1fc8b110a8e3a5c600802b1d8515662728bf485db0edc17644e587e60c1ca9941d18e8e35cc06e855f03a24ecc0a3814b09ca51da0e8c74710aa0bcc06e81d08a8f17dc3dd894b07a113ee27d8cc08a872c2498d42118422278a2a0c26d170d03e630b80f88287199c0a1433b849e0cea298c67914e113fe33c8c3288c710a4ab844218cce2732209c6672a1d0f66549899a87a3197c3b3438f8abe15da1b4c73f0f690d9e2f588e6804b203c01242f399ba2bf2163ca1317bd0b162f18a0e857f298420342b78812200213ac6c30e49090e5438d0e831b0cac0c6423986562822116c1c31271077620b8e6881533a543f7405387e6371a016c053015200b41a18e65005a08b4054834303ba09d43e98053056d08b60298093005a02a41a18e65045a316c62b8c5f04da569c6334233885e299a116c55908c60d8a0eec1c906cd014e029822d049e00b4054834300a6077404986250f4a205c8d2823301d64f2c7e142338aae28ea116c02d01520d0c27f4053812602a40ee8625012e00b41b1856502960e3c02983b9057e3ab20eec02d01520d0c13a8df90126109c40b8ecd03920bcc11681dd0fa508b663e8a8704d20c0470341dd8f3223041368959058a32520aacbf503ba2fca029c25d28d6459c02940f18c320822054c0a918c200b49a380a90126315c3cd8ddd17e209d42758c728153024c11687b1005a03c40548c871b3a3334514879912b2228c0aa8233192d0556643840b02a908b601680f10816083404986832ac24d3c40e8e2f0fee05d4423913d058e40cca1740f1815208e459a822d180102a6016809306d202a43d880f107b2090c3ce802d0c3e0f42121c61f26221e6c12143d98c3e32343d8879707a3180c121c817260503c6016934701e1055612783ab07723b148b440f1815208e40ea85ed0d0a055435b84ff0f3a503c7db895912b604ac451889501e1055604983d10d6e090c0b68b14815308e4016840d103a0f641069561269e43dc423913d015205521ecc23906d213fc01695a701d6207429893a51bb2376c30190090c3e0fec40e840d045a25d4717913d17e62fdc14e83190826108441883d88a6308e41b484ff005a569c075881d162a43ac4ec90091766187c59b44ff81260f421b4c02d268e0da227dc9851f6d12ae32e86850a611006418887886d31f4c2008369045a024c244cc0717ea09b45ff440186d208e40498b2f16522cec1368b3286d308e41b48b2f045a2fea1b4c02d04722074ad380eb08020da411693a516c22ff21b4c02d2b4e024c1b48b288803569c40e8acd08dd0da658a90eb166205b41b443d787ae46d41598fbc87af4674afa923c87a32ca41168bf4874b459c5f18208847300b411c85eb01260e9404b856506c6052c1c783b9057e51ac72743a5847218343e943959b4208221c7c0971b422b821b3c0970aca27bc1b14239805a08e4347842706ce205c221880907221edc73682390d1e00b4213881710121edc221839106ce198404989470f2e321a1b3c275012600b411c8a89102e0bce1c78c7b06022202160c0970c3e15941b1814b014e034c3a482010da61e8424484770e2e137215fc0731c7908e60169347005a024c13a823905820afc6648ccd073a355c64b42bfa826355c15f42c1812600b413a823905823134624839d1aae3072160c093005a09d411c879b058231441798d57183d0bceaa88959058b228c11942c1812600b413a8239005a301c1ce8d5717ed08e65fa84011912321c646823912b220c41608d5718f90b063cb892b1cf50afe0b682bf19a20e5464c42bf82da05dc1218c9c84eb288401641a182da090a016c1a1005a3162078c3ab049e0c3c3f6402d834209d40168cab01e20e94650402d834200b498c8ca50c0603c40d08275005a4c64ab08ca1012613fc4c48ca502be197c34a891b18fe1e6c450932684eb0684078802d012609d43f082f30e5e0afc16080970c3e0ccc3d889e7058a1a4c2b292eb25e61dbc50c814a858b0ccc4f387b10c3e025c97e93030aca12ac3b7817506c6052c26e807506a90b063e982c505823552162ca2512b623944ae88ff0e5e0f442a188b30166560c65242bf85e609d40d0802d01261504162938b057d0b1604b84fa857f024c0d082750fc20bcc512895312b223ec1b3891512b622544f383670e5e100c33087df18fe329c65282c50ada13c457583d7049e0afa2a0c3670fa634ac62a453d82be4c9a255c61f012e0f4e1048201036a0efa179c0f10342328213ac1a104ea32aa160c185127a034c4ef427585820f4c0d080f1005a4c64ab0934f05e609d2160c3d3034203c401680931a62358c98c956105e635740af87d30f360eac160932687a70684078802d01260f4c2558caa89f7061449e86251832080442583be89ef263c3bd44ab8342) (q (ReplayFast.packedGroup 6 0x2ca2116c26d1669068658a83a317e5058e59d839918f500b610f90e2805700ac15f8691005a0094ae9402d80560afc998402b8056068415f90e31c7e00b2077c157033500ae077955112b2228c0158799046a08b40e182bf0d22438cae98e89262e057c3078c5881df00ac15f822e80a7157c27f402b857e014c0778163262e00ac8714163857e058a077c2bf004a014c07783cb05760f4498b82c9057e33621e8c2bf004a4cc21e6c29f085a1d7467143cb97560f2c012823716750f2e15f8caa80a70afc348802d17560f2c01583cd172a574c74487992aa20e9c0af830d00a50f3615f802d175655444ac88a30f322eb41e5802b0d22574c29e8e88879700b415f90e2874703cc5ff42c98cc20b221ced33d1cde254a15fd347057d0e660798cc6857f205c21382bf004a008c5698393888611048af902686c30f0c22142bfa7de508401642b78e0e0e2a0eed49d07ca0772136ca1d18e90986a359167043908f6483948084530f9cae941c787ba54820c4c25d0fb230ba0aac16d08b621bc976410188561d2c40586cf08aa191439e87f080bb0e4cab0815f1009008e0808023005608d4114805d26563f1463f405d804a1a44ae98dfb17e9008e01580231d12057c98b9347020208d462c818900b9008e0158691004a040402e95d30b6a0f7c39b94210046205c11487e1065609b41ce836920fa243c179815480bb040402e81c7268e08be11a8caa838f0174012897880bb00ac01295a700b90686ab2802a8203009408081a11bf62e620d0c02b004a1a4469b8b9882b3036c2af8caf00d2052a080c02500560404ad388171756110c1c885f70f32467caa8410180560404744815f004a05645d59317172a06263cc95872aa10566015802500bb55940b1402b804a0e8c116802b057e05645d28be9038e0094116805d07462e9c5d2856d17d22e8415f818882b300941168b83074600ac5d28ba7174205640d094211c5e024c5ca8bab10e62e620d0cb83174a01740d08a2117550566012822d00560afc1d186912ba62e945f48159038f009411681c71732095404941c7804a08b41d18ba70ada2e840c4cba30a5e0f445d5891b2ac2233c56a4159804a08b45d083a3174a2fa45cb805d031a2e8c0128b9d0a5e0f445d589252922092c45f8b9528a220b2015c22d004a05640158e2f17422eaca109347172a38740c48b828057009411686912ba62e847d68861005638744ae88ff1b6e0f445d14159845a00940ac9347144250845c18ba1172a38745d58189906e2e8a0acc101004a08b402e818d1f5a00ac5ce8ba1172a2e5c52d8baa805708b4012802b101e36dc1e09451087e49fa080c02502c501760c68b9880a3080c103808b03510096016802500ba0144130815880a300b402e8051038e095463f4051805a014419581c7020232ac99e895d11fe328c0c48ca5131a33746504189804a189401681c7194601440808cab267a257447f883512b623944ac88a30f320ff404b86630312323c1cc839d27d65394653824d02be0854347856f01f208044e18ca1035e026429c84e11ce613f20c4c179004a189402e809700a2198c1098e671942328c1e89139036a08040af8189042e2a9c75341c7845e0142080c02d0202009202ec02d2842009402e80510426169411e8e9700a210143ef8239045e26241098b87012e198c105802d0aca0d8c0a581d1019632840e3883309c214e422b892316121894758423d805a04062b2810080bb00b4a10823d005a00942b2832b012e01441098cdd06c6052c05980d50196071c08580190b8a0efc0288663042608bc6d2940d170e378402e423d805a00942b2832b012e014466e814b01662ecc34285b70cc6084c758940d0cf62e1a012c7d3005a08f40288213284209542d2802d28420144109854100a200b411e8255004a50841098e96804b105c3a2880f1486009211ec02d284200b40e88051045e0adc647860d0cc6084c11e836104721a143dd8695123a20c48c787da86c30144109822f056e323c01685a507320c641e68213082e1d143a5880f0e6a2bb452187af0c8a3ac422780b3177d0ade0288213005a0adc66e85a5047a0f2a15bc3610cc6084c4948b870e420ada1e5c22f0c1a084c1e583cd8a8232aa1e5c22f0426203c015915f1d62329c0b684aa85931a1436842b7842600b41178e97191e4cf4724917d0b4a062c3c9897080a30adc0168051134203640a585652a5a0adc0168051134203640a58535082a086c0af83e7270252442f182c92842262463f8a8108d90ade0168051134203640a5853510ca196c20a83e72702086c2b2815f2922178c3e982c90c1a0adc34384fb19090b266468cbf198e4c4466683d10f36246c4678b74856f183434a891b12aa0facaa88c868203105c3a2874b101e1cd43f9877d0f02191437287590202008444387870d5d09b62448bfa80a300b41368565012e052c06e869100a2508401a4051805a09b42b280970296035406594210cbe0d8c028829f04aa1d7407f8aa70d4e0f3460382b71312309460a85390da230a430f84490e92385a15bc65f005a0f3460383cb12de17ac0bc8e3c80a300b41368565012e052c06594210cbe0d8c419810b038e0adc4c48c250a72285422b880f180e014460a8239161213b43128c2680a30cac36880510f4230a215bc65f056e) (ReplayFast.packedGroup 6 0x458c1df8209030a13b2055ca350f8e1d64225409b830a346cac1861912a202ac721402b8056004c4bd809b1a36560c4a8825f1c8502ae74882010d6603443a4409b80460ca426780f1002625ec73a87b1079a0efa015c0f10652004c4bd820d0d1e03840158d1b2b06254404d84690b4602ac07440e18c3e07c40fb83bf08921f1c51c86f9109a4c52015c4cf002625ec0788391086e11b40d981af03de00ac07086b280570ca426782c3004600ac6694489804633b47098d6e88db008c009897b0c3e08040af82bf19a6332c2098c9a886f008c2678e750f620ca424443d18cfa06142b795830c3228cc4ef896b040606cc07040f1899e004c4bd868f01e20e941e8867d0ade186423643a58652004c4bd820d0c3e02544b58437074a13b468d958312a202ac2d144ed80460f3c3d88e75084245a2078c01312f60f440c280f087a3008c009897b099e0ca43d88e7507a238ec94043d1804639d43d8844907a1133e9a7801312f6203c11a44ab8a1e4082244c01312f60f3622483cd24910d9e4cb836715321294950446d9466097c4ef444f8d1e08343d88a8d030a25442d1880d07b6142211ac68f099e08d2225c1e90bc910fe0118ced049e34d21e6c3cd00462e3a210c0230fc910760118ced061e2d921e8c3cf1692482a1e7c023075e0eac69a43cd80462d945a3830316a10e660118b59074e2d920a1c45b02850ca6a10822284db008c5ac826d1701088e1118239802625ec30e8f2c8447088c20a801312f608344fa868f08921d746be83291689088e71f93170472088c0ee42398046105410f8e3f16b22d445b28b7b1702107c11c422380463384111436b80463b22111cc8b18f2334c4da8cbc804b0fcc1114013804a0cd400984111c690cd61b58335004a55a404988610ec2008c65483a319950dae0128013079a32b219ac2ff00490c5e313902a804b004c53c82bf268e0092156ca6d141637aa015c02318ca32f467c8cc4804b008c0ee83990026009471d802b14b22e4416183ef06220b443cc83ff086a0ab457c42d18046326a015c3990f32008c1cc81dd004a38ec01582d100460ffc5c883ef0622105c57c84351a960ab631d82ac85a3008c0128e3b03ba0e64009841507fe28fc18b83cd27424d041268729066a4d2c9fd402b80460ffc0098b7705a22d743cc866b0cfa0c6420e87bb0fce254c9c08ae7085a1d741b5402587321e64009802503ba0e6416183a714b20fbc011831107fe1e9c0158cb50136332c579940f079e50e2174c5fb05d100961e881dd073200941f783a7082e10660118cbc882f0c4439780bd057a28921f7c02318c90f4601181dd07320ffc5bb87990cd61f9c4ac895f114622fc0128b4706770e9c127844a864704c4000402b8bf60cec174888d12990096009875d041a105414f8a3f004a0f3419194dd0056003ca5193a0846b1a0c106884724fa241c28582348733008c669897d00250b0e0118b388027004c16183992ad231a21ccd347058655a400988ad07a232341cc956918fd0e661cc8c6f190624ec62b43998cee55a420a9381262a057c64385f107320faa1e8c2c32ad222b40098b5307a231bc5aa43d1858655a40098b5b07f20f4459e866b14a6289405989592756560c47d815f16fa4cd45ab43d1858655a40098b5b0cee105498b9381262a2d545be8b5702be19ac3f383cb8be20e66a02842085a3008c5b2839916f50b0e00982c300460b42164c02305910b4615f8411043e332a161c01305860afc16883a31bc60772161c2c300261d8415f42c380260b4416183a303ba109c9a282be8747008c64d8cdb19e90e660118d1516b90b460118013057e0b2617f8cd28587105410682bf030632b479983b705860d1a15fc023191509b6a078b7a846b4f9c0cf4013846a004c3f0832b04da0afc40a8f2d0c46041c3d88799074e4a1c84281fd022e3e6215fc26d0cee004c1ff87df0b6e205463784611e5a2cc42b08623166619ac27089c9165e2cd4344847b1d4a248a136c023046a004c1ff8ce118f22ce418583a7095e4ffc57986390cd622d46658cbd11d6026c65a8cc501e6348211cc3a7060e2bca11ad347046a004c5968c6d0f3208e45a48c59053a377c6378ca08473004c11c823583ba008c195801328420d0c3f08e7518f22ce46658c65060a0a746ef8cbd0d0208d460b4237804608da11cc677082a4e0498a8ca5046b057c02ec56d0be226da009c01318f60174009822f804631e2009c013045e19dc19585b718de205423082cb197e15843118cc7139232dc66688e30f6211ec3cd845b252108be009805d865602a2009c02319a608bc00980231c7e2a4c4078c65197a211c93e80bd0f261ca4ac0889311f6008c98c9561046a332a009c22f1c7e1d2c4078023108e49f43758793168e1064341832b041a4c649a7805d0f6635e45ae842b002508de1278ce8845f0cac9a3822f195508d60af8b16845f02a40eec023195106360118d648127008c669402d903a38940ee4025853e10a49da934904e21d5c0de82d080471a4415f80250126008c12a83cd2baa32b48714023804a063415f86910472008caea82ff01264c5c207802d1b0a1a142fb8e9319b21a5448d895513ba08dc65584ed194900ae20a80cf268100961178025005609b411a8b9884db00ac15f8c7e845f00ac15f8c7f046e))) (q (ReplayFast.packedGroup 6 0x42dc0ec8f5686f74d7c1bf847486a30d441bd85e8917b107c45148b3a3ae47b42df90f09163427410a8fc8915f10ac56548ad8b7216ec89148a38cce3cda44ed593113a129424b8f6e913b3d7c24f928c90af215c9b98992913719245b44897803a279a44ac649296d224e37c955886f70dec5cf488d8cea2b02443c88722763cfa443d5d7094e128490748819e82488c250923a86c3577c1b04879a80227fa256c1690959161e2ac80090b0d21de2b38b3e90e713d4804486f8f2e199cad6486982720e52341c62710bd137e22990891d3508d611a84cd078508e626f8238846b20743418013269e08d44bd4683903a1a0c0049371182e52cc21181fb07851f8e8cf87e2908b048c7fe48379dce04ac7bf48358be2198a3b0c90103c6076c780431ba62e0c6a1a7c31d195a060c2f18411069d139655c87608057201427287f7072257541c5802a901b00acaea47f78f4e1fda272d43709c90e2e18e80130306104443082ff12f60d1c67881b500aa0e2c0ff861f2b9920160e1875690031b9c37687808fef0e8434347f3a64652023f8cfeb217a299410a863a8fdf22743bd40518c3201423f4c3dd1b751f960f888f68fb7008c3ebc3f92a111ee606e87472b091ed6265804508e91e8625287a08f5f2b0c2454023804633823d4c0231cb9002601180088f4f008c66d44078046101a3d2c02316e51e8601188c68f3f008c70d478d804639d23b3c0231c751d6e0118dc88eaf008c6e5474580462e4239dc02312211cde0118d4e8e6b008c550473380462ea2392c023176d1c860118cde8dbf008c5de46d1804634a22a5c0230a951b3e0118c528d93008c5b246c780463602361c02316ed184e01186128aa7008c2a945518046154235bc0231b211abe0118d108d2b008c6104693804634ba348c0231a951a1e0118d488d0b008c6a8467f8046360a33dc0231995198e0118bea8cc3008c6a6465f804635a232ec0231a49190e0118d948c83008c684463f8046362a31ec023199d18ee0118c4e8c73008c6b6461780462f5a307c0231add18360118d608c0b008c6ac460380463392300c0231a7917de0118bca8beb008c6a145ed804635122e3c0231a6917160118d468b4b008c5f6458f80462f3a2c5c023172516260118bee8b0f008c5a34577804633a22acc0231a19153e0118d028a93008c67e4547804633b22a0c0231a0d14f60118c2a8a73008c61e45378046306a297c0231895142e0118b228a13008c2a744fb8046152227bc0231b1d13b60118c4489cb008c58944cf8046347225cc023182511b60118d2688d3008c691444f8046345a225c02317cd10de0118cc48803008c69f43d3827e080216cc2d90d610f363d889c6874b1a343568fff0d550dae6558227180d0456073811486cf20548af433b8cee4ca407442179b12085a174c7c31b3d0b5e30d868b1225088e994822284bf0f6c78c423b80463aaa0aac9db05620acc7da4143804632a400ec0230286333c0a1801d0d1a3f9c6018c8914f222bc668866f061a12ba0a1c01d0286008c00482bf0732334c1fa8799267a25644af88a3117e0cea0a1c01d0286097c346856714f22054a57952518de3f9c11d83170bd6196c16b87d3197e33342b6815485af0e9c4608ab712be1edc3dd88bf037e20b4635425f84be1a347f38c0684bf050c1d38a79102a52bca9285eb0cb6230455b895f0f6e1eec45f81bf105a303a0bbc07517b9050e34681431fce32320a1cbf514f231bc6348b4b190500761b3825f02ee008c0a18d971a16159c346881504760c5c66e8d8d0f62364c5718d7f1b0e1e6c00e41438046333c3cc82d70ace1a34a578c6f047617ac313814319650b5ea57881518de159c311862718761ec46188c430a6e4bca0bbc02304be0b5c66982d706ce097c17485670d1a08ec6338ccd176605dc0598af719390ba62b3868d295e549411d8627231a311c3d88c4d186a27243cd847b0a6e4b0216bc36704be0dac1d28023267a257c45f895911f638c44188c6519960f34011879905ae15941748cb4879b008c3cc83a719361eec3ea42d7885605e41e6875d053e5374173801b01220b5a1e6c02309ca31e21d2c36b267a256447d8e310f32159ca5887b118c235cc65c94af102a33043138b6d25e50dae1b58399804630121b5d4b10f62159c3cc83a706d617c48cf83ea86d7310440a8c6f062e4bcc5b68c3886cf008c645825f102a159c18b86ad0c461ec46378c81190e0344641845b15c64ada0a1ccbb19a233240b6814285af02640a5426d80465414004425f8046557c004423986ce1f4a078c02319ca3434a078d0681d308e401540e1946a12e446140d181a2321c3cb8c8c81a31e64520402b8652004c4bd802b01a2133c07080e91a36254454684cb05ae1b1c1e840e9804644cc3d88e7501d10386011802b01a2133c009897b0eea1da451a8e3b01c20efc1e887b11cea03c416140e1802625ec06884cf0d1e03841d240d1802625ec26780d104be026c01187b11cea3e643e9836b16b20e641368b7b080225621b5c12f06d5097e06884cf0056004c4bd87750ed2097c68d8619089d097e0118a351c761ec473a82c3077e03c693b813524150346009897b0c3e03440c283d281a3008c2678e750f620344015832922c603a621091b281a3004c4bd861f099e00ac1948769146a) (q (ReplayFast.packedGroup 6 0x6643c6826f219d10a61d983af07422f32043c0870fa50fce26c889d0fa50fa670487d2876b1f8401282ff076a2e2217fc2ff1c4a57521a7c45b0fa50b260748b88852b4d940744217912221b410b424d852a09341f7429583ba0b240048093004608bc181829510c219ec3338b8b07221e9c1a78756852b07741648009012608bcae98399052a2d2c20c42958012024c337822f0606008c1d788a315f21fe433d424d8592002404981dd004608bc18595d3073219bc20783f9004608bc18383af27fe228c57c9509117619ec3c987291116062ca3a938505a20934134829486170774004809310c2178c432867b0eae196c56d42c983ba008c11782c32baa2e24164830b10c2228c33d40c38aae030a05ec0b326ae02f203dc07b28ce122c3828d6687a718443e943cf8b2228321c3c7390eaa1df21c1cc6f080d0c46984930b0f964bea092c64702490bf6909904907ae1d4c91e42eb9c8e2b1459842b99dae07347d542a588a6073c26f42718c9e1aa2137c26f0b1617dc0b6866284df1ea44768536844f223c568421d844e2c520dcc4732b9611c20d2c5a70bbd064e0a495d4831b233c26e87d281ff1f7c270951510f5031600485650bf210a42af8535018a09c413780ff054a1dcc3b6877505ce064c0c6820d03720bf461783e907be087c3d88723003611c40ba85790dee06920dcc5350abe17e407f8193031a10a4152876d05ce1dd43b98009018a09bc138856502760bac0dc958327861ec432686450c9e25cc10e82610e4e465452a419388520a943b682e70ee603fc062826f04e215940c3831d076e139418882b905d606e41048a73278618a4553864f032650b44f242b98eda0c44173855f05fa0f7ca378140854b03fc062826f08521d7417382b9030e0c741db82a5062304f49c68dac854b1d7415c84e5076e10a417380c504de061c07f82710aca29bc152831d08520b9c2b282fd07be37c438c85650282335c02582ed89361f4a15cc5350abe17e407f818d018a09bc2b2842905ce0a9417e83df043e1c8c314801b02ea06b41e9821a854b201c0dcc37707061b2207fc0090aca17e42af8bdb05da00741f9860f0c0a18e42e38c3709d5031621480c5053e4d2417b876d0ed604f452640c58bf210a42af8535018a1db407f93c305f60be4231864502760f7c1db8221031903162148e570bf2157c29a800907be03141db818d1d8a087c3c687b1135a04fc0fb821a831b002400e860f031a18342a385c7062215aa062c2a507be0fa42fc80091b9e291c1c38da700361c8c06283cf003a3cbc21f91630a3503161f48dcf054e0a941ef8429030e37dc6f880c519e21e8c0dc869281ff17e421485650abe00243b9876d0eea1f143df82e705f60be415c813d027603fc1ef870d030e0edc062470d80121c3400e831116fe3f5a386d58304363b143d890ee8d9304f40ff8207035218a2349c7110e064d243a68778897319bc25c86670cd6197428984ce8c2f50841f744eb8bf613aa065c14b0292032c4194553a94a097a12bc74104ae1eac9c244038e064eba1fec401049e153a1e6c821062d0e5e30e8200863712542a943118f4a183211ac1b50f820c94a4a83cc805b0fe42018546804b0e5c2858093005a101c71584072b4e185c086802506220c6c3924025880e569c30b85f70b1e1d0c11a858b1cd61e4c6f68024846b101cad3822b0c2d00b6049850b0d9208d4016869287e70fcc2e383f70a6d0fce1f983fd0a791a4e28580930d9208d4386810d06522aea11ac70d12020fbc386823507f60434075881d081a3a6418784211f6508d640e82350885182e3058546846f08dc349470d9bc60bfc55d46c98126142c08695a7105a142c04995a71575182e1158bf08a9308bc079843687f704341fd43d18c1a08ac29c409b87a2026a285c54501250e5e049800905860e5c9e8441d862610721fdc70d0a1615221cbc817072e024a05ec0bd08310e5e00482c30c162c6c206930d2b4e08941f78399057e0b4420c822f053a0c1405e83fb24fa211cab08319072e1ca43c9815f2a89182e2a282250732374c221454580120b0a15cc42d037231da128c40304a21cb415c40cf9386033a29dc8f70c2d13e6270853b09f10cd619a8abb0d910cd632d86450c8e183c364867d0d02197c30688d701d21b0c19a8183016618e4005802b0f2e236c06789c30bd6187c302854508b637bc30548db8d921a04244438b876e0e2a46bc61727a21b22385c70b03d11f9604587e4919f233c46b88da922b4e449c94913884a17e41b048ab839a3c02300c603144a18023f3c3ab076617da275c79909d61f9a1b8ca4d22c60dbe1b888ab05020dba488c6c52901241e146925c920710a4a6040c5863a10a41a383591be233c406287a30349240608680e915751b0e0868cad01d1142e48086c3017e142a480c0bd017214e247fc7052b211afe4b286bf009e4c7a47ecff3258e13d494548f9961e1aa247bc5c70c1e197c4c1868691db05a42fa437186e24712416c2ff01d10cb620f829d065a20b2473cfd1042a428a2b1c0970ac6052a46dc8db1f0923764c58f1c91b7233c46b849d1edd235e2548b9a919f3df496d84a12579231e65282271801230e5fe8227194112f625e94668b4f191c2d348238856091c4e988229183103c55f435d86ba0c741e248bf8752) (ReplayFast.packedGroup 6 0x19c411181fd03ee011413582998c9a55da138c1fd2866014a135c67110a509460fe94af00a508ce3248270844707f453e8052834f328c1158bfe82a308ac6524111a42a488c03e923a8187014c19d81f70cee4c541ee93ab03fa04fc06485a70fc902ae1f283db0aa5014e02983b7077202ac04b880c8157014c1dc80a1076e2032050c05303e207f405580a100a60edc004808b03fa030c3d8878d25ee2f1c876865702a24b2495293bb092e031496f40c380a60edc04583b903ee05e40a180c186aa24f2050c05307720edc0fb80c10bde05e431c8da7003a032449e405383fa030c16180970012014ca1083bb17c6031c05087b10f1a030497b89a502a103062fe85ef0d6d028606380c30586014c1dd9421012e07c40fe81f7022202840d382230182210ca7f848f0e0219342d44223812e519a0d3c1f703fa02840458091012e09dc7008da9084a1ae417384730ae2369a060cbe3025a2f8c0d38223093a2924060842121ce3efc8d3914f0b760acc3204223a446476414091808223031c06182c300a60eeca108be30012022c04b81fd0d8a24446d48491025a04440d3c13f02722924001849d24460a048ec411180a650841dd8be301860b0c00486c51b52025c48881fd025a031c9cc808b09220d0c04881f103ee0444378859508e61e2c3f280b109121cdc31d846d04d222c2088c4890fe219042f6807d034d031e06182c300a60eeca108be30012022c04b81f103fa07dc70b81110446031c36282332726375a119c6c528a6273c2f242238f621e34924817f94d246aa088cbe300122444111878d0cae05fc0884223814215bc247884282ff2f8c00487b10f1a0544251807d02fe1dd49cb92d882ff054c9604151a34247ac1409240822345e490c828123a1031e2b785af0c8a26c2029c3bf01860b0c02989a10012022c048809703e207f40fb840f0222031c167817f26f2002c9f8878928ce1fcc99187ad0f921bac6ad82d3091200d409f863f16da2922063c1fd03e2030c16180970116014c088840f03ba1d14291833d018e05fc0058f9328ce27d40128151045e0c1c13491bf237601f48dc41518d5e198418388a28223095413b40c781860b0c02981d101860b0c048808b00a6103c06389e101320b540ee89a10e52009461b83910fb603c6183822e818f278404c82d5154e2b742bc405381860b0c029800903e20e441df81dd0e8a0fbc04983f5061a228c21a867b116e05fc4aa8da7144a02c420c405383ba07c406182c301160efc1c8807f0e8a182402980f1018d014e00487210da2228c25c865d0fae05fc394872f00a6133a078c60904d21d1401283f9086a22ec4458298818f0cac00487350d0a15dc35787df07f2228c14e84350792198445a88b711761a44288817f112225544458695063e09448be88f105360a641058795056a1cac135882702a23eba061c0c7018603c411d859b1575031e061810d0a96031c078c0c3077d031e155810d05fe0cd4111861681870b441c894210776030c18783090c0600943908799018e256441887d50f762a2432040c78fc25084301933d046603c2061c3bb28422f8c08686c30e1a044401f9457018e030c0754111a8422f8c0868fb3025604441fd8829203e155c99f470d877607dc1a195610f621e348aa46c387765084210454b83ee07f42a580cf885e0b0c361870d00264ca42cd82bb0c8e191411d800b019d152e21795d4892b12542a54613892a184a2a8c4950aa1117e24a845e8c0f12549fa4483892a120a240c495090111f624a847c89f7125427d44a7894e1f4a042c0850fa514fe29f87d28bfb181c3e944a5894a1f4a254c4a90fa517ee2fe87d28bdf17ec3e945378bde1f4a250c4a10fa5127e24f87d2893b12743e94497892e1f4a108c6190421122629b848885ef4e4417b47a18c3a224a3a9c8770a8d08a61148b888a67131c299429593e20a521c5c2c507151076086841c8c2f185c55d472da04221e2393c0330f411c8eab688dc8753070c1d4470d885e03a2111c86504450406407810087b325dc1ec46e1827233ca364c10d06751a4e08680e88ccb3f9c00442ff80120bfa32bc6e70f690cce446851a85d31a3c17442c186660b0206ac0d517810ffe1ff87ea8c9f20544c946118cee4eac02089408c170aec01481d48a7b1f4c44391911101128e25187d286eb171c343865f06ea14f2297c6670cde14ba304c30d060e1c820cbc7d90aea065a302d4930ade287a2dfc6090fa516f640982bb2a9a0752108c56f00f2524c0d782108a6f22b488f85bf25f114ce20386232321122688b92c50b7a4b4220bc65714a10f4634588f88107020c3e942678cca099a1dac5330fa508ee6f1810d0476060c4e283b5066a024c20c83ef0056105a11dcde30c1604341da8de304760f442448cf9045613b21bdd44106f50876a1a821d1659013655382fa808f013429b80468bc753b400445df8022006404f457981322a9c0a342cf81320b3a2bac01f0032042a2b5c1ff080e1b84229453781aa4e843ec451b80120ed2275d1351f26140c6ff44e5885e009a17bc8cb03a60bda26fcb070fa511ee23d87d289bb1ed423b80db0295136685a81d91ea9126e410891286730f0c0cc87b10f1a1f9c13790b4855f0ce41578fb905623fda157c2af0566460a231c57502c9116e16386330f62))))) (q (q (q (ReplayFast.packedGroup 6 0xae04b81f100260b0c8a2812b00563ecca1086e080ff0c548a685ef0b6e08140d2814d21b616ec8a484bf096e3c4403f8117228a1f448aa94d11616062c546414d862a45340a68f1103e207b426584d1228a169c35687d117b2455440d8b0a840b0c548a685ff080e0c5453e4171a29e0c548a685ff0bde17c42db81710cc6101c2338679034a1c0c14590db040a45143ab881722b10a2e8a78171062a45342ff840709d217bc2f8866308ce451c788803308be233442085bb00ae452404484b7064508169db83791cf216aa0d2c315229a16dc8ab88f50b72436c76d914882e3453c78883150b6e00bc8a4870502e223d476590da82e30c548a78f110b6e053408b82068237453c2039153062a132c26880010a4a112c72988950ede220a08bc02f2292045c2269146822f053486d8057005e452438281c3062a45342538033096e05c400091550262045c462407f829a436c02b802f229212c48a38033096e0004382807f03860c548a6908d040a16040b89155118a2324466936110820cfc04487990236456480f876f02ee45448a984ef0e6105c63c393990dca00841db874b151905360178493229100be18a914d005e128208bc8cd10820222017c07f03860c548a6805b0802451c0d283730b6e16ec86d8931225a374414584c30e064514000811706f24edc8469155005e1a0c0988583058600940448363029620ec053807100964e7c00d814d02e10dce8a781a50802451c02d81c3098600041b98931225a0a2c37f91450906045c46c908d108200bc27ec13101110dce03f8315040e080408bc401228e0c548a6804f03de436c2dd8117229e1b9c26183728973120c37d8bc4822f45640d2805b022e04343fd856522a6000437d852509061256a058550822f070c02d8401228e069425c9155062a453416184950b06423402781310246045c0008fb3203e143c74594312842060c0744495862a12548a644b9862a4534378832f0afa1256309890927e6120c37d914f0ed2454a197c787065e4d720d2c401228e016c0e18315229a455c2dc933311aa23643e787cb121621048a29155229e184c261857d0002069421cc43908d304c41614439821a002404487b1005e0d3484641a58802451c8ab8315229a070c8a784c3000216e499988d51216184c2be87cb22aa1b9446988f322b211e40d28813021a158c02584770ed213a48a985250929069634581a488030c5423c807f08b2136c25c84d6865f146c3d94315a29e13f48a484391e22134c18a832f0002125c8a38657008a188c30a8de500050cbe2a58315897210e478884d309fa45240008497228e0cbc07a8314865f10e478884d309fa45240008497228e523c8aa85e7211a195c234914506b60cbc2fb86190bda11ec200446988723c4426984fd229215c48a38497000211a49aa876b0ee2157c09f813d22a645447d9901f09ea14ac3634469838645140ed908d08d2073c86d446988723c4426986330b4211a48aa4571838610e478884d30c6218cc2cc8571062a0002234c7cd1382455a18ac4391e225404896804509a613f48a48315013e1c04034915305f6407c81782e308d115c62f3908d08723c444218e2d0a0617340e290da887310e42a9c4b90001152e35191588a47502c24a443989fa452424f84c7228e04c4393852322a21bec21c4523893e1c9c8a8876322a614942a8940b107113f60a984b9000212ec78884a529ce451a267c76922b112e63ba9158895b519c5568148891f1054194886501b2196c5c242238ce2188c111448988560f1c1c4446d8d122652223c02916762cc458a84ad164909ee0dd8241289a09ea1e5c677002651e44bd429ba85a0a6c1ac431789463e1a14dd4d519a908ae21782ab166a08ac33d402985562cd433d8029194a08ae115823118021b245d2402985562cd40148ba5268e08946004029a84219ec1e682ab166a02144108c6100520a6c1dd8442853733341558b35061e19ec643824f07560a6c4448891114203446f587ed197202cc05c8673052a3002014c0290cf5032e55e80ca855719ec2b3868d200e2054600831718c20aac6528aa5103e109c65c95df199a330405f84e1190e034424c903102ce2db43418ba4862f19ec9a68ca514f231d418388150ace48e466083cb174a0c5c6b98b6d19710f2e33d934d200e231a155c67b0ace558c33d8a7918ea0c0c20f900718020aac1e58c6f19710fd657f8cf6879733343378c610e5e0ebc3eb43438012024a19ec0bf14a608ba18fc41907de0f24117431187964c92184c8bd03b90bfe05f872f09f90b563c385f2859f258c1f542b58c3a007214cc8f309f5030e02980c3079a03d20ebc671088d03d602981fd0446030c02981fd03e22084128946729060eec1dc86750ce207543d88299056a26945e381d70bde03d414088b2856b2084188429983fa07c406183b900a6208412894830cea07545b58b192842255c89885ef025909c637c947884d7237c4054251a8f2191c37c91b10149088e34695768187030c02981fd10bd07de34590170966169c2f040c384a2088c06181fd03ee09c408a826b13660ad46008299162a2fe45fe8313069e484a15ac2b302a20d3c15a85fd21750ad610a85fd1fd105460a88b3485672cc41158ca0853317f4600426b80a607f40fb867104d60a642d6426b80a6) (q (ReplayFast.packedGroup 6 0xce16180330d2508262b285612ba9081661b84ae83df08c4203419d8aca15840ce82c300fe4d1c5c441e7902e1b320cec5610aae1594161807f080e245c161417382e638da0a6c1330e4d046e37d852502350226044841c826b2004089412f910a1dac17d4105820a2f5208fc11f0d0601fa08fc07f00ae047c0868135025e047409492d5033a156c0f38ed51d6a07bc0a688851dc907be094811d025e3b542ad84730d721b9c5a68b7e83cf4cfc3858fa51f4201f47d388431f3d06760869429267e3aea0a6cedd1dbe01f4771413580fe015c364810d026a1b5c08681351d6a04d4086811f029a0e5409a810d023e01fc0a6942b020e015c3649457053e01c41df87470a85053601f8d2c826b01fc02b86c9023e043409a80c3007e0274073855b033a01b40a6903d050e415a0a6c06f03ae01ac036810d03ce406c834807d0b76417c15d814d0cad079e24e9039050e414a0ebd07b20e6127483641c1a0f641b403e9062826b047409a419d94f20c4c508413580fe015c364811f021a04d4099819d0ab6039c0e081d7094e128482e939520c5075e830854d20f64e5483541c19a2624b435c939320f61284836419da0e2129c250905f20d2539c8394135823e3bcc03f80570d92043409a8ef10ab64b5407580e7066e0a7c7778e0300fa0f6c3c18eec80af01fc08f810d025e0474094813503de067402b81c103ae079c1048ef107763bd43ba820483cf030c01f8d1e83af0a8c76a41c180ae04d4094811d025e070476a8fa309a23e9a0e0c10d00fe04bc08e813503de015c16b828a80af01fc1e6807f033a047c6cc810d020602b4083842528563ad49e48129025e4cfc48a80571d76080476f855b038201f40dc8edc833b043408f807f03de079c08393c91d6a10949a281d70339079e0f381ef026a04a408e812f00fe0434139829905af01fc151c0c327810a6676a828b9de215549a680ea84e704d4094811d025e01fc086954f1daa3bc477a93c10eea0eec102c55b0ee2079407541e783de01fc00c800d03ce555c0ce41ef80fe043441083ca83cf01fc08f81d680ff079c03f411f80fe047c0f3d421061e0fba08fc10d0c3a047c0e9c01312f5047e03f811f03fa4f0208fc13502520474097807f021a074c410810d03ce3aec778908f014e526c08f41e78ed614020f2d49d08120f9451141d39dea3b947be855b0dad072e7b384971eed06967ba84971f0105c6572833282572ba43aa898a80ff04ac03f8abb03061a4a095ca7925a902260868a79169101fe0868abb06261a4c99495610669016615d80132ba9015e09781291dc500ce28d8335265100be01983d3005e030c05184070abe015c4ab87031f361b8c37285d11c1a1ad41634057805e030c05183d3080e157c02b922b093a48da02bc02f0186028c1e984070abe17bc3e58057093a01f491c923524221da4a4080452a02027c43a806904e617941518bba80af030c05184070abe48a490f922d2902128c3b48707241e489c8dd8045013e21d403482730bca41141718bba805f00bc25484a1243e1dd4916402f9e76127401740338e0a539c0f480330952129c9088775243900ce79c84a3005f3cf43ba8f4680570c548a6807f1e2200ac2548553229d00ae017807f1e220c548a681e5005500be03f8f1100ae016486d912d005e45148b8914e805f01fc7888059225a016c8a4871300ae436c18a914d0fa21f3c8aa93b922ad00ae03f8f11062a45348a781a522ae1f3c3e5914522aa072c015802f228e130c25884670002452499988d9108210e2017c02b09d201fc788803302560004017810d011220f4479831a825745643ba914e805f072c161807f02623c42015c1cb229e01fc7888407005e452425b800108d2453c03f8f11005e45242589147096e00040b890db0066072c18a914d034a455c3e591550f9e4514015810d0012022441f890b0c2604ac2be94092119072e8a781a522b200ac03f81cb22921c1425884b7228e00040f3840702e21e8440981d3029105c603f8f1100660c548a681a522ae1f3c8a2802b03de42342c0817083cf453c25884b70ce60c548ac876f112a14620e5d159229e00ac03f8f11005e101c2aa80010ed2454c29282d717c906968ac807f1e2206948a4802f080e13a48a7802b0396130c00087690972454c46985250531072e03f8315104906968a7802b00fe3c4418a914d0962451c0d29155118a15fc464890b0c2506968a784b7062a06940e594d11615072e37287031ca106968a786e500fe3c442589147006612dc000802b062a4534197857d02e3184c486884109f9046e24a848080ff01fc08d84cb229d046e03f811b097e453a08dd1470056046c000807f062a45348a484d502e206948a9852508fa23449ad81cb22aa11748ac876f22a1072e8a4831500fe046c26a8171005600040d291530a4a11f446a890b11a623cc8a381cb228a030c08d800100fe13ec2a884f1129e16147d941cb8dca00ac03f8315229a079c3e7861322ae45642be87870f5a206c19741a582360c5403f84cf09a905c637d84cf22a505363458a2e825716040e58612823701fc268914e80ff0c548a6807f2292453c24e8552822f1a2c6ff407f83d21c148a7402ba29e0c548a685ff0bde16dc03f8171097e13440019149000216e42dd915721b600ac8ac87fb0235) (ReplayFast.packedGroup 6 0x9842a083330cfd09865c5886f2ad61822126c0c7042e0e640b68243049a107c185424d85b610441f3831e84870e446f38756842f05b40ee816d0426031c058866f0e8a05543d38af902ea067618683ee82eb084caea8255049905b66fd80c682ab1e5c01440c78fc205549a3868f0ea216a43ac89fd02da067433483390d1e1d443348817084e1ec43c6942108862c140638189135905b640b87b10f1a0da49a3845b02da157c221880101ea2a440d2416d8586041c03f8549209d05563f087b10f1a0b740aa80b1089208d48af8a3514561d643aa87690eca00840b682c90d020b8a0b6c40701d20b0419b8a910dee06944d08be282ab0efc16e826f0ece1a3c0aa83990a5e0afc1ba822b02da54c416841558fc21e343b387b101d2482c0aa832f0bea0fac4ac883105c23a447448caf262e05d4553824282ab1a4c0aa8e911d1232bc98b8175154e09820aad20b1d020b0410b9261066e1434810872d09d605543a9432f8fc21e343d8920b065e1984333838b058217f4387438ba62e0c342bb432f8fc21ec43c6920b091e0cbc1868540865f1f843c6940f082625640af88311d120b8616085fd0fb909be3b387e1080e198c2fb858f0782199ca98826f0b862e2216ec7e103860b74224853b04560cbc15f42dd8fc21e343d8880503860e2c1e0920b08fa416c11782dd05c2472ca6f928488fb070c3ec8575033606dc85a81c522110e2e3f088050386457c51a87690f621e341e392808487090c181860286370c6c6ba8606823319c4310859f0b22167408c423b8f2e2cea019c2c30a362184261847d071608ec03f9421012600cc3a288a3045511f623e82c289870b0c2cd847da86e10442da40158ec23d4400a81cd220911a6234847c889f3d240ec90aa860319f4a218ade84c3151c22783010b8e10fc015916304c2468c33e92490f3a197a04fc1fd013d12fe7c69247051e469c42792a90a9a4b349c4828923dd12e694e900109ea250a241c48324210c4e189929e896f496c933854d1e99125690e922d00fa4912249c495092512c625884a1094e4a52258cf7900fa3da224ac4951eca01f47ba44af8a9a4b2a24ac4a1094e4a42249d2a5259215347c4449189224a5c7ad84a12511124624884a70a9a4aea248cf6b00fa3dea23ec47d25350bf62e7848a855b0ab4910402f805e0bf47ea415182a23002241cf3d0a9a487a23ed2bf0a9a3dfa236d11b039a3dfa235d217092e489a234c469092e127c7b04469a51e12947b844678efe05dc1f9445f89ae063437384dc88bb052419b81a500ea05dc47f849085c7036c17143cd914a165c35c83cd002e4e4a1aec35d078d11361a782aa82f719dc0bd444b9f0e127c9634445888a125c24f8f68888b3de42529294834b06949608f810a9a4a7221cd2e3094a3e32167c66b069e15b4167442597e21cbc61143af8f760eba20ed2a1083a01f42a68f84883b4a3496284a71edd105e7c692f509424b32206cf9525ae153495a44099f1a4aa425392f4880310047b88f8700fa3d82200c401254612849474401894e153496343fb894a12a495143f79ea2129492f43e59c3e0d6c9918718834b0694948849f1ec9069625281a482d313843ef866d041605a43cb849908da33aa1d7cb5f075e19521e6c6bb08d6139a15cc2b903b2071476c4395872a07640e28f08872b22ac845426b84d620221b9c373254e4b842528f8a86e70dcc94f84a91ed10dce25184a71f050db61ed93ae86c72db425a433f9c3e1c6219bd0211366052a19ac34f254d04262088109232a4dd211ac9f31469085e32f834f0c19061e304844f0602151a06ec2450f7e0c742158247148a1d5420b40b1817e077411783072ba62aec16180090126077405f8399016200d419e8027045e19bc01184af057e103c18483af0456111457c40bfaba62aec1618009016207741cc8449003a09540498027006a1cbc05f8a25061a0ebc15e40b1abaa0774ae980dd0162112400e831d076e373c0c3855f06690376ae9800903ba085c06e855f140e1d1c3dc88551ae21bd445782470eb2008419b823500390cde1db825a842f0e640ee80092ba6008c1fb8093004e19bc117829d060612bc15f83b7075e2d7c1848af9116e08ac3c9818b042e02cc5bc43359cb205e40d6877686671cbc18687d685ff0c0401540bd8012024c5128535086e256c472866b09c20bfc1cc40b9817202f41cc432f93060b42137c7b104de06643c690b486471ec41378199219d0c5690e922d0a9a3d1a189cf830a9a4b0a182c40718de1cca079d16b28420c4c2c485a5080e17dc3cc85f901e64cac2c5917d12b223ec71883150cc503ce36f844b0e4a0b0c18280f3102e50ea18ac5f70e4a101c127852100560c042fc86de8627569c20342e593f60b92187c3d709420aba072c0b11d12056407242e386da370a16bcfeb00fa400a156cf3f0a9a484a151c4a100fa3ce214cc5250a4e4162145c0cf0ad109ce086819d8586067455d4209903a103489e419da7a65084161807f07f603ac40b8fdc8307093c01540cf819e06742b285610aae060c6fd84372842205c21393710586110c1dc80250c2e106421082ac830737ec1618407044a0afca1085b514420fbc205824f09da14e415686ce819f15942b082c30aae08241398231080e074c349861f0306033a139c2c3286e))) (q (ReplayFast.packedGroup 6 0x14c1be8bc880a7004c15386312845011e02380530ee61d0439c890f1aed014e09680472842159c02982550141014e029876d01ba02b40968047053e50842b38013168a095421694dd016204ec07e81a917920b4c51e81ff0d7224bc1314053808e295c09f8053019e2dba09fc047053e0b4c09d835281bb011c09e839e815b50840c8404780a6033c023813f00da02b420a89a110a2086a056c0530ace033c2af942101620602023c567019e157c02994210302011cab9814101b202c2023c567019e157c0299421030202c49c4820d01b210547d68865043605043238645008e36cc41980ad1c66285c1a880dc83034e2413b82792a922af400686b9028211cc06c822f2ba62af492883e92aaa077418382d10026186431e87bb2495014ea108567025a06240c0819b0322014c0588767045e067c8db826905a1067e18381dc8337062409f812d0ace064402982df0732033c00980b103161fdc76887710ed61dd438c825f1b5d06462b3812d2ba506262b3819b031203640cf81910025067e2b382be8313066c06c818903020cac0a0841501b21f642ba82d8833750842b395d3031306042b3822f0ace50840ee8567284204b40588567025a0e6418394210abe033c0c480130316095c0cd819f0ee21dd4acb870908e60c520cfc30727f20b420cdd42102e9062618383bf13da3b1a096c567025906063ae86a6825b3eb400941098c6207848814101aad20ca207fc55906061b4206ec62b08ea0fa205cc0cf103609b43a194650f02131c2e840598c4e0e0a009c059005a109c40b95df00261f8406381d5058616d42058399057e19ec30b80b917650166063802d00b22e2203dc75d085a0b9c5538cd6805b0174067802d018e18a406e80ff033e01ec09f81011bf606f2080c0cf22d602c4208821b04420d24ac58645025a1dd43b5898a80f701742af80ff080e031c0cf80cf0c5200b4080831d22d602c408480871e7e01ec20e87751f15040602e855f01fe101c063819f019e18a43cf81bb010e3c1a07fc0dd018e00b400983b70776066a06ec0c7002600b4af380dd0336038e16280b081bb00b402e80cf2bce031c3148757033e49fc3ba927a80eb12c495384af1f15017607f81bd00ea00b406e80130fc245ac05880e300ba1d743bd8a9f0822083418e842b29921d7417382c522d6092408082cd1af904061238b0b0dd20d72071c0c7005a45ac05882c5033e18b43ab8411063a10ac06e80130fc2480c0c3875d05ce382c13d824915ad01d6063801301c600b48b580b1058a1d5c394807481c700b40718de30379038e07180c70f3e06ec316819f220624ac3ab40e381c603fe6fd802c81c71ca400980c70336004c1c8802d018e02c41628075833e00a40aa86670fc501760ee86090cf60c24117402d818e18f421b80e3005a040403a80130fc21ec43c680dd0d1200a41f782bf0cce15b402e83a702be39fc74480ff0831038e0718100805b03740098101268e00b40638181005218f422882be8303169433184070b860c42080c0130fc2031c080878d0c5a067c1914101818e0404a8381428203025c06e80130fc21e343d880a1084e205c76681c9031236ac4d640a181620efa03ac097268e04040a583bf1096025c08080130fc21e3406e80c70f62052c06d845d00ea07ec06980c902924d1c1df842b04ba26b41bb8833154e2c7c13e8a5e80eb052c069814904021b4c03a845e812f025c050410180261f843d8878d01ba031c2af80cf0c520404050820103024654249848b27121ae413289ac8203033c2af80130fc2031c0f89141020240842388141125e03143ec41bd8026031c0cd419f84b220d444c40dd81ba004c0639421033700a40ee83a30c7905b69328433243904063c687b10c52124a06ec0dd284202c206ec0dd01c74d1c0ee40dd82da10bc05880d9018e037443289a11ae619140a581411316033c556876b020103760b680c70c5a03742af80cf08321cb4163844d254d03760b68275085e02c406c8ab90336067c66e8c0910aa0da4071834901ba096a0cfc387018e18b413a8419080e09640cf901510020b4c23b84550ec62f420cfc38704ea2b440ef8a370ec611520cdc16d070e031c316842b04ea10bc05880d9071e1cb4163848b0832077c3a08245037a1154404946d064a1d8c3268637031a1e4443f8489069a0e220b6c0c7085e02c40b6862d01b21054296819b04524cec0a08419080e033c3b994671366096447e843708f618f20cdcab9114e2ae42ba87d901b21054106842b03360d0479982df1a720a84419882282db03644d08d73029605040678775155a0406396862907d1004e0b680250686004c39d8093085609d416180c70a361d2c080875d020e152410b81d70f021d0c39e819f048e0c94404864d0f22089c31682091201075e245862903ad085e3b1927d099a02c20b6c0250686004c39d80cf051605b4ad3843d016105b60638629004a004c39d82750916190c0ea860f09ee14dc8b5847b0f1a1ec49644013804a031c21780b10576004c5c440c7818e00948af880f0125031e063816d042e0e6401981dd04de031c1268261048509be01184490e89098612a822e8487031c10b839908220f9c0b6824307f21a3c130840700520c7cab58cfe84c3031c10b839908220f9c0b682430d1e18d499485eb0cb6) (q (ReplayFast.packedGroup 6 0x3b341cc80f30686267c15f816700320bcc21082fe8047508400982c3001201747d680b08017004c1618009085e036c01180d90162004c16180db00460744217802300260b0c004805d0e8a036c06c839901ca0fe43fb82d1006a0efc00e82bf0c32002c102817301aa03c404880ab004d00d600982c301b20e64168842f0e8a09540ba822f01e2032c31e8dbd086a1eec04b83f51169009e14f875d1c71008e06d80e5085e008c013807b00fe004c1618023085e036c004875d004e0394394877d00ee1394397803480ef10bc06d802300f6004c161800900ba009c2888077077e0b0404d407f885e1fdc0ce87450fae19ac20c407b80260b0c004805d016205e410f818501820f7ca6e407780461d7421680130586002402e802701b6039421785112b06087c0c2867d0ece034c1ee83df29ba0bdc1a982f908fe04e4a66857300f601dc2d683f303ea1dbc25b83f7027a2db420c407b8c4a38f203bd3db126e1dea013c027085e036c00982c30012017428980b10e8a03941cc866f00460fe43fb8af90fae10d43c98729116e2ec44aa84e505a24cf415f818b0ebe18f42f783ae804f10bc06d80130586002402e8513061a009a011c42f030e08bc06d80e500ee008c1cc842f004e0cf401a402381b6004c161800900ba032403b80e500f61e9c0c5807b00460fe4071807f085e009c21b82d1053a09a421a82e52379038e1cc866f00260b0c30c8625095a10dc31e82d115f21f5c23d87bb0f261ca49168e6111ce48ac1e787fd1ced032603b80130586002406d80e500ba01ec2178143045e1a3c30c80c9042203e43de87c302ca266406680d70e922a44a4b40c9885e1d9c20c83c909c901de00982c30012036c072805d00f6560c0c28511045e10bca358187077e00ac03b8dbd046d01ee01183f9085e004c16180b101c605e4ac1821f030a144c06080c910960f74045807b040205241c885eb1066061c42687b7086a22dc45c89551062551c30040e5885e004c16180090a8a009402e80e3016205e47d685c52b06087c0c2858701820f7c48180ff28d6060a06dc17d00260b0c004842f00ba574c7d6875707de036c074875d01ca10642188745144a1cbc15e8aa31f5103a6074817c81b7004c1618009085e0174ae98fad07de218415f875702fa08bc304831f065a32bc06d81590e5215d4298417d8026142a074c01305860024217805d2ba621842a28fad19ce1d5c074817d086a2be445b866b12aa4fec3948419195e0564072857509fd05f600982c3001210bc02e95d31f5a06720aac0090f021dfc0a4814b02ee119c0c685170c4a0bc2074c42f2ba605543cc80e880a31c14548400b80260b0c00f800b035e0afc02883191c8a08aa06cc0d91342052a0b9c0130586052c4348192828325240068936827f3e54977849f25ad04f62a7872f0d8d01fe928807e825b2f54023c045008d01fe8a58abd031900cea518e4b0f01004e09e839900660894399807f2842004c6f18273084204b209ed34700670434019412d8a4200aa074c861057d03860f68172818f148c24040af815e029c9b740a58dda293a050c34f00ab0acc5fe402d836a015405080a51bc200b410340a580aa04b2050c055025a03840634055a2be031c0da868b0c3a1a8409f813d018628b402a9497014a01044b08653041e0284074413d827e457c06386a10c3a06d410383b707721dd40748de1027a1874100868b014a0fa432989f9041d04f630e81b50402081c1db83b9027e03a46f08eeb027904fe00480c6827b2f0c51a40c5894e4aba016c3b7077200b4062413b8c3a04b630c801282131c644ab82b681fb12a424e84a31eb10376935865724b1031e0da87c70f42378406340c581d202c205fc445062502b610982c30a025084558900a81430ee49e0409389a6394a029d2c3088a4b4c5ea80478096052a019c2c3157600cc164401988320fbc3cc84988013159c00480930032159c02383ee8033159c05681dd0032159c1178019015a014c2b380a10792294c19e80b30732560c3ab40ad8ace028400480470a6a4d1c0568398817b025c6d58370815b19b404983ef086e13848c240a18ace157c20c40538ace00b200cc42d0eba0b9c2b38013008e00641a994dd05f2028409d87110b82079c013855f0ace02b200cc75d0ace004c1ef85b5003202fc33e8aa3262900660238567019e157c1ef85b500320ba40298013043e009c056c0bd006901ee0ff94cd1b4d014e3fb84070f3e06ec1e281088033157c216875d05ce0a9c27383df0b6a0fb42b38013008e033c00c84070eb6014c03d88610cfa4c540c7817d155e0c0461783bd009a38446089389152a1e7c80c90ff21ba14ac1fe407b87be16d4ae94053827a383a00cc567004a0f7c2da80530eba10b40098047019e087c00c94c305f604f403d877929a62bc4403407b808e159c2af80cf0eea00d4013872f097d006600c800d011601ea029c75d085a159c00980470012157c2438d010ee6534c40588070c9a19140508a310dd61bb42d98053018a2c62050c42d0eba0b9c2b3801306a653745e4813b0b820282029c5670012157c02384870eba10b4009805307be0d4c5e48aaf014317e405f4053819e157c216875d0ee6202c322864d008e159c00494d3100e004c2da805305f62abcae940538e5200c4243875d085a) (ReplayFast.packedGroup 6 0xd3c0ca8b4e830b4e2438281171f2a12948f082850e321ba40004117859a4e2408b91ef0512491a08bc2c904920014acb9395001a2f5408b850303090b269c482cd2552473c16486e9050a45da164c7050e310926166800503724aa4acb8bb904924a6c16483fa84931dd495a41b9891a060416581b9001e00349c989d50d7211bc2d18248859304ec1648406859b3d84a738f8c85970f348ca428385064aa2164d113039a3d82163c4c913650b1600484ac8587002485242c1a182125c85e41a7834e130215fc17d04050af60ea80d50b79072e0e584a5093e4a4a15bcf930dd20fca158cf3b1ee20ac478b42b5856a0adc7bc849d1f050ade25484a125850ad69708f8b093e4b2a159c2811e2d0ab600480f2848b091491d42a181ca1032141d2cd0a9a3e3203ed2d7256a01f4980426f86d61e5c15542459e821284911421d88de11c435e86bb002215ec10e422f81ca0bb2114c18102b24e9a10ec17901b6003c00684e727d903167c780c525f5007e008801f0bc649f4076420381e607de0ba8173040a08a20eed115092e44720dfc80108e506d6008896c834f003cac74161a5ca4aac24b92ce82a312b41f940fd86c6230a070c00f054103761a781dc816f14fc5b68b30812b124407e8491012a3d7424b8f6c814343b436a8148813b08740b040958922127c252928a811f49ec03e925c80db069c599403980aa05441a7803880d701540a880af06690116050815080731ec405780d1254900b609d8039005a0a7201cc13b030201ac03780390c8e04f4077402d808a01b4061813b0192023c04a803f0082080c016809d215a054c858409d813a177492c81b524d1027604e925902a6497204ec09d02a61dd412c409d830e49ac93d8bc30b02060c0a8402d8276030c0478041040600fc04a802d00860114036809d016e17740a980dd050647ca06ec1871f7e42548f98215233645d42c091ad06ca307204ec041012a00b4021804500da04ec04e89a501ba03848bf9091036b160401440e1812a00b404e89a505060a348dd40dda2de0a0c8e6409d808200fc0c38095005a0114036813b251a4b148608ff50b0208541d08c1c811f04ec06480cf013901b60c0813b019205640c2856f145e28cc13780e1013901160c0813b019201140c28a2f202d0116022806d0dea06fc122406d8cae04ec06482ad230204ec06482ad08b2030c06e8657027603241568045011e027403682b2811f195c0c0813b01920ab404784c503ee08bc0da8f1f05670a0c8ec42ad808a01bc259809c854f1bac9ae42a38ade09ba150d58f0cb10a7e09d829d827a03ca11dc23b02a102be2fe8150801702bc0054291a9c6002a049c0930015088e111800a82030404005428ba126002a0bdc17b001509ee1b3800a84f30e5c00541198232002a02cc059001502e605c800a83ef07dc0054277856a002a13ac3cb00150946128800a84e71a0c005427184e2002a095c12b001509be5ec800a822f045c005426d8676002a134c5330015099624d800a84c7184400542619106002a119c2330015096e328800a84b30f4400542578c9e002a12ac60b00150496092800a837306e4005424d92d2002a124c6bf0015091e42b800a848b0dec00542439496002a11bc89b001508be2d3800a84530e94005422791c6002a110c6b50015019e033800a843f2414005421b9326002a10bc9c9001502a6054800a8427401c005421187b2002a107cfbb0015082ea92800a841329f4005420593ae002a100cac7001507fe165800a83cf2aac00541e19ca6002a0efcaa500150776af0800a83af402c00541d1a60a002a0e4d5b1001506feae7800a837b06fc00541af9242002a0d4d5690015068eab1800a833f1184005419da9da002a0cdd15d0015064e637800a83234a0c005418faa0a002a0c4d4ad0015061e9d5800a830b4d7c00541838a02002a0c0c68b001505f634c800a82f31a5c00541778c2a002a0bac623001505ce310800a82cf186c00541598ce2002a0a1c627001504f640a800a81ff204400540f99032002a07bc55b001503ce356800a81e31aac00540ef8d52002a074c6a500150396351800a81c71a7c00540db8d3a002a06cc6770015035633a800a819719cc00540c9a95e002a063c4bd02ee0522060c68d001502f6382938906be0bea058c5250df6031a055d047243e48bc29587692465026e005855d26be19cc1bf88a90a3e011ca8b40978cb203dc077407f94f2002a03dc231034501de26d83e880bb21c40054035a1b2002a015cb3b16562bec5944027855a009c151920e804b00d401580250bb500d61cd82930689009e15682a3094e3cea012c28305223c8a011c35b10fe0e1200cc9671caa3cba009c42706c1002e00c800b0046205c4958027002650f43cf81bb0786442a009c02700160064011892b00260e64012875d045e50844cf829d006a163c03b85f6806b0e6433782bf273a0b42013cdfb0045004e9a380228017004c161800900ba0064012800b004e0e649a3851310c23eb4343860d0ece171c2a3866b0e5e1e6418c843f07fd009e013800b006a077203bc40504161f7c1ce403580260b0c0e88019102e109c0e48de3017a110a013c21300260b0c0048023102e0724a108443012e29ea011c00b03b9006600581dd0046004c16185f9102e4d1c8b58669045e)))) (q (q (ReplayFast.packedGroup 6 0x50c09680030276028400a80470076052c0a480a7036206b400d8049016b0a4c1468f1480cb1edc12b4047828607f401bc1750012064c19b813b003a028409e8444803b04f40aa400382ea04ec0a1800908b2011c16280b500ca283400181fd03ea005401b9379077639648fb40038012116402380b50a3a035c0668a0d00ca570c0a1813b058a129424b8003002a3d2c0778459001221241f94003827600240fc81f30272369c0ae937907ba0f8c12e801d0876000c62c824f18fd02d605a8143027605d402382c5092e116400481c301720fcc74e922303fa022c0fc81f3012249ac16091170866053c3c095070b6203fc1468287075605848c091d91a624c8c37990248173050c09d8175058a125c00480d301da0adc9b380b90e3103b607681fb0286125c023813b02ea0b1405a80d3094a11641588c5d0bc600dc3f9938481df0a3478b40ed8286125c09d82c5016a034c22c80152a0e12947a584331941034e0fe81f901a61b9470f86e903fa541c0ba813b0012068c109889724de461c146922881a7050c38c895701731c0412b40b5828605d42264053801243b4a2c877e808f050c09e813b0012011c256849725a5011e0a1813d0dc61d8c4ab821a806f002409d814302a2050c24b8009027600dc0508052807b002406c80f0807700ec24b84a51e9500ee7a4849f24b100de00880090292164c0048011025a05243b48005002a00ec24b849f1ec61c6c29286fb007a3c5411f86dd047a03fc07c81a513ce0a3414083071e923c9c01b8b710f0a072a01ec0091c9a052a01dc009025a00540a5803b1eb20a3c726916e80770024096801502961da400286db094a13bc7b980ff0f62069401d87ef05623c5ca79803d126624d49cd882f08ca1e6c129403b8e0e3ca472682b2802b005424b84a51e75005679c849f241d00460088014803f076486340158286002401d801f0292005426387810ef603e413e83c71b89005602c80090292007c01d801502ce05cc0a1810d008e1c9c05a950714c60734227954121f902d6004814902960f1c1e180f908461df411b949f088209f4130833103b20a2484c4047801205240a5804701f21df43c0827d1c9a115a023c009078e298c0239541039a4402023c1d903c642ba00fc1430012052c0a4801f04ca03e43c08e4d2ae60dba00fc1730286011c05a80590012052c00a81730286007c02580d301ae298c7a68eff089e13bc0b5401f816a016400f83a908a5007e05a800902960524053805902e601c400d801f0f620344076401f81fe02e400f40ed89b2076c78140b582860f1a01dc173028600ec023c213033100ee00a810d00763bf416187272142131c853403b802a050c00480470f02131c01d81d9060900ee004810d1e7a3ce427786db00760c6a023c17301fe1ec402380d11e89011e0ec8058802b011c0a1817311d20664008800902960d5410c81491d0a02d407c8014816b0624004877d02160bbc17a887c808f016400880090296011c0088009016a03e40e882370f02052426381e5014e098407640b58022050c1e38760808f00440b3814304820e5200ac3c714c600240a58149002a0162008c4d30012001e09e8780800b004405a800708d204148c880cb17aa012c6b88047000a03c2023c0ef000e02d402392bf09424b72023c0ef016a12a42254005800e004405a8469020a46440658bd50096013c7c980ef000a011c08b849f1fee049c0ab4117830e4afc7fe90c9042a07640918b21160211ec09d85bc820b03bc00880b5000e11a40028185093e128496e8117027e05f40828844827f001c05a813e822f06140ac8117000e03bc24f84a125ba05dc2de847b016a11a400885e7219205d40ec8b0c830b03bc00880b5000e11a495f84a90896179c86181d9032609a20abc2d3055e2c9208bc011019202d40038469000a011c10140ef802202d40038469000a3dc47bf849d089603bc023820302590416025893717aa0f3c28a404782fa04b40a580470b22145449b40ef816a001c23480111ee23dfc24e844b0bce001408b81571f2a05f43b48f910a4a04147808ee7030e03ba0abc1171f2a02d47b880071efe1274225801108d200140be8837020b012c0824117816a001c23480112322036e0ac819e8023001c05a8f8d25c6127c9664007816a00140038117082e0a0c06d80f70022101a077c2151641036e06d8179000a070c0ec90d11aa6167c287850301de1962008c0f701b605e409d817508de11c435e86bb001e004457a412f81ee04ec0ba84ab0439045e05a81170542100208bc0f7025e02d400381171a26002489a8123061e20aa097c12f038603dc134412f9a26179c0c380e5016a001c08b800921ae08540919418822f344c7fb84a1200a0394809400781ee02d408b841708021b9c7c38f71001246444ab8159000e079c2dc85bc822f03947ca40ef809e055c4a094d4816b045c22c80b5081203bc072930681df02d421c8116816b045c382938917720d7c0778195025e06140d7876905f6052450d846d094a02d47c84185830a3dfc25392dc832b1dd4077418588b20fec18b412f9dee129483a40ef825e0434acb81810e0a0d7c9ca80050a0e061407785c901e2061400b865901ee139c35d8718830b036406580e6825f045c0c280092b2e0644382835f271203dc3b58b31025e) (q (ReplayFast.packedGroup 6 0x2400e91351a26003c2f7802e801f011401480f7003a24dc0078009001a040c68988430bde043a00ec017008a00a4acb800903a617bc0338027006e00749104037808e019c013804500521dc400b800903a603dc0448055022a03d401b8a3705a6097c38c8403178d011e033811f008d009e00b80292b2e355c0298057004d019e2f78017008a00a4acb87710eea00240e980f71662002403a92a700fa0454439402f85a600ba02ac017008a00a4acb877500e9011e00b80450052565c3ba84948053005c10b80450012005c02380290576014e07a95068053011c02280f700a60114004807f020e07042f7801703a6068402a80f7031e088c0b18029023a2cc416780ad165901560888045008e03dc029c2231365011e0228009002e011c02982bb1aae015c1224053808e17bc0428f84809704f40de4047802e01140048b37166617bc23d813d25950116001829c807300e40228ff109423b82022c4a9093a3b7a01ccff91fe6127c77140378e0e28dc38c402d89724baa00bc1810276088400b813b04e60324016820d01b201ec14a8101044e012c9e28228805b005c09d827301920604016813d00fe1cb401b8291008e16a201bc471001a50048c889b301922d2429e8bc30ef100be1eb8b24805b04f40c840178276060410f802f053e03dc00b82730276032401b87b10072011403b802d0186378c047805308662cc45b1834f0bfa04f49534045802e00dc3d8932304e604ec0f4939303661c7a01cc017006e1ec46f181a9053e03dc00b813b04e603240578045242500de01b813d04e600bc09d80c4806f00bc14f80f7002e04ec13980c9005a11e401b80f904da044402980c9015e08ec97b4037827609cc14f80f7002e032413a825103e2541c035402f853e03dc00b8273027603240c087750ed609d4017815304a2087c12c81ed03e22c2ca83880b07c600dc01c402f827609cc14f877500ea04ec13980c9053e1dd413a876b0ee203dc00b9389110a4e5c5dc80bd01ce09c413c820726ce3bac1dd82d3169200ba00bc13b0546062c0ac856f0b5609cc0c080170c0a06ac5464017827609cc0c08055043e005a02ac2a30192261c4338076802f04ec151818b02b215bc2d586c504e606040f4939301a608e400b807901ee51544d385d880a711e4094811d0382019c16b4033827a033c3c0877d0e2e2602001c1930066000c029806d027a0152036c1430199014e09d8143042d000e09d81430006355c71082008007050c001813d02760aecacb81c304d2074c0ba805280ab050c0ba812f03262b8a019c13b0006074c0a1817503fa541c15d803301ca03dc16384bd00a700a402a806d069e11ec94a404781ee0bac0eb4033827a00cc0fe95070276000c0e98143032602dc03640338276000c0fe95070576074c0a182472a0e4b0c00ec47b00d9000e00481a30066050c09d801d027a014c0ba800903260cdc048808b03f207cc0fe8003033e191c32593790132028406083d5008e00dc1ee83e304d5011e3c0877f0e3a011c19386ef0eb20084973878f06b102863f992e8813300241ad83e50f0235ac04c87e9151d00ce09e8175001200740fe95070122000c09d87b1006600041098897246a0a3493b4047808e1f340b0401d832604ec004814302ea0cdc00e80a1027a02fa03dc24d03a5013e03d8ad88097012c027818681af077488c40d59bee0a6a069cdb11d72129c74740b98bd603e4079823304b6033c2fd85bf045a08a40ea4071807618ba02fc0b9127e00ec0a5804b08ea1af40ad9021029201c402f80c10a2902e605c81f3071a034c01f800f00fe370a069d3cd01731b641f9403b817205d40b9803b0146034c066817302ee085a069c0c102ee05cc0ac813d033e1dac12b898b1c41033611783f2817304f40fb80f702e600ec0ba80a3017205dc182859d0b3e074489a80cd02f216440ac949f08820f8432c81a701d60bac15c81d7048224dc3bc40cd860a108c9fe83c303760a9205cc59f0b2216740ba81730076028c0ac81f702f202e40698407226a03341e383c506ba218446083e1010e19640d3800501d6101c06a82a9164903561188225084a30b2069c1f70b3e05d401d850f0d660272066c03b0b3e05d40b980a3080e046445f40b982f216442ce81590ffe0a2c3fa84c107c20382023c04724e502d605a9044802b005424140b58a5211aa053c0fd080d014e037805280cb00246f9404980120afa023d25d092e49aa01dc00901b500de1ac835b081e44ca00dc9ab0e0e0cfa001c009028604ec0ba8003008e006c053812d2a0e00dc0fc89a51c42012401d82570ed205b201dc03b0e020192024c009025a498c024843324350126a83803b0e06474c143921a80771c64a4086e90076387c0244037828600da053c1750286002405a80472a0e006c001918f24b9006e00d820b0c8a038c095401b803604ec00e801b008e000c004814302ea07e40f980a7016b064c19b40a7a42a029c92e80b50de6241c8ba40b5aa0e002495580b50dde1dec3c087fb01fe071c65889e6816b0a348ba40a78866497200dc0472a0e000c0ba8143001204b400d81f903e604243728e1f0dd200ec024821304ed01264f3917924c20a3490c403b81aa03fc72f401b8286002409d80a102ea04b40238003002a00ec00d8109056e02d200dc00902ea) (ReplayFast.packedGroup 6 0x7840134035804e024c89240278a6a03cc01384590a6a00d4892815301ad00d62699124804f3c342528035021a000c87d8407029a44a4013912509764464040811b0ec644aa01acf0d02623c342528b3109de44a40138011224a12ec3b191190a4a44aa018d191040a0502016c0030145009e29a80f2804b131c892401b8722010c02080030886017c2148a6300360db41a3401f800600b4014803108f2003c00f802b004d007e023801f0dce044c0148479001e00e401a802503aa2cdc0ce80ba808f007c8c880290b3a00d415d81c903a9007e014801f008a02dc008401f88f2003c0c680030c5e0fcc2cf8f7d003e01160148031806a00c200fc01f080d004e0098016806f125c292852720c900d623d80108053000c0148016806752d453b4015802a115c019849f094a0a248e6403380663c5c1408f288067149424b8f6280630aecad381d4805b00ac016402fa7be0a0434d90390a52476a016c0c9014500ae0018070804f135c04a40118052009c010813d0006004421383930c5d009e0078027000612d2014c13d001e080a012c21312f5008609e80f3001f01fc010800925fe003a010c0f90042033c00180f7080e00a40418009020e028c77c4021801e0474014400f801e000c07b8407005228840048025017203e40678083248a028c0104025801e03e4004943a801f03dc0158ca1005228440678003080e020c012853507a6003c1d681db18fe1044430819b194a02cc1a7813704ce216a007c0f7005600a450880250012041c016800f19560fc4ab080a9069a410a016c0cf000603dc20383d3005632840148a11005a020c01280d9001214d40ce89e90d6232ac0af80b30cd604dc42c885b10ba23ac470886b09f207ac1a7813d005e3294027819104a900be09e80c1019e002411a898b04aa1d3c1da402d994600ae014800301ee07ba014c00901ee2cc401280d90006101c0678b27027a4d1c01481ff165a2cec2f583b107922c9402e89e901be057c0158861045627741a78797280a1632015c15f0012030406c820d0056025c282898a805300245998025000603dc20380cf033a092c1088b4904aa085c0dd8ad909bd009601280030012508404e402581ee000c00482eb03ae060c04e402181ca04747a340178c5e0322009c0090405002e28e802d0001001e010800b0022001c09e80c1019e000c0098763078e1c8c00b87471d9e024c0124017800604f4060820f0016004401e80130e2e04ac1e38199019e005c07940238a52414a00cc5250a56415200bc16709a606ec2b54013800604f4060800b0022001c03f8013037a0f0478e8018802704f4067877f0eb21c7400387290062030401e800b002201fc401801301961cfc3a3874302ca0a5c20d878f175d004e009813d000e0304107807f019e005c26486ed0a2e018c23b40178026000c067807f027a001c008800b0efe1d640b380c707e63954ada83c712cd004e09e80cf0efe1d64060800b0022001c107807f0006082407481250026005c11c827b04fe39541e08966803b009c04e400b819e002c00e4021819e007601380110051002e00e81670022001c03f813d0182033c001803d00161ae438b83690dd620043778741004256d40198b1900460e4409e800700161bbc35c807f019e00740b380c1007a1c5c1b488010e820084ada873d005d00ce0de8035078a5362017c003080e030409e803d02ce17ac008820f118612d4155836b12ce0f1402587b710de05a45fc40218efe0fcc022951b17b9002e00380c1027a00f400e81670022083c03f80cf000604ac1e280330eaa1d643b18021064200bc01a83db01aa1e2400581490e5200c43ec8467069611da005c13d000600441e28429018200f403f80cf291e023401b810b0272002c02c8a5d118500de09e80c100fe3c740018011078a001c554816f12cd00be01987550eb200841908007027a0304095800300220f1400e81670e5200c4067880305aa00dc207802e808b119c0a24037818209ac6e68c908067000c008813d018204ac1e2803d003a001c107807f019e095c405877f07c60f6c38a84d302e24d746788357032e05bc0a2402f8326068c3a64013814a464c28b80628023004409e80c1041e28849a3842700fe033c0798193293a016407581072852111a008c13d0402033c07981670306508451080070182077ca258b192a0e0de41bb86ef0006083c9a384272bbe066402c82a70ec603440bf90d3038a43e2003c13d0182000c00387170256004c0088007019e00bc44f801c8023000c09e80c1000e1c5c0958429078a00bc01e820f00fe00cc01a83e307b6065c3ec8575036e00740018011098e134c70287b908a6101a019c07f0fb2001c38a802f006604f4067877d0e2e1b2c55982d5018200f4107807f000600740088197283900be001802f07660c12017c13d0182001c38b812b000600dc0dd80cf005e01141e291052202027406c80e9098e134c87e8f05029a43ca022c13d0182001c38b812b0006004a01bc13d019e090a017c13d019e090c09e80c1000e1c5c0958003005e541c12a8007027a030438b812b0006013c182402f80260f12014c0030139009e06c819e800f033c003401d819e0a7200bcbd123262b42007cca3194231643608c6c800709cc00180450012005c0148771057a0114014877101ee))) (q (ReplayFast.packedGroup 5 0x64c203801f04de003403981891092005200fc0d102f609ba00dc00900a20066064802b002e002400c814907e643542e98256803304f400040178326002409e807f000204d403181be8027032400181810092005a002c011000a499c00c9274800b0a64011926c8003002407980070006004c002802d003e000424b80030bae006c0128b6723b90096002802d0002007c24b92d31682462c140922c80370014016801f0012000424b92d30036009200fc027000a00b40008031003e043494a906700c2149c28488ef27e600a42db85d7090a1bf495c403180022db4008402d800617540094001801248e400292e916820004016927922e20a048f2402d801200149748b4100020a3491c401f8012080c00289bf000618bc11b809b01f6173406c84070bae007c24b92d3004a076c00d93e32189007e0048203000a26fc001862f046e026c4d980fb0b9a036420385d7243a007c0ed801b27c642fa00fc005255e2d048bd801f22e20a048ea402588b20ab42698005003e125c5a09171245a4774140918a803f49c424b9264800b007c002802500de2f0c00481530efd009600180130006002400280250302081401e802d0062077c20340318192000c0e28033218900b60c08003005a001401281df080e07140e780308067388c4314031819200240198069006a125c8658041006100d643190be806700240a3803f002200c424b852720cd00c60c0803d001208140648003219649e4711809e805b001400f80278012009c0c0820503be26ca013c0030025007e0168005801e009c0238f831f1e00143828193088a00ec8c84005808e3e3c7c18033003e3de4acb80471f1e00cc7c1801f1ef20d7c0238f8f000a1d8c7cb8f83006a3be2002c0471f1e00cc7c1801f1ef200c47b4800509de00e486a812102922cc201cc027008e3e3c0198f83003e3de42e987ae803f11e400f8445040a4642019c0471f1e009c6dc8f83019600e42228f790dce00cc00f85cb0302196427183808073009c0658044806700e400f8181040a118c01985e8808f000c0438304808b0bf407840358a520042013c00f056a0dcc013803525d212a47c74035856a0dcc97d8027ab2e060410280e901964642012c025001e4472012c027222a00948928035004e4454714884303723c3424f9118806b009c88a8535006a449437380472232127424f91211e1a500c1028044808f449401a8027222a14d401cd3952b2e00341028bd4806b009c88a80258a6a00940794027804e449422c8535094a035c0a98f0c804f00d47869125007212ec88c8027225643ec0a687632251009e02d802709d202c409990fa8073) (q (ReplayFast.packedGroup 3 0x407c8005226606241c7840704de0aac05380dd118500160648019003600340058139000a00ec00986650fe6000c2ef80010ede0054008803f16ce1da402680f90012007c8fb80aa803f006400d800d001604e40008011000600fc5b38769002e002401b802f0169005600181891bd24e12002c00101f21da40018009078e298c002400b81920064006800101f21dbc00185df0076004c33287f3002e00240a3806504c614740348043036a101c15588c304de0d3c958800b09e63fb2006c01b0032005c004800d0ed202fa006c009002e006c05f80c9003200ec00986650036002400b87f3034a0524008800301f2) (ReplayFast.packedGroup 1 0x10800101f2110c00180070b6a080401587c7204d0006000800f00060072000c0070192006401d80170026000c33287f3001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39706 : (runProg 6 (evenMask 217) (s39706,get4 s39706 0) p39706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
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
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h79 h80 h88 h103 h120 h124 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39706 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3254 127),Z7013,(R u1 Z4 1)⟩,⟨(R Z613 u80 80),Z4172,(R Z7635 u88 88),(R Z613 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5066 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2253,Z6194,Z2253,Z2253⟩⟩,⟨⟨(R u20 Z149 20),Z3501,Z7165,(R u20 Z149 20)⟩,⟨(R u20 Z990 20),Z4422,(R Z7720 u52 52),(R u20 Z990 20)⟩,⟨Z1788,(R (R Z5237 u15 15) u79 79),Z1788,Z1788⟩,⟨(R u109 Z2364 109),Z6522,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z347 u79 79),Z3715,Z7345,(R Z347 u79 79)⟩,⟨(R u20 Z1202 20),Z4733,(R Z7826 u64 64),(R u20 Z1202 20)⟩,⟨Z1950,(R Z5482 u103 103),Z1950,Z1950⟩,⟨(R u113 Z2602 113),Z6759,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z496,Z4004,(R Z7533 u52 52),Z496⟩,⟨Z1404,Z4896,Z1404,Z1404⟩,⟨Z2151,(R Z5791 u103 103),Z2151,Z2151⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6860,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u120 Z3310 120),Z7084,(R u65 Z29 65)⟩,⟨(R Z721 u80 80),(R (R Z4214 u15 15) u79 79),(R Z7653 u88 88),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),Z5133,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2279,(R Z6270 u52 52),Z2279,Z2279⟩⟩,⟨⟨(R Z192 u84 84),Z3564,(R Z7228 u88 88),(R Z192 u84 84)⟩,⟨(R u93 Z1076 93),Z4493,(R Z7748 u52 52),(R u93 Z1076 93)⟩,⟨Z1827,(R (R Z5259 u15 15) u79 79),Z1827,Z1827⟩,⟨Z2475,Z6586,Z2475,Z2475⟩⟩,⟨⟨Z363,Z3762,(R Z7382 u64 64),Z363⟩,⟨(R u93 Z1287 93),(R Z4760 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,(R Z5560 u103 103),Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R Z6805 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z4050,Z7549,Z512⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z4928 u15 15) u79 79),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2178,Z5974,Z2178,Z2178⟩,⟨Z2979,Z6892,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,(R Z7106 u64 64),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4246 u15 15) u79 79),(R Z7670 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5165 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u45 Z2306 45),Z6394,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z268,Z3620,(R Z7259 u52 52),Z268⟩,⟨Z1121,Z4556,Z7773,Z1121⟩,⟨Z1855,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1855,Z1855⟩,⟨(R u113 Z2510 113),(R Z6654 u52 52),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3830,Z7499,(R (R Z400 u80 80) u88 88)⟩,⟨Z1341,Z4803,Z1341,Z1341⟩,⟨Z2039,Z5632,Z2039,Z2039⟩,⟨(R u120 Z2773 120),(R (R Z6823 u52 52) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z564 u79 79),Z4094,(R (R Z7572 u52 52) u88 88),(R Z564 u79 79)⟩,⟨(R Z1462 u124 124),Z4980,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2210,Z6046,Z2210,Z2210⟩,⟨Z3041,Z6956,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3413,Z7130,(R u1 Z101 1)⟩,⟨(R Z932 u84 84),Z4350,Z7694,(R Z932 u84 84)⟩,⟨Z1735,(R (R Z5215 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u45 Z2332 45),(R Z6458 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z291,Z3672,Z7311,Z291⟩,⟨Z1158,Z4604,(R Z7802 u64 64),Z1158⟩,⟨(R u45 Z1873 45),Z5436,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2532 49),Z6723,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z460,Z3881,Z7515,Z460⟩,⟨Z1360,(R Z4851 u103 103),Z1360,Z1360⟩,⟨(R u120 Z2073 120),Z5720,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u127 Z2831 127),Z6843,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z580,Z4144,Z7607,Z580⟩,⟨(R u93 Z1487 93),Z5022,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2237,Z6114,Z2237,Z2237⟩,⟨Z3158,(R Z6986 u52 52),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 (R Z3260 u125 125) 127),(R Z7021 u64 64),(R u1 Z15 1)⟩,⟨(R Z617 u80 80),(R (R Z4195 u15 15) u79 79),(R Z7639 u88 88),(R Z617 u80 80)⟩,⟨(R u93 Z1528 93),Z5093,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2257,(R Z6210 u52 52),Z2257,Z2257⟩⟩,⟨⟨Z163,Z3509,Z7177,Z163⟩,⟨(R u20 Z995 20),Z4435,Z7733,(R u20 Z995 20)⟩,⟨Z1800,(R (R Z5241 u15 15) u79 79),Z1800,Z1800⟩,⟨(R u45 Z2393 45),Z6534,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3725,Z7350,(R (R Z351 u79 79) u103 103)⟩,⟨(R u20 Z1207 20),Z4740,(R (R Z7841 u52 52) u64 64),(R u20 Z1207 20)⟩,⟨Z1957,Z5494,Z1957,Z1957⟩,⟨(R u113 Z2612 113),Z6774,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z500,Z4015,Z7537,Z500⟩,⟨Z1409,Z4910,Z1409,Z1409⟩,⟨Z2158,(R Z5817 u103 103),Z2158,Z2158⟩,⟨(R u113 Z2927 113),Z6866,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3320,Z7088,(R u65 Z34 65)⟩,⟨(R u16 Z790 16),(R (R Z4219 u15 15) u79 79),(R Z7657 u88 88),(R u16 Z790 16)⟩,⟨(R u93 Z1590 93),Z5142,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2289 u124 124),(R Z6290 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3570,(R (R Z7237 u64 64) u88 88),(R u65 Z226 65)⟩,⟨Z1091,Z4519,(R Z7754 u52 52),Z1091⟩,⟨Z1836,(R (R Z5263 u15 15) u79 79),Z1836,Z1836⟩,⟨(R Z2484 u80 80),(R Z6606 u52 52),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u16 Z367 16),Z3767,(R Z7391 u64 64),(R u16 Z367 16)⟩,⟨Z1304,(R (R Z4771 u15 15) u79 79),Z1304,Z1304⟩,⟨Z1987,Z5579,Z1987,Z1987⟩,⟨Z2734,Z6809,Z2734,Z2734⟩⟩,⟨⟨Z536,(R (R Z4055 u15 15) u79 79),(R Z7553 u52 52),Z536⟩,⟨(R u20 Z1427 20),(R (R Z4932 u15 15) u79 79),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2182,Z5990,Z2182,Z2182⟩,⟨Z2991,Z6896,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3376,(R Z7111 u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4316,(R (R Z7675 u52 52) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5172,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2315 109),Z6410,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z275,Z3637,Z7267,Z275⟩,⟨Z1138,Z4563,Z7779,Z1138⟩,⟨Z1859,(R (R Z5292 u15 15) u79 79),Z1859,Z1859⟩,⟨(R u113 Z2514 113),(R (R Z6670 u52 52) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3861,(R Z7503 u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1347,Z4815,Z1347,Z1347⟩,⟨(R Z2051 u56 56),Z5658,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2778,Z6829,Z2778,Z2778⟩⟩,⟨⟨Z568,Z4102,Z7583,Z568⟩,⟨(R u29 Z1470 29),Z4985,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2217,Z6062,Z2217,Z2217⟩,⟨(R Z3049 u124 124),(R Z6965 u52 52),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3427,Z7137,(R u65 Z115 65)⟩,⟨(R u20 Z941 20),Z4370,Z7698,(R u20 Z941 20)⟩,⟨Z1753,(R (R Z5222 u15 15) u79 79),Z1753,Z1753⟩,⟨(R u45 Z2336 45),(R Z6474 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z296,Z3679,Z7316,Z296⟩,⟨Z1172,(R Z4643 u103 103),(R (R Z7807 u52 52) u64 64),Z1172⟩,⟨Z1924,Z5449,Z1924,Z1924⟩,⟨(R u113 Z2552 113),(R Z6730 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z472,Z3978,Z7519,Z472⟩,⟨Z1381,(R Z4860 u103 103),Z1381,Z1381⟩,⟨(R Z2078 u103 103),Z5733,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2871 120),(R Z6847 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z585,Z4152,Z7614,Z585⟩,⟨(R u93 Z1493 93),Z5036,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2241,Z6130,Z2241,Z2241⟩,⟨(R Z3182 u64 64),Z6994,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3293 127),Z7029,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4200 u15 15) u79 79),(R Z7644 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),Z5106,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u60 Z2262 60),Z6238,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z178,Z3528,Z7206,Z178⟩,⟨(R u20 Z1003 20),Z4443,Z7738,(R u20 Z1003 20)⟩,⟨Z1815,(R (R Z5248 u15 15) u79 79),Z1815,Z1815⟩,⟨Z2435,Z6550,Z2435,Z2435⟩⟩,⟨⟨(R u16 Z355 16),Z3735,(R Z7356 u52 52),(R u16 Z355 16)⟩,⟨Z1215,Z4745,(R Z7848 u64 64),Z1215⟩,⟨Z1966,Z5527,Z1966,Z1966⟩,⟨(R u113 Z2616 113),(R Z6794 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z504,Z4023,Z7541,Z504⟩,⟨Z1413,Z4915,Z1413,Z1413⟩,⟨Z2164,Z5838,Z2164,Z2164⟩,⟨(R Z2942 u125 125),Z6874,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3333,Z7092,(R u1 Z38 1)⟩,⟨(R u16 Z794 16),(R (R (R Z4224 u15 15) u79 79) u103 103),(R Z7662 u88 88),(R u16 Z794 16)⟩,⟨(R u16 Z1614 16),Z5151,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2293 u124 124),Z6362,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z244,Z3593,(R Z7242 u52 52),Z244⟩,⟨Z1108,Z4528,Z7760,Z1108⟩,⟨Z1847,(R (R Z5270 u15 15) u79 79),Z1847,Z1847⟩,⟨(R u49 Z2490 49),Z6622,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3811,Z7491,(R u16 Z371 16)⟩,⟨Z1327,(R (R Z4775 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2001,Z5599,Z2001,Z2001⟩,⟨(R Z2755 u56 56),Z6813,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z546,Z4072,Z7559,Z546⟩,⟨(R u60 Z1432 60),(R Z4958 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2186,(R Z6006 u52 52),Z2186,Z2186⟩,⟨(R Z2995 u124 124),Z6925,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,(R (R Z7117 u64 64) u88 88),(R u65 Z71 65)⟩,⟨(R u20 Z896 20),Z4333,(R Z7680 u88 88),(R u20 Z896 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5181,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2321 109),(R Z6426 u52 52),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z282,Z3644,(R Z7278 u52 52),Z282⟩,⟨(R Z1143 u88 88),(R Z4590 u103 103),(R Z7785 u52 52),(R Z1143 u88 88)⟩,⟨Z1863,(R (R Z5301 u15 15) u79 79),Z1863,Z1863⟩,⟨(R u113 Z2518 113),Z6690,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3868,(R Z7507 u88 88),(R u1 Z420 1)⟩,⟨Z1352,Z4821,Z1352,Z1352⟩,⟨(R Z2055 u56 56),Z5700,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z2810 u56 56),Z6834,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4122 u15 15) u79 79),Z7594,(R u16 Z572 16)⟩,⟨(R u29 Z1474 29),(R Z5004 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2222,(R Z6078 u52 52),Z2222,Z2222⟩,⟨(R u60 Z3068 60),(R Z6973 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3456,Z7145,(R u65 Z125 65)⟩,⟨Z980,Z4388,(R Z7704 u64 64),Z980⟩,⟨Z1760,(R (R Z5226 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u109 Z2356 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z300,Z3690,Z7325,Z300⟩,⟨Z1192,Z4655,(R Z7814 u64 64),Z1192⟩,⟨Z1937,(R Z5465 u103 103),Z1937,Z1937⟩,⟨(R u113 Z2556 113),Z6740,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z483,(R (R Z3983 u15 15) u79 79),Z7523,Z483⟩,⟨Z1392,(R Z4868 u103 103),Z1392,Z1392⟩,⟨(R u109 Z2115 109),(R Z5753 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2878 120),Z6851,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z599,(R Z4158 u103 103),(R Z7620 u52 52),Z599⟩,⟨Z1500,(R (R Z5058 u15 15) u79 79),Z1500,Z1500⟩,⟨(R u60 Z2245 60),(R Z6146 u52 52),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3205 u125 125),Z7001,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3300 127),Z7057,(R u65 Z25 65)⟩,⟨Z714,(R (R Z4208 u15 15) u79 79),(R Z7649 u88 88),Z714⟩,⟨(R u93 Z1536 93),Z5118,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2272,Z6254,Z2272,Z2272⟩⟩,⟨⟨(R Z188 u84 84),Z3534,Z7217,(R Z188 u84 84)⟩,⟨(R (R u20 Z1014 20) u52 52),Z4463,(R Z7742 u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨Z1820,(R (R Z5252 u15 15) u79 79),Z1820,Z1820⟩,⟨Z2467,(R Z6566 u64 64),Z2467,Z2467⟩⟩,⟨⟨Z359,Z3758,(R Z7369 u64 64),Z359⟩,⟨(R u29 Z1255 29),Z4754,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R Z5543 u103 103),Z1971,Z1971⟩,⟨(R (R Z2678 u84 84) u124 124),Z6798,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z508,Z4031,(R Z7545 u64 64),Z508⟩,⟨(R u60 Z1417 60),(R (R Z4924 u15 15) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2173,Z5954,Z2173,Z2173⟩,⟨(R u60 Z2959 60),(R Z6882 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,Z7098,(R u1 Z42 1)⟩,⟨(R u16 (R Z798 u15 15) 16),(R (R Z4232 u15 15) u79 79),(R (R Z7666 u64 64) u88 88),(R u16 (R Z798 u15 15) 16)⟩,⟨Z1645,Z5158,Z1645,Z1645⟩,⟨(R u45 Z2299 45),(R Z6378 u52 52),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z261,Z3616,Z7248,Z261⟩,⟨Z1117,Z4546,(R Z7768 u64 64),Z1117⟩,⟨Z1851,(R (R Z5278 u15 15) u79 79),Z1851,Z1851⟩,⟨(R u113 Z2506 113),(R Z6630 u52 52),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z380,Z3821,(R Z7495 u52 52),Z380⟩,⟨Z1331,(R (R Z4779 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2032,Z5608,Z2032,Z2032⟩,⟨(R u120 Z2764 120),(R Z6819 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z560 u79 79),Z4083,(R Z7568 u88 88),(R Z560 u79 79)⟩,⟨Z1445,(R Z4971 u103 103),Z1445,Z1445⟩,⟨Z2197,(R Z6026 u64 64),Z2197,Z2197⟩,⟨(R u60 Z3007 60),Z6950,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3392,Z7124,(R u1 Z91 1)⟩,⟨Z928,(R Z4338 u103 103),Z7688,Z928⟩,⟨Z1712,(R (R Z5211 u15 15) u79 79),Z1712,Z1712⟩,⟨(R (R u109 Z2328 109) u125 125),Z6442,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z287,Z3651,Z7307,Z287⟩,⟨(R Z1147 u88 88),Z4595,(R Z7795 u64 64),(R Z1147 u88 88)⟩,⟨Z1867,Z5422,Z1867,Z1867⟩,⟨(R u49 Z2527 49),Z6715,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R (R Z7511 u64 64) u88 88),(R u65 Z446 65)⟩,⟨Z1356,Z4833,Z1356,Z1356⟩,⟨Z2069,Z5712,Z2069,Z2069⟩,⟨(R u127 (R u120 Z2818 120) 127),Z6839,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u16 Z576 16),Z4131,(R Z7599 u52 52),(R u16 Z576 16)⟩,⟨(R u29 Z1483 29),(R Z5013 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2229,(R Z6097 u64 64),Z2229,Z2229⟩,⟨(R u60 (R Z3076 u52 52) 60),(R Z6977 u88 88),(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3472,(R Z7151 u64 64),(R u65 Z129 65)⟩,⟨(R Z984 u84 84),Z4396,(R Z7711 u64 64),(R Z984 u84 84)⟩,⟨Z1765,(R (R Z5230 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u109 Z2360 109),(R Z6510 u52 52),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z323,Z3708,(R Z7340 u88 88),Z323⟩,⟨(R Z1196 u88 88),Z4676,(R Z7821 u52 52),(R Z1196 u88 88)⟩,⟨Z1946,Z5474,Z1946,Z1946⟩,⟨Z2575,(R Z6747 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z489,Z3992,Z7528,Z489⟩,⟨Z1396,(R Z4877 u103 103),Z1396,Z1396⟩,⟨(R u109 Z2128 109),(R Z5763 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6855 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z606,Z4163,(R Z7629 u64 64),Z606⟩,⟨(R u29 Z1504 29),(R (R Z5062 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2249,Z6178,Z2249,Z2249⟩,⟨(R Z3209 u125 125),Z7009,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3255 127),(R Z7016 u52 52),(R u1 Z5 1)⟩,⟨(R Z614 u80 80),Z4183,(R Z7636 u88 88),(R Z614 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5067 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2254 60),Z6198,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z159,Z3503,(R Z7169 u64 64),Z159⟩,⟨(R u20 Z991 20),Z4426,Z7725,(R u20 Z991 20)⟩,⟨Z1789,(R (R Z5238 u15 15) u79 79),Z1789,Z1789⟩,⟨(R u109 Z2365 109),(R Z6529 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3716,Z7346,(R (R Z348 u79 79) u103 103)⟩,⟨Z1203,(R (R Z4734 u15 15) u79 79),(R Z7831 u64 64),Z1203⟩,⟨Z1951,(R Z5483 u103 103),Z1951,Z1951⟩,⟨(R u113 Z2603 113),Z6761,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z497,Z4006,Z7534,Z497⟩,⟨Z1406,(R (R Z4904 u15 15) u79 79),Z1406,Z1406⟩,⟨Z2152,Z5797,Z2152,Z2152⟩,⟨Z2893,(R Z6862 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,Z7085,(R u65 Z30 65)⟩,⟨Z722,(R (R Z4215 u15 15) u79 79),(R (R Z7654 u52 52) u88 88),Z722⟩,⟨(R u93 Z1580 93),Z5139,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2281,Z6274,Z2281,Z2281⟩⟩,⟨⟨(R Z193 u84 84),Z3566,(R Z7229 u88 88),(R Z193 u84 84)⟩,⟨(R u93 Z1077 93),Z4514,Z7749,(R u93 Z1077 93)⟩,⟨Z1829,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1829,Z1829⟩,⟨Z2478,Z6590,Z2478,Z2478⟩⟩,⟨⟨(R u16 Z364 16),Z3763,(R Z7386 u52 52),(R u16 Z364 16)⟩,⟨(R u93 Z1292 93),Z4763,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R Z5561 u103 103),Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R Z6806 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z522,Z4051,Z7550,Z522⟩,⟨(R u60 Z1423 60),(R (R (R Z4929 u15 15) u79 79) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2179,Z5978,Z2179,Z2179⟩,⟨Z2982,Z6893,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,(R Z7107 u88 88),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4247 u15 15) u79 79),(R Z7671 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5166 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u45 Z2312 45),(R Z6398 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z269,Z3632,Z7260,Z269⟩,⟨Z1127,(R Z4557 u103 103),(R Z7775 u64 64),Z1127⟩,⟨Z1856,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1856,Z1856⟩,⟨(R u113 Z2511 113),(R Z6658 u52 52),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3854,(R Z7500 u64 64),(R Z401 u80 80)⟩,⟨Z1343,Z4804,Z1343,Z1343⟩,⟨Z2041,Z5633,Z2041,Z2041⟩,⟨(R u120 Z2774 120),(R Z6824 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z565,Z4095,(R Z7575 u88 88),Z565⟩,⟨(R (R Z1463 u84 84) u124 124),Z4982,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2211,Z6050,Z2211,Z2211⟩,⟨(R u127 Z3042 127),(R Z6958 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,(R Z7131 u52 52),(R u1 Z102 1)⟩,⟨(R Z933 u84 84),Z4351,Z7695,(R Z933 u84 84)⟩,⟨Z1736,(R (R Z5216 u15 15) u79 79),Z1736,Z1736⟩,⟨(R u45 Z2333 45),(R Z6462 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z293,Z3674,Z7312,Z293⟩,⟨Z1167,Z4615,(R Z7803 u52 52),Z1167⟩,⟨(R u109 Z1905 109),Z5437,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2549 113),Z6724,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z462,Z3902,(R Z7516 u52 52),Z462⟩,⟨Z1368,Z4852,Z1368,Z1368⟩,⟨Z2074,Z5723,Z2074,Z2074⟩,⟨(R u120 Z2867 120),Z6844,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u16 Z582 16),Z4146,Z7608,(R u16 Z582 16)⟩,⟨(R u93 Z1489 93),(R Z5029 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2238,Z6118,Z2238,Z2238⟩,⟨(R Z3179 u64 64),Z6987,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R Z3261 u125 125) 127),(R (R Z7026 u52 52) u64 64),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4196 u15 15) u79 79),(R Z7640 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),Z5096,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u60 Z2258 60),Z6214,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z172,Z3512,Z7183,Z172⟩,⟨(R u20 Z997 20),(R Z4439 u103 103),Z7734,(R u20 Z997 20)⟩,⟨(R Z1812 u103 103),(R (R Z5242 u15 15) u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2409 109),Z6538,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3729,(R Z7352 u64 64),(R (R Z352 u79 79) u103 103)⟩,⟨Z1209,Z4742,(R (R Z7842 u52 52) u64 64),Z1209⟩,⟨Z1960,Z5497,Z1960,Z1960⟩,⟨(R u113 Z2613 113),Z6775,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z501,Z4016,(R Z7538 u64 64),Z501⟩,⟨Z1410,Z4911,Z1410,Z1410⟩,⟨Z2159,(R Z5823 u103 103),Z2159,Z2159⟩,⟨(R u113 Z2928 113),(R Z6868 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z35,Z3321,(R Z7089 u52 52),Z35⟩,⟨(R u16 Z791 16),(R (R Z4220 u15 15) u79 79),(R Z7658 u88 88),(R u16 Z791 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5143,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2290,Z6350,Z2290,Z2290⟩⟩,⟨⟨(R u65 Z227 65),Z3572,Z7238,(R u65 Z227 65)⟩,⟨Z1095,Z4520,(R Z7756 u52 52),Z1095⟩,⟨(R Z1839 u52 52),(R (R Z5266 u15 15) u79 79),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2485 u80 80),Z6610,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u16 Z368 16),Z3769,(R Z7394 u64 64),(R u16 Z368 16)⟩,⟨Z1307,(R (R Z4772 u15 15) u79 79),Z1307,Z1307⟩,⟨Z1996,Z5587,Z1996,Z1996⟩,⟨Z2743,Z6810,Z2743,Z2743⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4056 u15 15) u79 79),(R Z7554 u52 52),(R Z537 u15 15)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z4935 u15 15) u79 79),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2183,Z5994,Z2183,Z2183⟩,⟨Z2992,Z6901,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3378,(R (R Z7112 u52 52) u88 88),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4318,(R (R Z7676 u52 52) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5173,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2317 109),Z6414,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z276,Z3639,(R Z7271 u64 64),Z276⟩,⟨Z1139,Z4567,(R Z7781 u64 64),Z1139⟩,⟨Z1860,(R (R Z5293 u15 15) u79 79),Z1860,Z1860⟩,⟨(R u113 Z2515 113),Z6674,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3863,(R Z7504 u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1348,Z4817,Z1348,Z1348⟩,⟨Z2052,Z5675,Z2052,Z2052⟩,⟨Z2780,Z6830,Z2780,Z2780⟩⟩,⟨⟨Z569,Z4114,Z7585,Z569⟩,⟨(R u29 Z1471 29),Z4986,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2218,Z6066,Z2218,Z2218⟩,⟨(R u60 Z3055 60),Z6966,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,Z7138,(R u65 Z116 65)⟩,⟨(R u20 Z943 20),Z4378,(R Z7699 u52 52),(R u20 Z943 20)⟩,⟨Z1755,(R (R Z5223 u15 15) u79 79),Z1755,Z1755⟩,⟨(R u45 Z2337 45),(R Z6478 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z297,Z3680,Z7317,Z297⟩,⟨Z1186,(R Z4644 u103 103),Z7809,Z1186⟩,⟨Z1925,Z5458,Z1925,Z1925⟩,⟨(R u113 Z2553 113),(R Z6736 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z475,Z3979,Z7520,Z475⟩,⟨Z1382,Z4861,Z1382,Z1382⟩,⟨Z2083,Z5736,Z2083,Z2083⟩,⟨(R u120 Z2872 120),Z6848,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z589,Z4154,Z7615,Z589⟩,⟨(R u93 Z1494 93),Z5037,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2242,Z6134,Z2242,Z2242⟩,⟨Z3183,(R Z6995 u52 52),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3294 127),(R Z7030 u64 64),(R u65 Z22 65)⟩,⟨Z671,(R (R Z4202 u15 15) u79 79),(R Z7645 u88 88),Z671⟩,⟨(R u93 Z1533 93),Z5110,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2264,Z6242,Z2264,Z2264⟩⟩,⟨⟨Z180,Z3530,Z7207,Z180⟩,⟨(R u20 Z1006 20),Z4450,Z7739,(R u20 Z1006 20)⟩,⟨(R Z1817 u103 103),(R (R Z5249 u15 15) u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u16 Z2453 16),Z6554,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z356,Z3737,Z7357,Z356⟩,⟨(R u20 Z1218 20),Z4746,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1967,(R Z5534 u103 103),Z1967,Z1967⟩,⟨(R u113 Z2617 113),Z6795,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z505,Z4024,Z7542,Z505⟩,⟨Z1414,Z4916,Z1414,Z1414⟩,⟨Z2166,Z5841,Z2166,Z2166⟩,⟨Z2946,Z6876,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3335,Z7093,(R u1 Z39 1)⟩,⟨(R u16 Z795 16),(R (R Z4227 u15 15) u79 79),(R Z7663 u88 88),(R u16 Z795 16)⟩,⟨(R u16 Z1623 16),Z5152,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2294 u124 124),Z6366,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z247,Z3613,Z7243,Z247⟩,⟨Z1111,Z4532,Z7761,Z1111⟩,⟨Z1848,(R (R Z5271 u15 15) u79 79),Z1848,Z1848⟩,⟨(R u49 Z2494 49),(R Z6625 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z372,Z3816,Z7492,Z372⟩,⟨Z1328,(R (R (R Z4776 u15 15) u79 79) u103 103),Z1328,Z1328⟩,⟨Z2002,Z5601,Z2002,Z2002⟩,⟨(R Z2757 u56 56),Z6815,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z547,Z4076,(R Z7565 u64 64),Z547⟩,⟨(R u60 (R u20 Z1433 20) 60),Z4959,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2187,Z6010,Z2187,Z2187⟩,⟨(R Z2996 u124 124),(R Z6947 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3386,Z7119,Z87⟩,⟨Z908,Z4334,(R (R Z7684 u64 64) u88 88),Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5185,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2322 109),Z6430,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z284,Z3645,(R Z7280 u52 52),Z284⟩,⟨(R Z1144 u88 88),(R Z4591 u103 103),(R (R Z7786 u52 52) u64 64),(R Z1144 u88 88)⟩,⟨Z1864,(R (R Z5305 u15 15) u79 79),Z1864,Z1864⟩,⟨(R u113 Z2519 113),(R Z6698 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R Z7508 u88 88),(R u65 Z434 65)⟩,⟨Z1353,Z4827,Z1353,Z1353⟩,⟨(R Z2056 u56 56),(R Z5709 u103 103),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z2812 u56 56) u63 63),Z6835,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z573,(R (R Z4123 u15 15) u79 79),Z7595,Z573⟩,⟨(R u29 Z1475 29),Z5005,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2223,Z6082,Z2223,Z2223⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z6974 u88 88),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3458,(R Z7146 u52 52),(R u65 Z126 65)⟩,⟨Z981,(R Z4390 u103 103),(R Z7706 u52 52),Z981⟩,⟨Z1761,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1761,Z1761⟩,⟨(R u109 Z2357 109),Z6494,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z310,Z3691,(R Z7332 u88 88),Z310⟩,⟨Z1193,Z4656,(R Z7816 u64 64),Z1193⟩,⟨Z1940,Z5467,Z1940,Z1940⟩,⟨(R u113 Z2557 113),Z6741,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z485,(R (R Z3984 u15 15) u79 79),Z7524,Z485⟩,⟨Z1393,Z4869,Z1393,Z1393⟩,⟨(R u109 Z2116 109),Z5754,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2880 120),Z6852,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z600,(R Z4159 u103 103),(R Z7621 u52 52),Z600⟩,⟨(R u29 Z1501 29),(R (R Z5059 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2246,Z6150,Z2246,Z2246⟩,⟨(R Z3206 u125 125),Z7002,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z3304 120),Z7060,(R u65 Z26 65)⟩,⟨(R Z718 u80 80),(R (R Z4210 u15 15) u79 79),(R Z7650 u88 88),(R Z718 u80 80)⟩,⟨Z1552,Z5122,Z1552,Z1552⟩,⟨Z2273,Z6258,Z2273,Z2273⟩⟩,⟨⟨Z189,Z3536,Z7219,Z189⟩,⟨(R (R u20 Z1015 20) u52 52),Z4470,Z7743,(R (R u20 Z1015 20) u52 52)⟩,⟨Z1822,(R (R Z5253 u15 15) u79 79),Z1822,Z1822⟩,⟨Z2469,Z6570,Z2469,Z2469⟩⟩,⟨⟨Z360,Z3759,Z7372,Z360⟩,⟨Z1278,Z4755,Z1278,Z1278⟩,⟨Z1972,Z5552,Z1972,Z1972⟩,⟨(R u49 Z2682 49),Z6799,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z509,Z4042,(R Z7546 u52 52),Z509⟩,⟨(R u20 Z1418 20),(R (R Z4925 u15 15) u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2175,Z5958,Z2175,Z2175⟩,⟨(R u60 Z2962 60),Z6887,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,Z7099,(R u1 Z44 1)⟩,⟨(R u16 (R Z799 u15 15) 16),(R (R Z4234 u15 15) u79 79),(R (R Z7667 u52 52) u88 88),(R u16 (R Z799 u15 15) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5159,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2301 45),Z6382,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z262,Z3617,Z7250,Z262⟩,⟨Z1118,Z4548,Z7769,Z1118⟩,⟨Z1852,(R (R Z5279 u15 15) u79 79),Z1852,Z1852⟩,⟨(R u113 Z2507 113),Z6634,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z383,Z3823,Z7496,Z383⟩,⟨Z1333,(R (R Z4782 u15 15) u79 79),Z1333,Z1333⟩,⟨Z2034,Z5618,Z2034,Z2034⟩,⟨Z2769,(R Z6820 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z561 u79 79),Z4087,(R Z7569 u88 88),(R Z561 u79 79)⟩,⟨Z1451,Z4973,Z1451,Z1451⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨(R u60 Z3009 60),Z6951,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3393,Z7125,(R u1 Z92 1)⟩,⟨Z929,(R Z4339 u103 103),Z7689,Z929⟩,⟨Z1723,(R (R Z5212 u15 15) u79 79),Z1723,Z1723⟩,⟨Z2329,(R Z6447 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z288,Z3653,(R Z7308 u88 88),Z288⟩,⟨Z1148,Z4599,(R Z7797 u52 52),Z1148⟩,⟨Z1868,(R Z5423 u103 103),Z1868,Z1868⟩,⟨(R u49 Z2528 49),(R Z6719 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3877,Z7512,(R u65 Z447 65)⟩,⟨Z1357,Z4836,Z1357,Z1357⟩,⟨(R u120 Z2070 120),(R Z5717 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2820 120),Z6840,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z577 16),Z4134,Z7601,(R u16 Z577 16)⟩,⟨(R u93 Z1484 93),Z5014,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2232,(R Z6099 u64 64),Z2232,Z2232⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z6979 u88 88),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R Z7152 u52 52),(R u65 Z130 65)⟩,⟨(R Z985 u84 84),Z4402,(R Z7712 u52 52),(R Z985 u84 84)⟩,⟨Z1770,(R (R Z5233 u15 15) u79 79),Z1770,Z1770⟩,⟨(R u109 Z2361 109),Z6514,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z325 u15 15),Z3710,(R (R Z7342 u64 64) u88 88),(R Z325 u15 15)⟩,⟨(R Z1197 u88 88),Z4687,(R (R Z7822 u52 52) u64 64),(R Z1197 u88 88)⟩,⟨Z1947,Z5475,Z1947,Z1947⟩,⟨(R u49 Z2587 49),Z6748,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z491,Z3998,(R Z7530 u64 64),Z491⟩,⟨Z1400,Z4884,Z1400,Z1400⟩,⟨Z2133,Z5769,Z2133,Z2133⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6856,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z607,Z4164,(R Z7631 u64 64),Z607⟩,⟨(R u29 Z1505 29),(R (R Z5063 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2250 60),Z6182,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u127 Z3242 127),(R Z7010 u52 52),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R Z3258 u125 125) 127),Z7017,(R u1 Z8 1)⟩,⟨Z615,Z4184,(R (R Z7637 u52 52) u88 88),Z615⟩,⟨(R u29 Z1510 29),(R (R Z5068 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2255,Z6202,Z2255,Z2255⟩⟩,⟨⟨(R u20 Z160 20),Z3505,(R Z7171 u64 64),(R u20 Z160 20)⟩,⟨(R u20 Z992 20),Z4428,Z7727,(R u20 Z992 20)⟩,⟨Z1791,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1791,Z1791⟩,⟨(R u45 Z2383 45),(R Z6530 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3718,Z7348,(R Z349 u103 103)⟩,⟨Z1204,Z4736,(R Z7835 u52 52),Z1204⟩,⟨Z1954,Z5488,Z1954,Z1954⟩,⟨(R u113 Z2604 113),Z6768,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z498,Z4007,Z7535,Z498⟩,⟨Z1407,Z4906,Z1407,Z1407⟩,⟨Z2156,Z5800,Z2156,Z2156⟩,⟨(R u49 Z2895 49),(R Z6863 u52 52),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,Z7086,(R u65 Z31 65)⟩,⟨(R u16 Z788 16),(R (R Z4216 u15 15) u79 79),(R Z7655 u88 88),(R u16 Z788 16)⟩,⟨(R u93 Z1581 93),(R Z5140 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2283,Z6278,Z2283,Z2283⟩⟩,⟨⟨(R u1 Z195 1),Z3568,(R Z7230 u88 88),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),Z4516,Z7751,(R u93 Z1082 93)⟩,⟨Z1831,(R (R Z5261 u15 15) u79 79),Z1831,Z1831⟩,⟨Z2482,(R Z6597 u64 64),Z2482,Z2482⟩⟩,⟨⟨Z365,Z3764,(R (R Z7387 u52 52) u64 64),Z365⟩,⟨(R u93 Z1293 93),(R (R Z4769 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1983,Z5567,Z1983,Z1983⟩,⟨(R u113 Z2720 113),Z6807,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z533 u15 15),Z4052,(R Z7551 u64 64),(R Z533 u15 15)⟩,⟨(R u20 Z1424 20),(R (R Z4930 u15 15) u79 79),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2180,(R Z5982 u88 88),Z2180,Z2180⟩,⟨Z2989,Z6894,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,(R Z7109 u88 88),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4248 u15 15) u79 79),(R (R Z7672 u64 64) u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5167 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2313 109),(R Z6402 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z270,Z3633,(R Z7264 u64 64),Z270⟩,⟨Z1128,(R Z4559 u103 103),(R Z7776 u52 52),Z1128⟩,⟨Z1857,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1857,Z1857⟩,⟨(R u113 Z2512 113),(R Z6662 u52 52),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3859,(R Z7501 u88 88),(R Z402 u88 88)⟩,⟨Z1345,(R Z4805 u103 103),Z1345,Z1345⟩,⟨Z2043,Z5638,Z2043,Z2043⟩,⟨(R u120 Z2775 120),(R Z6826 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u16 Z566 16),Z4096,(R (R Z7577 u64 64) u88 88),(R u16 Z566 16)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z4983 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2212,(R Z6054 u88 88),Z2212,Z2212⟩,⟨(R u127 Z3043 127),(R Z6959 u88 88),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3422,Z7133,(R u1 Z103 1)⟩,⟨Z934,Z4352,(R Z7696 u64 64),Z934⟩,⟨Z1737,(R (R Z5217 u15 15) u79 79),Z1737,Z1737⟩,⟨(R u45 Z2334 45),(R Z6466 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z294,Z3675,Z7313,Z294⟩,⟨Z1169,(R Z4627 u103 103),(R Z7805 u52 52),Z1169⟩,⟨(R u109 Z1906 109),Z5438,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2550 113),(R Z6725 u52 52),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z466,Z3975,Z7517,Z466⟩,⟨Z1369,Z4854,Z1369,Z1369⟩,⟨(R u120 Z2075 120),(R Z5727 u103 103),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2868 120),Z6845,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u16 Z583 16),Z4148,(R Z7611 u64 64),(R u16 Z583 16)⟩,⟨(R u93 Z1490 93),(R Z5030 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2239,(R Z6122 u88 88),Z2239,Z2239⟩,⟨(R Z3180 u64 64),(R Z6991 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R Z3263 u125 125) 127),Z7027,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4198 u15 15) u79 79),(R (R Z7642 u64 64) u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),Z5097,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u60 Z2259 60),Z6218,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z174,Z3515,(R Z7203 u88 88),Z174⟩,⟨(R u20 Z1000 20),(R Z4440 u103 103),(R Z7735 u52 52),(R u20 Z1000 20)⟩,⟨(R Z1813 u103 103),(R (R Z5245 u15 15) u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6542,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z353,Z3732,Z7353,Z353⟩,⟨(R u20 Z1212 20),(R Z4743 u103 103),Z7844,(R u20 Z1212 20)⟩,⟨Z1962,Z5501,Z1962,Z1962⟩,⟨(R u113 Z2614 113),(R Z6778 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z502,(R Z4019 u103 103),Z7539,Z502⟩,⟨Z1411,Z4912,Z1411,Z1411⟩,⟨Z2160,(R Z5826 u103 103),Z2160,Z2160⟩,⟨(R u113 Z2933 113),(R Z6869 u52 52),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3323,Z7090,(R u1 Z36 1)⟩,⟨(R u16 Z792 16),(R (R (R Z4222 u15 15) u79 79) u103 103),(R (R Z7659 u64 64) u88 88),(R u16 Z792 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5146,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2291 u124 124),(R Z6354 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,Z7239,(R u65 Z232 65)⟩,⟨Z1102,(R Z4524 u103 103),(R Z7757 u52 52),Z1102⟩,⟨Z1840,(R (R Z5268 u15 15) u79 79),Z1840,Z1840⟩,⟨(R Z2486 u80 80),Z6614,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z369,Z3771,(R Z7489 u88 88),Z369⟩,⟨Z1316,(R (R Z4773 u15 15) u79 79),Z1316,Z1316⟩,⟨Z1998,(R Z5590 u103 103),Z1998,Z1998⟩,⟨Z2752,Z6811,Z2752,Z2752⟩⟩,⟨⟨Z541,Z4062,(R Z7555 u52 52),Z541⟩,⟨(R u60 Z1429 60),Z4955,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2184,Z5998,Z2184,Z2184⟩,⟨(R Z2993 u124 124),Z6918,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3382,(R Z7113 u88 88),(R u65 Z69 65)⟩,⟨Z883,Z4326,(R (R (R Z7677 u52 52) u64 64) u88 88),Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5176,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2318 109),Z6418,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z277,Z3641,(R Z7272 u52 52),Z277⟩,⟨Z1140,Z4583,(R Z7782 u52 52),Z1140⟩,⟨Z1861,(R (R Z5296 u15 15) u79 79),Z1861,Z1861⟩,⟨(R u113 Z2516 113),Z6678,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z406,Z3864,(R Z7505 u88 88),Z406⟩,⟨Z1349,(R Z4818 u103 103),Z1349,Z1349⟩,⟨(R Z2053 u56 56),Z5688,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2785,Z6831,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z570 16),Z4115,Z7588,(R u16 Z570 16)⟩,⟨(R u29 Z1472 29),Z4991,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2219,Z6070,Z2219,Z2219⟩,⟨(R u60 Z3056 60),(R Z6971 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,(R Z7139 u52 52),(R u65 Z117 65)⟩,⟨Z962,Z4382,Z7701,Z962⟩,⟨Z1756,(R (R Z5224 u15 15) u79 79),Z1756,Z1756⟩,⟨(R u45 Z2338 45),(R Z6482 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z298,Z3684,Z7318,Z298⟩,⟨Z1187,Z4652,Z7810,Z1187⟩,⟨Z1930,Z5459,Z1930,Z1930⟩,⟨(R u113 Z2554 113),Z6738,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z478,(R (R Z3981 u15 15) u79 79),(R Z7521 u64 64),Z478⟩,⟨Z1388,Z4862,Z1388,Z1388⟩,⟨(R u45 Z2084 45),Z5738,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2874 120),Z6849,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z593,Z4155,Z7616,Z593⟩,⟨(R u93 Z1496 93),Z5042,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2243,Z6138,Z2243,Z2243⟩,⟨Z3196,Z6998,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u120 Z3298 120) 127),Z7039,(R u65 Z23 65)⟩,⟨(R u16 Z682 16),(R (R Z4203 u15 15) u79 79),(R (R Z7646 u52 52) u88 88),(R u16 Z682 16)⟩,⟨(R u93 Z1534 93),Z5116,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2269,(R Z6246 u88 88),Z2269,Z2269⟩⟩,⟨⟨Z182,Z3531,(R Z7209 u52 52),Z182⟩,⟨(R (R u20 Z1011 20) u52 52),Z4451,(R Z7740 u64 64),(R (R u20 Z1011 20) u52 52)⟩,⟨Z1818,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1818,Z1818⟩,⟨(R Z2456 u64 64),Z6558,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z357,Z3739,(R Z7361 u64 64),Z357⟩,⟨(R Z1225 u56 56),(R (R Z4751 u15 15) u79 79),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1968,Z5536,Z1968,Z1968⟩,⟨(R u120 Z2660 120),Z6796,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z506,Z4025,Z7543,Z506⟩,⟨(R u20 Z1415 20),(R (R Z4922 u15 15) u79 79),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2170,Z5845,Z2170,Z2170⟩,⟨(R u60 Z2947 60),(R Z6877 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3337,(R Z7094 u64 64),(R u1 Z40 1)⟩,⟨(R u16 Z796 16),(R (R Z4228 u15 15) u79 79),(R Z7664 u88 88),(R u16 Z796 16)⟩,⟨(R Z1628 u64 64),Z5155,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2297 45),Z6370,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z255,Z3614,Z7245,Z255⟩,⟨Z1114,Z4535,(R Z7762 u64 64),Z1114⟩,⟨Z1849,(R (R Z5272 u15 15) u79 79),Z1849,Z1849⟩,⟨(R u49 Z2498 49),(R Z6626 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3817,Z7493,(R u16 Z373 16)⟩,⟨Z1329,(R (R Z4777 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2030,Z5603,Z2030,Z2030⟩,⟨(R u120 Z2762 120),(R Z6817 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z548,Z4078,(R Z7566 u64 64),Z548⟩,⟨Z1440,Z4960,Z1440,Z1440⟩,⟨Z2188,Z6014,Z2188,Z2188⟩,⟨(R Z2998 u124 124),Z6948,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3388,Z7120,Z88⟩,⟨Z926,Z4335,(R (R Z7686 u64 64) u88 88),Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5208 u15 15) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2324 109),Z6434,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z285,Z3647,Z7285,Z285⟩,⟨(R Z1145 u88 88),(R Z4592 u103 103),Z7789,(R Z1145 u88 88)⟩,⟨Z1865,Z5418,Z1865,Z1865⟩,⟨(R u113 Z2521 113),Z6713,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R Z7509 u88 88),(R u65 Z440 65)⟩,⟨Z1354,Z4829,Z1354,Z1354⟩,⟨Z2067,Z5710,Z2067,Z2067⟩,⟨(R u127 (R u120 Z2815 120) 127),Z6836,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z574,(R (R Z4124 u15 15) u79 79),(R Z7596 u64 64),Z574⟩,⟨(R u29 Z1477 29),Z5006,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2224,Z6086,Z2224,Z2224⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z6975 u88 88),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3469,Z7147,(R u65 Z127 65)⟩,⟨Z982,(R Z4392 u103 103),Z7708,Z982⟩,⟨Z1762,(R (R Z5228 u15 15) u79 79),Z1762,Z1762⟩,⟨(R u109 Z2358 109),Z6498,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z321 u15 15),Z3696,(R Z7334 u88 88),(R Z321 u15 15)⟩,⟨Z1194,Z4666,(R Z7818 u52 52),Z1194⟩,⟨Z1943,Z5468,Z1943,Z1943⟩,⟨(R u113 Z2558 113),(R Z6742 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z486,Z3990,(R Z7525 u52 52),Z486⟩,⟨Z1394,Z4870,Z1394,Z1394⟩,⟨(R u109 Z2121 109),Z5756,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2883 120),Z6853,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z601,(R Z4160 u103 103),(R (R Z7622 u52 52) u64 64),Z601⟩,⟨(R u29 Z1502 29),(R (R Z5060 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2247,Z6154,Z2247,Z2247⟩,⟨(R Z3207 u125 125),(R Z7003 u52 52),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z3305 120),Z7082,(R u65 Z27 65)⟩,⟨(R Z719 u80 80),(R (R Z4211 u15 15) u79 79),(R (R Z7651 u64 64) u88 88),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),Z5131,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2275,Z6262,Z2275,Z2275⟩⟩,⟨⟨(R Z190 u84 84),Z3550,(R Z7221 u52 52),(R Z190 u84 84)⟩,⟨(R u29 Z1044 29),Z4472,Z7745,(R u29 Z1044 29)⟩,⟨Z1823,(R (R Z5256 u15 15) u79 79),Z1823,Z1823⟩,⟨Z2472,(R Z6578 u52 52),Z2472,Z2472⟩⟩,⟨⟨(R u16 Z361 16),Z3760,(R Z7376 u64 64),(R u16 Z361 16)⟩,⟨(R u93 Z1281 93),Z4757,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,Z5554,Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z6801,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z510,Z4043,Z7547,Z510⟩,⟨(R u60 Z1420 60),(R (R Z4926 u15 15) u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2176,Z5962,Z2176,Z2176⟩,⟨Z2965,(R Z6889 u88 88),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3353,Z7100,(R u1 Z45 1)⟩,⟨(R u16 (R Z802 u15 15) 16),(R (R Z4235 u15 15) u79 79),(R Z7668 u88 88),(R u16 (R Z802 u15 15) 16)⟩,⟨(R Z1654 u88 88),Z5160,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u45 Z2302 45),Z6386,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z263,Z3618,(R Z7251 u52 52),Z263⟩,⟨Z1119,Z4553,(R Z7770 u52 52),Z1119⟩,⟨Z1853,(R (R Z5280 u15 15) u79 79),Z1853,Z1853⟩,⟨(R u113 Z2508 113),(R Z6649 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z386,Z3824,Z7497,Z386⟩,⟨Z1335,Z4800,Z1335,Z1335⟩,⟨Z2035,Z5620,Z2035,Z2035⟩,⟨(R u120 Z2771 120),(R Z6821 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z562,Z4088,(R Z7570 u88 88),Z562⟩,⟨(R Z1460 u84 84),Z4974,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2199,Z6034,Z2199,Z2199⟩,⟨(R u127 Z3037 127),Z6952,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3394,Z7128,(R u1 Z99 1)⟩,⟨(R Z930 u84 84),(R Z4340 u103 103),(R Z7691 u52 52),(R Z930 u84 84)⟩,⟨Z1733,(R (R Z5213 u15 15) u79 79),Z1733,Z1733⟩,⟨(R u45 Z2330 45),(R Z6450 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z289,Z3656,Z7309,Z289⟩,⟨Z1154,Z4602,Z7798,Z1154⟩,⟨Z1869,Z5425,Z1869,Z1869⟩,⟨(R u49 Z2529 49),Z6721,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z455,Z3878,Z7513,Z455⟩,⟨Z1358,Z4844,Z1358,Z1358⟩,⟨Z2071,Z5718,Z2071,Z2071⟩,⟨(R u127 (R u120 Z2822 120) 127),Z6841,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R u16 Z578 16),Z4138,(R Z7604 u64 64),(R u16 Z578 16)⟩,⟨(R u93 Z1485 93),Z5015,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2235,Z6102,Z2235,Z2235⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R Z6981 u64 64) u88 88),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3496,Z7154,Z139⟩,⟨(R Z986 u84 84),Z4414,Z7715,(R Z986 u84 84)⟩,⟨Z1786,(R (R Z5235 u15 15) u79 79),Z1786,Z1786⟩,⟨(R u109 Z2362 109),Z6518,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z329,Z3712,Z7343,Z329⟩,⟨(R Z1198 u88 88),Z4702,Z7824,(R Z1198 u88 88)⟩,⟨Z1948,Z5476,Z1948,Z1948⟩,⟨(R u49 Z2589 49),(R Z6752 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z492,Z3999,Z7531,Z492⟩,⟨Z1401,Z4887,Z1401,Z1401⟩,⟨Z2136,Z5774,Z2136,Z2136⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6857 u52 52),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z611,Z4167,(R Z7633 u88 88),Z611⟩,⟨(R u29 Z1506 29),(R (R Z5064 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2251,(R Z6186 u88 88),Z2251,Z2251⟩,⟨(R u127 Z3243 127),Z7011,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R Z3259 u125 125) 127),Z7019,(R u1 Z12 1)⟩,⟨(R Z616 u80 80),(R (R Z4194 u15 15) u79 79),(R Z7638 u88 88),(R Z616 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5071 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2256 60),Z6206,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u20 Z161 20),Z3506,Z7174,(R u20 Z161 20)⟩,⟨(R u20 Z994 20),Z4432,(R Z7731 u64 64),(R u20 Z994 20)⟩,⟨Z1799,(R (R Z5240 u15 15) u79 79),Z1799,Z1799⟩,⟨(R u45 Z2384 45),(R Z6531 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3721,Z7349,(R (R Z350 u79 79) u103 103)⟩,⟨(R u20 Z1206 20),Z4737,(R (R Z7836 u52 52) u64 64),(R u20 Z1206 20)⟩,⟨Z1956,Z5489,Z1956,Z1956⟩,⟨(R u113 Z2605 113),Z6772,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z499,Z4008,Z7536,Z499⟩,⟨Z1408,Z4907,Z1408,Z1408⟩,⟨Z2157,Z5805,Z2157,Z2157⟩,⟨(R u113 Z2921 113),Z6864,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,Z7087,(R u65 Z32 65)⟩,⟨(R u16 Z789 16),(R (R Z4218 u15 15) u79 79),(R Z7656 u88 88),(R u16 Z789 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5141,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2286,Z6282,Z2286,Z2286⟩⟩,⟨⟨(R u65 Z221 65),Z3569,(R (R Z7232 u52 52) u88 88),(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),Z4518,(R Z7753 u64 64),(R u93 Z1083 93)⟩,⟨Z1833,(R (R Z5262 u15 15) u79 79),Z1833,Z1833⟩,⟨(R Z2483 u80 80),(R Z6598 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z366,Z3765,Z7390,Z366⟩,⟨(R u93 Z1299 93),(R (R Z4770 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1984,Z5572,Z1984,Z1984⟩,⟨(R Z2731 u125 125),Z6808,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z534 u15 15),(R (R Z4054 u15 15) u79 79),(R Z7552 u52 52),(R Z534 u15 15)⟩,⟨(R u60 Z1426 60),(R (R Z4931 u15 15) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2181,Z5986,Z2181,Z2181⟩,⟨Z2990,(R Z6895 u52 52),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R Z7110 u88 88),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4314,(R (R Z7673 u52 52) u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1659,(R Z5170 u103 103),Z1659,Z1659⟩,⟨(R u109 Z2314 109),Z6406,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z273,Z3635,(R Z7266 u52 52),Z273⟩,⟨Z1131,(R Z4560 u103 103),Z7777,Z1131⟩,⟨Z1858,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1858,Z1858⟩,⟨(R u113 Z2513 113),(R Z6666 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3860,(R Z7502 u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1346,Z4808,Z1346,Z1346⟩,⟨Z2045,Z5645,Z2045,Z2045⟩,⟨(R u120 Z2776 120),(R (R Z6828 u64 64) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z567,Z4099,(R Z7582 u52 52),Z567⟩,⟨(R (R Z1465 u84 84) u124 124),Z4984,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2214,Z6058,Z2214,Z2214⟩,⟨(R u127 Z3044 127),Z6963,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3424,(R Z7136 u64 64),(R u1 Z104 1)⟩,⟨Z936,Z4362,Z7697,Z936⟩,⟨Z1749,(R (R Z5220 u15 15) u79 79),Z1749,Z1749⟩,⟨(R u45 Z2335 45),(R (R Z6470 u52 52) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z295,Z3677,(R Z7314 u52 52),Z295⟩,⟨Z1170,(R Z4631 u103 103),(R Z7806 u52 52),Z1170⟩,⟨(R Z1920 u103 103),Z5441,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2551 113),Z6726,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z471,Z3976,Z7518,Z471⟩,⟨Z1380,Z4859,Z1380,Z1380⟩,⟨(R u120 Z2076 120),Z5732,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2869 120),Z6846,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u16 Z584 16),Z4151,(R Z7612 u52 52),(R u16 Z584 16)⟩,⟨(R u93 Z1491 93),(R Z5031 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2240,Z6126,Z2240,Z2240⟩,⟨(R Z3181 u64 64),Z6992,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u120 Z3292 120) 127),Z7028,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4199 u15 15) u79 79),(R Z7643 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5103,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 Z2261 60),Z6222,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z176,Z3527,Z7205,Z176⟩,⟨(R u20 Z1001 20),Z4442,Z7736,(R u20 Z1001 20)⟩,⟨(R Z1814 u103 103),(R (R Z5247 u15 15) u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6546 u52 52),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z354,Z3733,Z7355,Z354⟩,⟨(R u20 Z1213 20),Z4744,Z7846,(R u20 Z1213 20)⟩,⟨Z1963,Z5516,Z1963,Z1963⟩,⟨(R u113 Z2615 113),Z6793,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z503,(R Z4020 u103 103),(R Z7540 u52 52),Z503⟩,⟨Z1412,Z4914,Z1412,Z1412⟩,⟨Z2162,(R Z5830 u103 103),Z2162,Z2162⟩,⟨(R u113 Z2934 113),(R (R Z6873 u52 52) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3328,Z7091,(R u1 Z37 1)⟩,⟨(R u16 Z793 16),(R (R (R Z4223 u15 15) u79 79) u103 103),(R (R Z7661 u52 52) u88 88),(R u16 Z793 16)⟩,⟨Z1606,Z5148,Z1606,Z1606⟩,⟨(R Z2292 u124 124),Z6358,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3591,Z7240,(R u65 Z233 65)⟩,⟨Z1107,Z4526,(R (R Z7758 u52 52) u64 64),Z1107⟩,⟨Z1845,(R (R (R Z5269 u15 15) u79 79) u103 103),Z1845,Z1845⟩,⟨(R Z2487 u80 80),Z6618,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u16 Z370 16),Z3810,Z7490,(R u16 Z370 16)⟩,⟨Z1323,(R (R Z4774 u15 15) u79 79),Z1323,Z1323⟩,⟨Z1999,Z5593,Z1999,Z1999⟩,⟨Z2754,(R Z6812 u52 52),Z2754,Z2754⟩⟩,⟨⟨Z542,Z4070,(R (R Z7556 u52 52) u64 64),Z542⟩,⟨(R u60 (R u20 Z1431 20) 60),Z4957,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2185,Z6002,Z2185,Z2185⟩,⟨(R Z2994 u124 124),(R Z6920 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3384,(R Z7115 u88 88),(R u65 Z70 65)⟩,⟨(R u20 Z894 20),Z4327,(R Z7679 u88 88),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5178,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2319 109),Z6422,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z281,Z3642,Z7275,Z281⟩,⟨(R Z1142 u88 88),Z4584,(R Z7784 u52 52),(R Z1142 u88 88)⟩,⟨Z1862,(R (R Z5298 u15 15) u79 79),Z1862,Z1862⟩,⟨(R u113 Z2517 113),Z6682,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R (R Z7506 u52 52) u88 88),(R u1 Z408 1)⟩,⟨Z1351,Z4819,Z1351,Z1351⟩,⟨(R Z2054 u56 56),Z5693,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2787,(R Z6833 u52 52),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z571 16),Z4116,Z7592,(R u16 Z571 16)⟩,⟨(R u29 Z1473 29),Z4997,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2220,Z6074,Z2220,Z2220⟩,⟨(R u60 Z3062 60),(R Z6972 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3454,(R Z7144 u64 64),(R u65 Z118 65)⟩,⟨Z979,Z4386,Z7702,Z979⟩,⟨Z1759,(R (R Z5225 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u45 Z2339 45),(R Z6486 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z299,Z3689,(R Z7319 u64 64),Z299⟩,⟨Z1190,Z4654,(R Z7811 u64 64),Z1190⟩,⟨Z1936,Z5464,Z1936,Z1936⟩,⟨(R u113 Z2555 113),Z6739,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z481,(R (R Z3982 u15 15) u79 79),Z7522,Z481⟩,⟨Z1390,Z4863,Z1390,Z1390⟩,⟨(R u109 Z2110 109),Z5745,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2877 120),(R Z6850 u52 52),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z594,Z4156,(R Z7618 u52 52),Z594⟩,⟨(R (R u93 Z1499 93) u125 125),Z5049,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2244,Z6142,Z2244,Z2244⟩,⟨Z3199,(R Z7000 u64 64),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u120 Z3299 120) 127),Z7054,(R u65 Z24 65)⟩,⟨Z696,(R (R Z4207 u15 15) u79 79),(R Z7648 u88 88),Z696⟩,⟨(R u93 Z1535 93),Z5117,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2270,Z6250,Z2270,Z2270⟩⟩,⟨⟨Z185,Z3533,Z7212,Z185⟩,⟨(R (R u20 Z1013 20) u52 52),Z4462,Z7741,(R (R u20 Z1013 20) u52 52)⟩,⟨Z1819,(R (R Z5251 u15 15) u79 79),Z1819,Z1819⟩,⟨Z2466,Z6562,Z2466,Z2466⟩⟩,⟨⟨(R u16 Z358 16),Z3756,(R Z7364 u52 52),(R u16 Z358 16)⟩,⟨Z1254,Z4753,Z1254,Z1254⟩,⟨Z1969,Z5537,Z1969,Z1969⟩,⟨(R u120 Z2666 120),Z6797,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z507,Z4027,Z7544,Z507⟩,⟨Z1416,(R (R Z4923 u15 15) u79 79),Z1416,Z1416⟩,⟨Z2171,Z5855,Z2171,Z2171⟩,⟨(R u60 Z2958 60),(R Z6880 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3339,(R Z7095 u88 88),(R u1 Z41 1)⟩,⟨(R u16 Z797 16),(R (R Z4231 u15 15) u79 79),(R Z7665 u88 88),(R u16 Z797 16)⟩,⟨Z1639,(R Z5157 u103 103),Z1639,Z1639⟩,⟨(R u45 Z2298 45),Z6374,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z256,Z3615,(R Z7247 u64 64),Z256⟩,⟨Z1116,Z4536,(R Z7767 u64 64),Z1116⟩,⟨Z1850,(R (R Z5275 u15 15) u79 79),Z1850,Z1850⟩,⟨(R u49 Z2505 49),(R Z6627 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z376,Z3818,Z7494,Z376⟩,⟨Z1330,(R (R Z4778 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2031,Z5606,Z2031,Z2031⟩,⟨(R u120 Z2763 120),(R Z6818 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z559 u79 79),Z4080,(R Z7567 u88 88),(R Z559 u79 79)⟩,⟨Z1442,Z4961,Z1442,Z1442⟩,⟨Z2189,Z6022,Z2189,Z2189⟩,⟨Z2999,Z6949,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3390,Z7121,(R u1 Z90 1)⟩,⟨Z927,Z4336,(R (R Z7687 u64 64) u88 88),Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5209 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2326 109),Z6438,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z286,Z3649,(R Z7286 u64 64),Z286⟩,⟨Z1146,Z4593,(R Z7790 u64 64),Z1146⟩,⟨Z1866,Z5420,Z1866,Z1866⟩,⟨Z2522,Z6714,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R Z7510 u88 88),(R u65 Z441 65)⟩,⟨Z1355,Z4831,Z1355,Z1355⟩,⟨(R u120 Z2068 120),Z5711,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2817 120),(R Z6838 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z575,Z4130,Z7598,Z575⟩,⟨(R u29 Z1480 29),Z5007,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2225,Z6090,Z2225,Z2225⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6976 u52 52) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3470,Z7148,(R u65 Z128 65)⟩,⟨(R Z983 u84 84),Z4395,Z7709,(R Z983 u84 84)⟩,⟨Z1763,(R (R Z5229 u15 15) u79 79),Z1763,Z1763⟩,⟨(R u109 Z2359 109),Z6502,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z322 u15 15),Z3707,(R Z7336 u88 88),(R Z322 u15 15)⟩,⟨(R Z1195 u88 88),Z4667,(R Z7820 u52 52),(R Z1195 u88 88)⟩,⟨Z1945,(R Z5473 u103 103),Z1945,Z1945⟩,⟨Z2574,Z6743,Z2574,Z2574⟩⟩,⟨⟨Z488,Z3991,Z7526,Z488⟩,⟨Z1395,Z4871,Z1395,Z1395⟩,⟨(R u109 Z2122 109),(R Z5762 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2887 120),Z6854,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z605,Z4162,Z7625,Z605⟩,⟨(R u29 Z1503 29),(R (R Z5061 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 Z2248 60),Z6170,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3208 u125 125),Z7004,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3306,(R Z7083 u88 88),(R u65 Z28 65)⟩,⟨(R Z720 u80 80),(R (R Z4212 u15 15) u79 79),(R Z7652 u88 88),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z5132,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2277,Z6266,Z2277,Z2277⟩⟩,⟨⟨(R Z191 u84 84),Z3559,(R Z7227 u88 88),(R Z191 u84 84)⟩,⟨(R u93 Z1070 93),(R Z4484 u103 103),(R Z7747 u64 64),(R u93 Z1070 93)⟩,⟨Z1825,(R (R Z5258 u15 15) u79 79),Z1825,Z1825⟩,⟨Z2473,Z6582,Z2473,Z2473⟩⟩,⟨⟨(R u16 Z362 16),Z3761,(R Z7377 u52 52),(R u16 Z362 16)⟩,⟨(R u93 Z1286 93),Z4758,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,(R Z5559 u103 103),Z1974,Z1974⟩,⟨(R u113 Z2713 113),Z6803,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z511,Z4044,Z7548,Z511⟩,⟨(R u20 Z1421 20),(R (R Z4927 u15 15) u79 79),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2177,Z5966,Z2177,Z2177⟩,⟨Z2978,Z6891,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3355,Z7103,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4236 u15 15) u79 79),(R Z7669 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1655 u80 80),Z5163,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2303 45),Z6390,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z267,Z3619,(R Z7256 u64 64),Z267⟩,⟨Z1120,Z4555,Z7771,Z1120⟩,⟨Z1854,(R (R Z5283 u15 15) u79 79),Z1854,Z1854⟩,⟨(R u113 Z2509 113),(R Z6651 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z392,Z3825,Z7498,Z392⟩,⟨Z1336,Z4802,Z1336,Z1336⟩,⟨Z2037,(R Z5627 u103 103),Z2037,Z2037⟩,⟨(R u120 Z2772 120),(R Z6822 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4092 u103 103),(R Z7571 u88 88),(R Z563 u79 79)⟩,⟨(R (R Z1461 u84 84) u124 124),Z4979,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2209,Z6038,Z2209,Z2209⟩,⟨(R u127 Z3038 127),(R Z6953 u52 52),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3412,Z7129,(R u1 Z100 1)⟩,⟨(R Z931 u84 84),Z4348,Z7692,(R Z931 u84 84)⟩,⟨Z1734,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1734,Z1734⟩,⟨(R u45 Z2331 45),(R Z6454 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z290,Z3671,Z7310,Z290⟩,⟨Z1155,Z4603,Z7800,Z1155⟩,⟨Z1870,Z5426,Z1870,Z1870⟩,⟨(R u49 Z2530 49),Z6722,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z459,Z3879,Z7514,Z459⟩,⟨Z1359,Z4850,Z1359,Z1359⟩,⟨(R u120 Z2072 120),Z5719,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u127 Z2828 127),(R Z6842 u52 52),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z579,Z4140,(R Z7606 u52 52),Z579⟩,⟨(R u93 Z1486 93),Z5016,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2236,Z6106,Z2236,Z2236⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6984,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z141,Z3500,(R Z7157 u64 64),Z141⟩,⟨Z988,Z4415,(R Z7717 u64 64),Z988⟩,⟨Z1787,(R (R Z5236 u15 15) u79 79),Z1787,Z1787⟩,⟨(R u109 Z2363 109),Z6521,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z332,Z3713,Z7344,Z332⟩,⟨(R Z1199 u88 88),Z4703,Z7825,(R Z1199 u88 88)⟩,⟨Z1949,(R Z5481 u103 103),Z1949,Z1949⟩,⟨(R u49 Z2591 49),Z6753,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z495,Z4000,Z7532,Z495⟩,⟨Z1403,Z4889,Z1403,Z1403⟩,⟨Z2150,Z5777,Z2150,Z2150⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6858,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4170,(R Z7634 u88 88),(R Z612 u80 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z5065 u15 15) u79 79) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2252 60),Z6190,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u127 Z3244 127),Z7012,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39706 ok39706)
